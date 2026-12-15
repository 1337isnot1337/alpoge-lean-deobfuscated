/- Reading edition
Uses algebraic dependence in function fields, radicality of reduced fibers and comparisons
of valuations extending O to prove the surjectivity-to-closed-reduction statement.
-/

import P.SurfaceInequalities.S.SchemeLogChartInputs

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 SmoothCurveData KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace surjectivity_to_closed_reduction_proof

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem exists_nonzero_bivariate_relation {F K : Type} [Field F] [Field K] [Algebra F K] (hK : IsFunctionField2 F K) (s b : K) :
    ∃ P : MvPolynomial (Fin 2) F, P ≠ 0 ∧ MvPolynomial.aeval ![s, b] P = 0 := by
  obtain ⟨⟨t, -, hfin⟩, -⟩ := hK
  have h1 : Algebra.trdeg F K ≤ 1 := by
    have : Algebra.IsAlgebraic F⟮t⟯ K := Algebra.IsAlgebraic.of_finite _ _
    have : Algebra.IsAlgebraic (Algebra.adjoin F ({t} : Set K)) K :=
      Algebra.IsAlgebraic.trans (Algebra.adjoin F ({t} : Set K)) F⟮t⟯ K
    simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk F ({t} : Set K)
  by_contra h
  push Not at h
  have hind : AlgebraicIndependent F ![s, b] := by
    rw [algebraicIndependent_iff]
    intro p hp
    by_contra hNonzero
    exact h p hNonzero hp
  have h2 := hind.cardinalMk_le_trdeg
  simp at h2
  have := h2.trans h1
  norm_num at this

theorem is_radical_of_reduced_fiber {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)
    (B : Subalgebra O K)
    (hReduced26 : ∀ (k : Type) [Field k] [Algebra O k], _root_.IsReduced (k ⊗[O] B)) :
    ((IsLocalRing.maximalIdeal O).map (algebraMap O B)).IsRadical := by
  let _ : Field (O ⧸ IsLocalRing.maximalIdeal O) := Ideal.Quotient.field _
  have := hReduced26 (O ⧸ IsLocalRing.maximalIdeal O)
  rw [Ideal.isRadical_iff_quotient_reduced]
  exact isReduced_of_injective
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B (IsLocalRing.maximalIdeal O))
    (AlgEquiv.injective _)

theorem valuation_algebra_map_lt_one2 {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}
    {W : ValuationSubring K} (hW : IsCompatible6 O W) (a : F) (ha : O.valuation a < 1) :
    W.valuation (algebraMap F K a) < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at ha ⊢
  rcases ha with h | h
  · left
    simp [h]
  · right
    rw [← map_inv₀, hW]
    exact h

theorem valuation_algebra_map_le_one_of_mem {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}
    {W : ValuationSubring K} (hW : IsCompatible6 O W) (a : F) (ha : a ∈ O) :
    W.valuation (algebraMap F K a) ≤ 1 :=
  (ValuationSubring.valuation_le_one_iff _ _).mpr ((hW a).mpr ha)

end surjectivity_to_closed_reduction_proof

namespace surjectivity_to_closed_reduction_proof

theorem exists_monic_aeval_mem_nonunits {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F}
    {W V : ValuationSubring K} (hW : IsCompatible6 O W) {B : Subalgebra O K} {s b : K}
    (hs : s ∈ B) (hb : b ∈ B) (hSubW2 : (B : Set K) ⊆ W) (hSubV3 : (B : Set K) ⊆ V)
    (hVW : ∀ x ∈ B, V.valuation x < 1 → W.valuation x < 1)
    (hValLt21 : ∀ a : F, a ∈ O → O.valuation a < 1 → V.valuation (algebraMap F K a) < 1)
    (hValLtOne23 : W.valuation s < 1) (hValEqOne2 : V.valuation s = 1)
    (P : MvPolynomial (Fin 2) F) (hP0 : P ≠ 0) (hP : MvPolynomial.aeval ![s, b] P = 0) :
    ∃ p : Polynomial O, p.Monic ∧ Polynomial.aeval b p ∈ W.nonunits := by
  classical
  have hsupp : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    simpa using hP0
  obtain ⟨m₀, hm0Mem2, hm₀⟩ := Finset.exists_max_image P.support
    (fun m => O.valuation (P.coeff m)) hsupp
  have hc0 : P.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm0Mem2
  set c : (Fin 2 →₀ ℕ) → F := fun m => (P.coeff m₀)⁻¹ * P.coeff m with hcEq
  have hCoeffMem : ∀ m, c m ∈ O := by
    intro m
    by_cases hm : m ∈ P.support
    · rw [← ValuationSubring.valuation_le_one_iff, hcEq, map_mul, map_inv₀]
      have hpos : O.valuation (P.coeff m₀) ≠ 0 := by simpa using hc0
      rw [inv_mul_le_iff₀ (zero_lt_iff.mpr hpos), mul_one]
      exact hm₀ m hm
    · simp [hcEq, MvPolynomial.notMem_support_iff.mp hm]
  have hcOne2 : c m₀ = 1 := inv_mul_cancel₀ hc0
  have hrel : ∑ m ∈ P.support, algebraMap F K (c m) * s ^ (m 0) * b ^ (m 1) = 0 := by
    have h1 : ∑ m ∈ P.support, algebraMap F K (P.coeff m) * s ^ (m 0) * b ^ (m 1) = 0 := by
      rw [← hP, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      simp [Fin.prod_univ_two, mul_assoc]
    simp only [hcEq, map_mul, mul_assoc]
    rw [← Finset.mul_sum]
    simp only [← mul_assoc, h1, mul_zero]
  set S := P.support with hS4
  set U := S.filter (fun m => O.valuation (c m) = 1) with hUDef2
  have hcle : ∀ m, O.valuation (c m) ≤ 1 := fun m =>
    (ValuationSubring.valuation_le_one_iff _ _).mpr (hCoeffMem m)
  have hValLtOne : ∀ m ∈ S, m ∉ U → O.valuation (c m) < 1 := by
    intro m hm hNotMemU2
    refine lt_of_le_of_ne (hcle m) ?_
    intro h
    exact hNotMemU2 (Finset.mem_filter.mpr ⟨hm, h⟩)
  have hm0MemU : m₀ ∈ U := Finset.mem_filter.mpr ⟨hm0Mem2, by rw [hcOne2, map_one]⟩
  obtain ⟨m₁, hm1Mem, hm₁⟩ := Finset.exists_min_image U (fun m => m 0) ⟨m₀, hm0MemU⟩
  set k := m₁ 0 with hkDef2
  set E := U.filter (fun m => m 0 = k) with hEEq
  have hm1MemE : m₁ ∈ E := Finset.mem_filter.mpr ⟨hm1Mem, rfl⟩
  obtain ⟨m₂, hm2Mem, hm₂⟩ := Finset.exists_max_image E (fun m => m 1) ⟨m₁, hm1MemE⟩
  set e := m₂ 1 with heDef
  obtain ⟨hm2MemU, hm2Cond⟩ := Finset.mem_filter.mp hm2Mem
  obtain ⟨hm2Support, hu1⟩ := Finset.mem_filter.mp hm2MemU
  set u := c m₂ with huDef6
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, map_zero] at hu1
    exact zero_ne_one hu1
  have huInvMem : u⁻¹ ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, hu1, inv_one]
  have hvb : W.valuation b ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr (hSubW2 hb)
  have hwb : V.valuation b ≤ 1 := (ValuationSubring.valuation_le_one_iff _ _).mpr (hSubV3 hb)
  have hAlgMapMem : ∀ m, algebraMap F K (c m) ∈ B := fun m => B.algebraMap_mem ⟨c m, hCoeffMem m⟩
  set highSum := ∑ m ∈ S.filter (fun m => ¬ m 0 < k), algebraMap F K (c m) * s ^ (m 0 - k) * b ^ (m 1)
    with hSumEq21
  have hsplit : s ^ k * highSum =
      - ∑ m ∈ S.filter (fun m => m 0 < k), algebraMap F K (c m) * s ^ (m 0) * b ^ (m 1) := by
    rw [eq_neg_iff_add_eq_zero, ← hrel, ← Finset.sum_filter_add_sum_filter_not S (fun m => m 0 < k),
      add_comm, hSumEq21, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    have hm' : k ≤ m 0 := not_lt.mp (Finset.mem_filter.mp hm).2
    rw [show s ^ (m 0) = s ^ k * s ^ (m 0 - k) by rw [← pow_add, Nat.add_sub_cancel' hm']]
    ring
  have hLowValLt : V.valuation
      (∑ m ∈ S.filter (fun m => m 0 < k), algebraMap F K (c m) * s ^ (m 0) * b ^ (m 1)) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun m hm => ?_
    obtain ⟨hMemS15, hLt22⟩ := Finset.mem_filter.mp hm
    have hNotMemU2 : m ∉ U := fun h => (not_le.mpr hLt22) (hm₁ m h)
    have h1 := hValLt21 (c m) (hCoeffMem m) (hValLtOne m hMemS15 hNotMemU2)
    rw [map_mul, map_mul, map_pow, hValEqOne2, one_pow, mul_one]
    calc V.valuation (algebraMap F K (c m)) * V.valuation (b ^ (m 1))
        ≤ V.valuation (algebraMap F K (c m)) * 1 := by
          gcongr
          rw [map_pow]
          exact pow_le_one₀ zero_le hwb
      _ < 1 := by rw [mul_one]; exact h1
  have hDefMem : highSum ∈ B := Subalgebra.sum_mem _ fun m _ =>
    mul_mem (mul_mem (hAlgMapMem m) (pow_mem hs _)) (pow_mem hb _)
  have hHighValLt : V.valuation highSum < 1 := by
    have h : V.valuation (s ^ k * highSum) = V.valuation highSum := by
      rw [map_mul, map_pow, hValEqOne2, one_pow, one_mul]
    rw [← h, hsplit, Valuation.map_neg]
    exact hLowValLt
  have hWValLt := hVW highSum hDefMem hHighValLt
  set S' := S.filter (fun m => ¬ m 0 < k) with hSumPrimeDef
  set f : (Fin 2 →₀ ℕ) → K := fun m => algebraMap F K (c m) * s ^ (m 0 - k) * b ^ (m 1) with hF4
  have hSumSplit4 := Finset.sum_filter_add_sum_filter_not S' (fun m => m 0 = k) f
  have hNeKValLt : W.valuation (∑ m ∈ S'.filter (fun m => ¬ m 0 = k), f m) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun m hm => ?_
    obtain ⟨hMemRange9, hLt22⟩ := Finset.mem_filter.mp hm
    have hKLe : k ≤ m 0 := not_lt.mp (Finset.mem_filter.mp hMemRange9).2
    have hpos : m 0 - k ≠ 0 := by omega
    rw [hF4, map_mul, map_mul, map_pow, map_pow]
    have ha := valuation_algebra_map_le_one_of_mem hW (c m) (hCoeffMem m)
    have hPowLt6 : W.valuation s ^ (m 0 - k) < 1 := pow_lt_one₀ zero_le hValLtOne23 hpos
    have hPowLe72 : W.valuation b ^ (m 1) ≤ 1 := pow_le_one₀ zero_le hvb
    calc W.valuation (algebraMap F K (c m)) * W.valuation s ^ (m 0 - k) * W.valuation b ^ (m 1)
        ≤ 1 * W.valuation s ^ (m 0 - k) * 1 := by gcongr
      _ < 1 := by rw [one_mul, mul_one]; exact hPowLt6
  have hv1 : W.valuation (∑ m ∈ S'.filter (fun m => m 0 = k), f m) < 1 := by
    have h := Valuation.map_sub_lt _ (show W.valuation highSum < 1 from hWValLt) hNeKValLt
    rwa [hSumEq21, ← hSumSplit4, add_sub_cancel_right] at h
  set degKTerms := S'.filter (fun m => m 0 = k) with hValDef
  have hSumSplitE := Finset.sum_filter_add_sum_filter_not degKTerms (fun m => m 1 ≤ e) f
  have hHighEValLt : W.valuation (∑ m ∈ degKTerms.filter (fun m => ¬ m 1 ≤ e), f m) < 1 := by
    refine Valuation.map_sum_lt _ one_ne_zero fun m hm => ?_
    obtain ⟨hmMem, hNotMem78⟩ := Finset.mem_filter.mp hm
    obtain ⟨hMemRange9, hLt22⟩ := Finset.mem_filter.mp hmMem
    have hMemS15 : m ∈ S := (Finset.mem_filter.mp hMemRange9).1
    have hNotMemU2 : m ∉ U := fun h => hNotMem78 (hm₂ m (Finset.mem_filter.mpr ⟨h, hLt22⟩))
    have ha := valuation_algebra_map_lt_one2 hW (c m) (hValLtOne m hMemS15 hNotMemU2)
    rw [hF4, map_mul, map_mul, map_pow, map_pow]
    have hPowLt6 : W.valuation s ^ (m 0 - k) ≤ 1 := pow_le_one₀ zero_le hValLtOne23.le
    have hPowLe72 : W.valuation b ^ (m 1) ≤ 1 := pow_le_one₀ zero_le hvb
    calc W.valuation (algebraMap F K (c m)) * W.valuation s ^ (m 0 - k) * W.valuation b ^ (m 1)
        ≤ W.valuation (algebraMap F K (c m)) * 1 * 1 := by gcongr
      _ < 1 := by rw [mul_one, mul_one]; exact ha
  have hLowEValLt : W.valuation (∑ m ∈ degKTerms.filter (fun m => m 1 ≤ e), f m) < 1 := by
    have h := Valuation.map_sub_lt _ hv1 hHighEValLt
    rwa [← hSumSplitE, add_sub_cancel_right] at h
  set lowETerms := degKTerms.filter (fun m => m 1 ≤ e) with hLowDef
  have hm2MemLow : m₂ ∈ lowETerms := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm2Support, ?_⟩, hm2Cond⟩,
      le_rfl⟩
    omega
  have hLowProp : ∀ m ∈ lowETerms, m 0 = k ∧ m 1 ≤ e := fun m hm =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2, (Finset.mem_filter.mp hm).2⟩
  let scaledCoeff : (Fin 2 →₀ ℕ) → O := fun m => ⟨c m * u⁻¹, mul_mem (hCoeffMem m) huInvMem⟩
  have hRangeOne : scaledCoeff m₂ = 1 := Subtype.ext (by simp [scaledCoeff, ← huDef6, mul_inv_cancel₀ hu0])
  set g : Polynomial O := ∑ m ∈ lowETerms, Polynomial.C (scaledCoeff m) * Polynomial.X ^ (m 1) with hgDef
  refine ⟨g, ?_, ?_⟩
  · rw [hgDef, ← Finset.add_sum_erase lowETerms _ hm2MemLow, hRangeOne, map_one, one_mul]
    apply Polynomial.monic_X_pow_add
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe e)).mpr fun m hm => ?_
    obtain ⟨hmNe, hmMem3⟩ := Finset.mem_erase.mp hm
    obtain ⟨hLt22, hNotMem78⟩ := hLowProp m hmMem3
    have hNonzero : m 1 ≠ e := by
      intro h
      apply hmNe
      ext i
      fin_cases i
      · simp [hLt22, hm2Cond]
      · simp [h, heDef]
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact WithBot.coe_lt_coe.mpr (lt_of_le_of_ne hNotMem78 hNonzero)
  · have hg : Polynomial.aeval b g = algebraMap F K u⁻¹ * ∑ m ∈ lowETerms, f m := by
      rw [hgDef, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      obtain ⟨hLt22, -⟩ := hLowProp m hm
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, hF4]
      simp only [hLt22, Nat.sub_self, pow_zero, mul_one]
      change algebraMap F K (c m * u⁻¹) * b ^ (m 1) = _
      rw [map_mul]
      ring
    rw [ValuationSubring.mem_nonunits_iff, hg, map_mul]
    calc W.valuation (algebraMap F K u⁻¹) * W.valuation (∑ m ∈ lowETerms, f m)
        ≤ 1 * W.valuation (∑ m ∈ lowETerms, f m) := by gcongr; exact valuation_algebra_map_le_one_of_mem hW _ huInvMem
      _ < 1 := by rw [one_mul]; exact hLowEValLt

end surjectivity_to_closed_reduction_proof

theorem surjectivity_to_closed_reduction_proof : ClosedOfValuationInputs := by
  intro hDvr hComp F K _ _ _ _ hK O d hO hd B θ hB
  have : IsDiscreteValuationRing O := (hDvr F O hO).1
  have := hB.fin
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing O B
  have := hB.is_fraction_ring_of_adjoin_eq_top2
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  set π : B := algebraMap O B ϖ with hPermDef
  have hPiEq : (π : K) = algebraMap F K (ϖ : F) := rfl
  have hMaxIdealMap : (IsLocalRing.maximalIdeal O).map (algebraMap O B) = Ideal.span {π} := by
    rw [hmax, Ideal.map_span, Set.image_singleton]
  have hRadical : (Ideal.span {π}).IsRadical := hMaxIdealMap ▸ surjectivity_to_closed_reduction_proof.is_radical_of_reduced_fiber O B hB.red
  have hPiNe : π ≠ 0 := by
    intro h
    apply hϖ.ne_zero
    have h2 : algebraMap F K (ϖ : F) = 0 := by rw [← hPiEq, h]; rfl
    rw [map_eq_zero_iff _ (algebraMap F K).injective] at h2
    exact Subtype.ext h2
  have hVarpiValLt : O.valuation (ϖ : F) < 1 :=
    (ValuationSubring.valuation_lt_one_iff O ϖ).mp (hmax ▸ Ideal.mem_span_singleton_self ϖ)
  have hMinPrimesFinite := Ideal.finite_minimalPrimes_of_isNoetherianRing B (Ideal.span {π})
  have hC : ∀ q ∈ (Ideal.span {π}).minimalPrimes, ∃ V : ValuationSubring K,
      (∀ f, f ∈ V ↔ ∃ a s : B, s ∉ q ∧ f = a / s) ∧ (∀ a : B, (a : K) ∈ V.nonunits ↔ a ∈ q) ∧
        IsCoatom V := by
    intro q hq
    obtain ⟨V, h1, h2, -, h4⟩ := hComp K B.toSubring π q inferInstance hB.is_fraction_ring_of_adjoin_eq_top2 hPiNe hRadical hq
    exact ⟨V, h1, h2, h4⟩
  choose! placeOf2 hMemIff12 hMemQIff2 hValIff2 using hC
  refine ⟨hMinPrimesFinite.toFinset.image placeOf2, ?_⟩
  intro W hWOver hW hSubW2 b hb
  have hWNeTop : W ≠ ⊤ := by
    intro h
    apply hO
    ext a
    exact ⟨fun _ => ValuationSubring.mem_top _, fun _ => (hW a).mp (h ▸ ValuationSubring.mem_top _)⟩
  have hSubringLe3 : B.toSubring ≤ W.toSubring := fun x hx => hSubW2 hx
  set p : Ideal B := (IsLocalRing.maximalIdeal W).comap (Subring.inclusion hSubringLe3) with hpDef
  have hp : ∀ x : B, x ∈ p ↔ W.valuation (x : K) < 1 := fun x =>
    ValuationSubring.valuation_lt_one_iff W (Subring.inclusion hSubringLe3 x)
  have : p.IsPrime := Ideal.comap_isPrime _ _
  have hπp : Ideal.span {π} ≤ p := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact (hp π).mpr (surjectivity_to_closed_reduction_proof.valuation_algebra_map_lt_one2 hW _ hVarpiValLt)
  obtain ⟨q, hq, hqp⟩ := Ideal.exists_minimalPrimes_le hπp
  have hqPrime : q.IsPrime := hq.1.1
  have hValLeOne : ∀ x : B, W.valuation (x : K) ≤ 1 := fun x =>
    (ValuationSubring.valuation_le_one_iff _ _).mpr (hSubW2 x.2)
  by_cases hpq : p ≤ q
  · exfalso
    apply hWOver
    have hle : placeOf2 q ≤ W := by
      intro f hf
      obtain ⟨a, t, ht, rfl⟩ := (hMemIff12 q hq f).mp hf
      have ht' : W.valuation (t : K) = 1 :=
        le_antisymm (hValLeOne t) (not_lt.mp fun h => ht (hpq ((hp t).mpr h)))
      rw [← ValuationSubring.valuation_le_one_iff, map_div₀, ht', div_one]
      exact hValLeOne a
    have heq : placeOf2 q = W := by
      by_contra hNonzero
      exact hWNeTop ((hValIff2 q hq).2 W (lt_of_le_of_ne hle hNonzero))
    rw [Finset.mem_image]
    exact ⟨q, hMinPrimesFinite.mem_toFinset.mpr hq, heq⟩
  · obtain ⟨s, hPowLt6, hsq⟩ := Set.not_subset.mp hpq
    obtain ⟨P, hP0, hP⟩ := surjectivity_to_closed_reduction_proof.exists_nonzero_bivariate_relation hK (s : K) b
    have hSubV3 : (B : Set K) ⊆ placeOf2 q := by
      intro x hx
      refine (hMemIff12 q hq x).mpr ⟨⟨x, hx⟩, 1, ?_, by simp⟩
      exact (Ideal.ne_top_iff_one q).mp hqPrime.ne_top
    have hwB : ∀ x : B, (placeOf2 q).valuation (x : K) ≤ 1 := fun x =>
      (ValuationSubring.valuation_le_one_iff _ _).mpr (hSubV3 x.2)
    have hVW : ∀ x ∈ B, (placeOf2 q).valuation x < 1 → W.valuation x < 1 := by
      intro x hx hxv
      have h1 : (⟨x, hx⟩ : B) ∈ q := (hMemQIff2 q hq ⟨x, hx⟩).mp
        ((ValuationSubring.mem_nonunits_iff _).mpr hxv)
      exact (hp ⟨x, hx⟩).mp (hqp h1)
    have hPiValLt : (placeOf2 q).valuation (π : K) < 1 := by
      have h1 : π ∈ q := hq.1.2 (Ideal.mem_span_singleton_self π)
      exact (ValuationSubring.mem_nonunits_iff _).mp ((hMemQIff2 q hq π).mpr h1)
    have hValLt21 : ∀ a : F, a ∈ O → O.valuation a < 1 → (placeOf2 q).valuation (algebraMap F K a) < 1 := by
      intro a ha hav
      have ha' : (⟨a, ha⟩ : O) ∈ Ideal.span {ϖ} := by
        rw [← hmax]
        exact (ValuationSubring.valuation_lt_one_iff O ⟨a, ha⟩).mpr hav
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ha'
      have hac : algebraMap F K a = (algebraMap O B c : K) * (π : K) := by
        change algebraMap F K a = algebraMap F K (c : F) * algebraMap F K (ϖ : F)
        rw [← map_mul]
        exact congrArg (algebraMap F K) (congrArg Subtype.val hc).symm
      rw [hac, map_mul]
      calc (placeOf2 q).valuation (algebraMap O B c : K) * (placeOf2 q).valuation (π : K)
          ≤ 1 * (placeOf2 q).valuation (π : K) := by gcongr; exact hwB _
        _ < 1 := by rw [one_mul]; exact hPiValLt
    have hValLtOne23 : W.valuation (s : K) < 1 := (hp s).mp hPowLt6
    have hValEqOne2 : (placeOf2 q).valuation (s : K) = 1 := le_antisymm (hwB s) (not_lt.mp fun h =>
      hsq ((hMemQIff2 q hq s).mp ((ValuationSubring.mem_nonunits_iff _).mpr h)))
    exact surjectivity_to_closed_reduction_proof.exists_monic_aeval_mem_nonunits hW s.2 hb hSubW2 hSubV3 hVW hValLt21 hValLtOne23 hValEqOne2 P hP0 hP

end ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme
