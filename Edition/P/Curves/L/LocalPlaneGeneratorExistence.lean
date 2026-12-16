/- Reading edition
Over a perfect field, let W be a proper valuation ring containing the separating
parameter t. Find an integral x and a single u in k[t,x] that is a unit in
W and clears every element of the integral closure of k[t] into k[t,x].
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace effective_monic_relation_proof

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem is_integral_of_subalgebra_le3 {R A : Subalgebra k K} (h : R ≤ A) {y : K} (hy : IsIntegral R y) :
    IsIntegral A y := by
  obtain ⟨p, hp, hpy⟩ := hy
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hp.map _, ?_⟩
  rw [eval₂_map]
  exact hpy

theorem exists_fg_submodule_of_integral_finite_type {A B : Subalgebra k K} (hAB : A ≤ B) [Algebra.FiniteType k B]
    (hint : ∀ b ∈ B, IsIntegral A b) :
    ∃ N : Submodule A K, N.FG ∧ ∀ y, y ∈ N ↔ y ∈ B := by
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k B).FG)
  set S : Set K := Subtype.val '' (s : Set B) with hS
  have hSB : ∀ y ∈ S, y ∈ B := by
    rintro _ ⟨b, -, rfl⟩
    exact b.2
  refine ⟨(Algebra.adjoin A S).toSubmodule,
    fg_adjoin_of_finite (s.finite_toSet.image _) (fun y hy => hint y (hSB y hy)), fun y => ?_⟩
  constructor
  · intro hy
    change y ∈ Algebra.adjoin A S at hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact hSB x hx
    | algebraMap a => exact hAB a.2
    | add x y _ _ hx hy => exact B.add_mem hx hy
    | mul x y _ _ hx hy => exact B.mul_mem hx hy
  · intro hy
    have h1 : B = Algebra.adjoin k S := by
      rw [hS, ← Subalgebra.coe_val, Algebra.adjoin_image, hs, Algebra.map_top, Subalgebra.range_val]
    have h2 : Algebra.adjoin k S ≤ (Algebra.adjoin A S).restrictScalars k :=
      Algebra.adjoin_le Algebra.subset_adjoin
    rw [h1] at hy
    exact h2 hy

theorem normalizedLogConductor2 {A B : Subalgebra k K} (W : ValuationSubring K) (hAB : A ≤ B)
    (hBMem14 : ∀ b ∈ B, b ∈ W) [Algebra.FiniteType k B] (hint : ∀ b ∈ B, IsIntegral A b)
    (p₁ p₂ : A) (h₁ : W.valuation (p₁ : K) < 1) (h₂ : W.valuation (p₂ : K) < 1)
    (hcov : ∀ b ∈ B, ∃ a ∈ A, ∃ β ∈ B, ∃ γ ∈ B, b = a + p₁ * β + p₂ * γ) :
    ∃ u ∈ A, W.valuation u = 1 ∧ ∀ b ∈ B, u * b ∈ A := by
  obtain ⟨N, hNSpec, hN⟩ := exists_fg_submodule_of_integral_finite_type hAB hint
  set P : Submodule A K := 1
  set I : Ideal A := Ideal.span {p₁, p₂}
  have hle : N.map P.mkQ ≤ I • N.map P.mkQ := by
    rw [← Submodule.map_smul'']
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, ha, β, hβ, γ, hγ, rfl⟩ := hcov b ((hN b).1 hb)
    refine ⟨p₁ • β + p₂ • γ, Submodule.add_mem _
      (Submodule.smul_mem_smul (Ideal.subset_span (by simp)) ((hN β).2 hβ))
      (Submodule.smul_mem_smul (Ideal.subset_span (by simp)) ((hN γ).2 hγ)), ?_⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine Submodule.mem_one.2 ⟨⟨-a, A.neg_mem ha⟩, ?_⟩
    simp only [Algebra.smul_def]
    change -a = _
    simp
  obtain ⟨r, hr1, hr⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I _ (hNSpec.map _) hle
  have hValLeOne : ∀ c : A, W.valuation (c : K) ≤ 1 := fun c =>
    (W.valuation_le_one_iff _).2 (hBMem14 _ (hAB c.2))
  have hI : W.valuation ((r - 1 : A) : K) < 1 := by
    obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hr1
    rw [← hcd]
    push_cast
    refine W.valuation.map_add_lt ?_ ?_
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hValLeOne c)) h₁
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hValLeOne d)) h₂
  refine ⟨r, r.2, ?_, fun b hb => ?_⟩
  · have : (r : K) = 1 + ((r - 1 : A) : K) := by push_cast; ring
    rw [this, W.valuation.map_add_eq_of_lt_left (by rwa [map_one]), map_one]
  · have := hr _ (Submodule.mem_map_of_mem ((hN b).2 hb))
    rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
    obtain ⟨y, hy⟩ := Submodule.mem_one.1 this
    rw [Algebra.smul_def] at hy
    change _ = (r : K) * b at hy
    rw [← hy]
    exact y.2

theorem le_of_mul_le_mul_right3 {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b c : Γ} (hc : c ≠ 0)
    (h : a * c ≤ b * c) : a ≤ b := by
  exact le_of_mul_le_mul_right h (zero_lt_iff.2 hc)

theorem valuation_algebraMap_eq_one3 {P : ValuationSubring K} (hP : ∀ c : k, algebraMap k K c ∈ P) {c : k}
    (hc : c ≠ 0) : P.valuation (algebraMap k K c) = 1 := by
  have h1 := hP c
  have h2 := hP c⁻¹
  have hu : IsUnit (⟨algebraMap k K c, h1⟩ : P) :=
    IsUnit.of_mul_eq_one (⟨_, h2⟩ : P) (Subtype.ext (by
      change algebraMap k K c * algebraMap k K c⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]))
  exact (P.valuation_eq_one_iff _).1 hu

theorem inv_not_mem_iff_valuation_lt_one {P : ValuationSubring K} {f : K} (hf : f ≠ 0) :
    f⁻¹ ∉ P ↔ P.valuation f < 1 := by
  rw [← P.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hf), inv_inv]

theorem ne_zero_of_valuation_eq_one {P : ValuationSubring K} {f : K} (h : P.valuation f = 1) : f ≠ 0 := by
  rintro rfl
  simp at h

variable [PerfectField k]

theorem exists_generator_and_unit_denominator (hChart22 : IntegralClosureChartProperties) (hDedekind3 : DedekindOverringProperties) (hPa : ApproximationConditions) (hPl : FieldProperties)
    (hModel26 : IsOneVariableFunctionField k K) (t : K) (W : ValuationSubring K) (ht : IsSeparatingTranscendental k t)
    (hW : Over k W) (htMem13 : t ∈ W) (hNeTop13 : W ≠ ⊤) :
    ∃ x ∈ integralClosureAdjoin k t, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧
      ∀ b ∈ integralClosureAdjoin k t, u * b ∈ Algebra.adjoin k {t, x} := by
  classical
  set B := integralClosureAdjoin k t with hBDef
  obtain ⟨⟨hCover, -, -⟩, hExtSpec, -⟩ := hChart22 k K hModel26 t ht.1
  have hBMem14 : ∀ b ∈ B, b ∈ W := fun b hb => (hExtSpec W hW).2 htMem13 hb
  have : Algebra.FiniteType k B := hCover.finiteType
  have : IsDedekindDomain B := hCover.isDedekind
  obtain ⟨fractionData, hSubringSpec, hFractionSpec⟩ := hDedekind3 K B.toSubring hCover.isDedekind hCover.fraction
  have hIntersect : ∀ f : K, (∀ P : ValuationSubring K, (B.toSubring : Set K) ⊆ P → f ∈ P) → f ∈ B :=
    fun f h => fractionData B.toSubring le_rfl f h
  have hBSubW : (B.toSubring : Set K) ⊆ W := fun b hb => hBMem14 b hb
  have : IsDiscreteValuationRing W := (((hPl k K hModel26).2.2.2 W hW).1 hNeTop13).1
  obtain ⟨ϖ, hVarpiMem, hVarpiNe, hValLtOne, hϖ⟩ : ∃ ϖ ∈ B, ϖ ≠ 0 ∧ W.valuation ϖ < 1 ∧
      ∀ f : K, W.valuation f < 1 → ∃ w : K, W.valuation w ≤ 1 ∧ f = w * ϖ := by
    obtain ⟨piW, hPiIrred⟩ := IsDiscreteValuationRing.exists_irreducible W
    have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer piW).1 hPiIrred
    obtain ⟨s, hs, hsSpec, hsEq⟩ := (hFractionSpec W hBSubW).1 (piW : K) piW.2
    have hs0 : s ≠ 0 := ne_zero_of_valuation_eq_one hsSpec
    have hPiCoeNeZero : (piW : K) ≠ 0 := fun h => hPiIrred.ne_zero (Subtype.ext h)
    refine ⟨s * piW, hsEq, mul_ne_zero hs0 hPiCoeNeZero, ?_, fun f hf => ?_⟩
    · rw [map_mul, hsSpec, one_mul]
      exact (W.valuation_lt_one_iff piW).1 (by rw [hmax]; exact Ideal.mem_span_singleton_self _)
    · have hfMemW : f ∈ W := (W.valuation_le_one_iff f).1 hf.le
      have hm : (⟨f, hfMemW⟩ : W) ∈ IsLocalRing.maximalIdeal W := (W.valuation_lt_one_iff _).2 hf
      rw [hmax] at hm
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hm
      refine ⟨a * s⁻¹, ?_, ?_⟩
      · rw [map_mul, map_inv₀, hsSpec, inv_one, mul_one]
        exact (W.valuation_le_one_iff _).2 a.2
      · have : f = a * piW := (congrArg Subtype.val ha).symm
        rw [this]
        field_simp
  have hValLeVarpi : ∀ f : K, W.valuation f < 1 → W.valuation f ≤ W.valuation ϖ := by
    intro f hf
    obtain ⟨w, hw, rfl⟩ := hϖ f hf
    rw [map_mul]
    exact mul_le_of_le_one_left' hw
  set φ : B →+* W := (B.val.toRingHom).codRestrict W (fun b => hBMem14 b b.2)
  set Q : Ideal B := (IsLocalRing.maximalIdeal W).comap φ
  have hMemQIff : ∀ b : B, b ∈ Q ↔ W.valuation (b : K) < 1 := fun b => W.valuation_lt_one_iff (φ b)
  have hQMax : Q.IsMaximal := by
    refine Ring.DimensionLEOne.maximalOfPrime ?_ inferInstance
    intro h
    have : (⟨ϖ, hVarpiMem⟩ : B) ∈ Q := (hMemQIff _).2 hValLtOne
    rw [h, Ideal.mem_bot] at this
    exact hVarpiNe (congrArg Subtype.val this)
  letI : Field (B ⧸ Q) := Ideal.Quotient.field Q
  have : Algebra.FiniteType k (B ⧸ Q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Q) (Ideal.Quotient.mkₐ_surjective k Q)
  have : Module.Finite k (B ⧸ Q) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ Q)
  have : Algebra.IsSeparable k (B ⧸ Q) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hMkAeval : ∀ (b : B) (p : k[X]),
      Ideal.Quotient.mk Q (aeval b p) = aeval (Ideal.Quotient.mk Q b) p :=
    fun b p => (aeval_algHom_apply (Ideal.Quotient.mkₐ k Q) b p).symm
  obtain ⟨α0, hα0⟩ := Field.exists_primitive_element k (B ⧸ Q)
  obtain ⟨α, hAdjoinTop, hAlphaNe⟩ : ∃ α : B ⧸ Q, k⟮α⟯ = ⊤ ∧ α ≠ 0 := by
    by_cases h : α0 = 0
    · refine ⟨1, ?_, one_ne_zero⟩
      rw [IntermediateField.adjoin_one, ← hα0, h, IntermediateField.adjoin_zero]
    · exact ⟨α0, hα0, h⟩
  have hgen : ∀ z : B ⧸ Q, ∃ p : k[X], aeval α p = z := by
    intro z
    have : z ∈ (k⟮α⟯).toSubalgebra := by rw [hAdjoinTop]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic α), Algebra.adjoin_singleton_eq_range_aeval] at this
    obtain ⟨p, hp⟩ := this
    exact ⟨p, hp⟩
  set g := minpoly k α with hgDef
  have hsep : g.Separable := Algebra.IsSeparable.isSeparable k α
  have hg0 : g.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral α) hAlphaNe
  have hAevalG : aeval α g = 0 := minpoly.aeval k α
  have htMem2 : t ∈ B := by
    rw [hBDef, integralClosureAdjoin, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
    exact isIntegral_algebraMap (R := Algebra.adjoin k {t}) (A := K)
      (x := ⟨t, Algebra.subset_adjoin rfl⟩)
  set tB : B := ⟨t, htMem2⟩
  set minPoly := minpoly k (Ideal.Quotient.mk Q tB)
  set evalPoly : K := aeval t minPoly with hEvalDef3
  have hEvalMemB : evalPoly ∈ B := by
    rw [hEvalDef3, show t = (tB : K) from rfl, ← aeval_subalgebra_coe]
    exact (aeval tB minPoly).2
  have hEvalValLtOne : W.valuation evalPoly < 1 := by
    have : aeval tB minPoly ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, hMkAeval]
      exact minpoly.aeval k _
    rw [hMemQIff, aeval_subalgebra_coe] at this
    exact this
  have hEvalNonzero : evalPoly ≠ 0 := fun h0 =>
    ht.1 ⟨minPoly, minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), h0⟩

  have hValLeOneB : ∀ b ∈ B, W.valuation b ≤ 1 := fun b hb => (W.valuation_le_one_iff b).2 (hBMem14 b hb)
  have hcoe : ∀ (b : B) (p : k[X]), ((aeval b p : B) : K) = aeval (b : K) p :=
    fun b p => aeval_subalgebra_coe p B b
  obtain ⟨x0, hx0⟩ := Ideal.Quotient.mk_surjective α
  obtain ⟨x1, hxOneLift, hx1⟩ : ∃ x1 : B, Ideal.Quotient.mk Q x1 = α ∧
      ¬ W.valuation (aeval (x1 : K) g) ≤ W.valuation ϖ ^ 2 := by
    by_contra hcon
    push_neg at hcon
    set varpiB : B := ⟨ϖ, hVarpiMem⟩
    have hVarpiMemQ : varpiB ∈ Q := (hMemQIff _).2 hValLtOne
    have e0 := hcon x0 hx0
    have e1 := hcon (x0 + varpiB) (by rw [map_add, hx0, Ideal.Quotient.eq_zero_iff_mem.2 hVarpiMemQ, add_zero])
    obtain ⟨c, hc⟩ := binomExpansion (g.map (algebraMap k B)) x0 varpiB
    rw [derivative_map, eval_map_algebraMap, eval_map_algebraMap, eval_map_algebraMap] at hc
    have hc' := congrArg Subtype.val hc
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, hcoe] at hc' e1
    have key : aeval (x0 : K) (derivative g) * ϖ =
        aeval ((x0 : K) + ϖ) g - aeval (x0 : K) g - (c : K) * ϖ ^ 2 := by
      rw [hc']
      ring
    have hle : W.valuation (aeval (x0 : K) (derivative g)) * W.valuation ϖ ≤
        W.valuation ϖ * W.valuation ϖ := by
      rw [← map_mul, key, ← pow_two]
      refine W.valuation.map_sub_le (W.valuation.map_sub_le e1 e0) ?_
      rw [map_mul, map_pow]
      exact mul_le_of_le_one_left' (hValLeOneB _ c.2)
    have hDerivValLt : W.valuation (aeval (x0 : K) (derivative g)) < 1 :=
      lt_of_le_of_lt (le_of_mul_le_mul_right3 (by simpa using hVarpiNe) hle) hValLtOne
    have : Ideal.Quotient.mk Q (aeval x0 (derivative g)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 ((hMemQIff _).2 (by rwa [hcoe]))
    rw [hMkAeval, hx0] at this
    exact hsep.aeval_derivative_ne_zero hAevalG this

  have hEvalInAll : ∀ P : ValuationSubring K, (B.toSubring : Set K) ⊆ P → evalPoly ∈ P := fun P hP => hP hEvalMemB
  set S : Finset (ValuationSubring K) := (hSubringSpec evalPoly⁻¹).toFinset with hS4
  have hSMemIff : ∀ P, P ∈ S ↔ (B.toSubring : Set K) ⊆ P ∧ P.valuation evalPoly < 1 := by
    intro P
    rw [hS4, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, inv_not_mem_iff_valuation_lt_one hEvalNonzero]
  have hWMemS : W ∈ S := (hSMemIff W).2 ⟨hBSubW, hEvalValLtOne⟩
  have hEvalSqNeZero : evalPoly ^ 2 ≠ 0 := pow_ne_zero 2 hEvalNonzero
  obtain ⟨x, hxS, hxSpec⟩ := hPa K B.toSubring hCover.isDedekind hCover.fraction S
    (fun P => if P = W then (x1 : K) else 0) (evalPoly ^ 2)⁻¹ (fun P hP => ((hSMemIff P).1 hP).1)
  have hsplit : ∀ P : ValuationSubring K, ∀ a : K,
      x - a = evalPoly ^ 2 * ((evalPoly ^ 2)⁻¹ * (x - a)) := fun P a => by field_simp
  have hxB : x ∈ B := hIntersect x fun P hP => by
    by_cases hPMem15 : P ∈ S
    · have hMemP : (if P = W then (x1 : K) else 0) ∈ P := by
        split_ifs
        · exact hP x1.2
        · exact P.zero_mem
      have := add_mem hMemP (mul_mem (pow_mem (hEvalInAll P hP) 2) (hxS P hPMem15))
      rwa [← hsplit P, add_sub_cancel] at this
    · exact hxSpec P hPMem15 hP
  have hxW : W.valuation (x - x1) ≤ W.valuation ϖ ^ 2 := by
    have h1 := hxS W hWMemS
    rw [if_pos rfl] at h1
    rw [hsplit W, map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 h1))
      (pow_le_pow_left' (hValLeVarpi _ hEvalValLtOne) 2)
  have hxP : ∀ P ∈ S, P ≠ W → P.valuation x < 1 := by
    intro P hPMem15 hPEq15
    have h1 := hxS P hPMem15
    rw [if_neg hPEq15, sub_zero] at h1
    have : x = evalPoly ^ 2 * ((evalPoly ^ 2)⁻¹ * x) := by field_simp
    rw [this, map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((P.valuation_le_one_iff _).2 h1))
      (pow_lt_one' ((hSMemIff P).1 hPMem15).2 two_ne_zero)
  set xB : B := ⟨x, hxB⟩
  have hVarpiSqLt : W.valuation ϖ ^ 2 < 1 := pow_lt_one' hValLtOne two_ne_zero
  have hMkEq : Ideal.Quotient.mk Q xB = α := by
    rw [← hxOneLift, Ideal.Quotient.eq, hMemQIff]
    exact lt_of_le_of_lt hxW hVarpiSqLt

  have hAevalMem : ∀ p : k[X], aeval x p ∈ B := fun p => by
    rw [show x = (xB : K) from rfl, ← hcoe]
    exact (aeval xB p).2
  obtain ⟨hx, hxDef⟩ : ∃ y : K, y = aeval x g := ⟨_, rfl⟩
  have hhxMemB : hx ∈ B := hxDef ▸ hAevalMem g
  have hdiff : W.valuation (hx - aeval (x1 : K) g) ≤ W.valuation ϖ ^ 2 := by
    obtain ⟨d, hd⟩ := sub_dvd_eval_sub xB x1 (g.map (algebraMap k B))
    rw [eval_map_algebraMap, eval_map_algebraMap] at hd
    have hd' := congrArg Subtype.val hd
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, hcoe] at hd'
    rw [hxDef, show x = (xB : K) from rfl, hd', map_mul]
    exact le_trans (mul_le_of_le_one_right' (hValLeOneB _ d.2)) hxW
  have hhxValLtOne : W.valuation hx < 1 := by
    have : aeval xB g ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, hMkAeval, hMkEq, hAevalG]
    rw [hMemQIff, hcoe] at this
    rwa [hxDef]
  have hhxNotLeSq : ¬ W.valuation hx ≤ W.valuation ϖ ^ 2 := fun h => hx1 (by
    have e : aeval (x1 : K) g = hx - (hx - aeval (x1 : K) g) := by ring
    rw [e]
    exact W.valuation.map_sub_le h hdiff)
  have hxNeZero : hx ≠ 0 := fun h0 => hhxNotLeSq (by rw [h0, map_zero]; exact zero_le')
  have hhxValMax : ∀ f : K, W.valuation f < 1 → W.valuation f ≤ W.valuation hx := by
    obtain ⟨w, hw, hwe⟩ := hϖ hx hhxValLtOne
    have hw1 : W.valuation w = 1 := by
      refine le_antisymm hw (not_lt.1 fun hlt => hhxNotLeSq ?_)
      obtain ⟨w', hw', hwEq⟩ := hϖ w hlt
      rw [hwe, hwEq, map_mul, map_mul, pow_two, mul_assoc]
      exact mul_le_of_le_one_left' hw'
    intro f hf
    rw [hwe, map_mul, hw1, one_mul]
    exact hValLeVarpi f hf
  have hValOneOff : ∀ P ∈ S, P ≠ W → P.valuation hx = 1 := by
    intro P hPMem15 hPEq15
    have hP := ((hSMemIff P).1 hPMem15).1
    have hAlgMem : ∀ c : k, algebraMap k K c ∈ P := fun c => hP (B.algebraMap_mem c)
    have e := congrArg (aeval x) (divX_mul_X_add g)
    simp only [map_add, map_mul, aeval_X, aeval_C] at e
    rw [hxDef, ← e]
    refine (P.valuation.map_add_eq_of_lt_right ?_).trans (valuation_algebraMap_eq_one3 hAlgMem hg0)
    rw [valuation_algebraMap_eq_one3 hAlgMem hg0, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((P.valuation_le_one_iff _).2 (hP (hAevalMem _))))
      (hxP P hPMem15 hPEq15)

  have hDecomp : ∀ q ∈ B, W.valuation q < 1 → ∃ β ∈ B, ∃ γ ∈ B, q = evalPoly * β + hx * γ := by
    intro q hqMem hqValLt
    have hDivMem : ∀ P ∈ S, q / hx ∈ P := by
      intro P hP
      rw [← P.valuation_le_one_iff, map_div₀]
      by_cases hPEq15 : P = W
      · subst hPEq15
        exact (div_le_one₀ (zero_lt_iff.2 (by simpa using hxNeZero))).2 (hhxValMax q hqValLt)
      · rw [hValOneOff P hP hPEq15, div_one, P.valuation_le_one_iff]
        exact ((hSMemIff P).1 hP).1 hqMem
    obtain ⟨γ, hGammaSpec, hGammaSpec8⟩ := hPa K B.toSubring hCover.isDedekind hCover.fraction S
      (fun _ => q / hx) evalPoly⁻¹ (fun P hP => ((hSMemIff P).1 hP).1)
    have hGammaMem : γ ∈ B := hIntersect γ fun P hP => by
      by_cases hPMem15 : P ∈ S
      · have e : γ = q / hx + evalPoly * (evalPoly⁻¹ * (γ - q / hx)) := by field_simp; ring
        rw [e]
        exact add_mem (hDivMem P hPMem15) (mul_mem (hEvalInAll P hP) (hGammaSpec P hPMem15))
      · exact hGammaSpec8 P hPMem15 hP
    refine ⟨(q - hx * γ) / evalPoly, hIntersect _ fun P hP => ?_, γ, hGammaMem, by field_simp; ring⟩
    by_cases hPMem15 : P ∈ S
    · have e : (q - hx * γ) / evalPoly = -hx * (evalPoly⁻¹ * (γ - q / hx)) := by field_simp; ring
      rw [e]
      exact mul_mem (neg_mem (hP hhxMemB)) (hGammaSpec P hPMem15)
    · have hinv : evalPoly⁻¹ ∈ P := by
        by_contra hc
        exact hPMem15 ((hSMemIff P).2 ⟨hP, (inv_not_mem_iff_valuation_lt_one hEvalNonzero).1 hc⟩)
      rw [div_eq_mul_inv]
      exact mul_mem (sub_mem (hP hqMem) (mul_mem (hP hhxMemB) (hP hGammaMem))) hinv
  have hsx : ({x} : Set K) ⊆ {t, x} := Set.singleton_subset_iff.2 (Set.mem_insert_of_mem t rfl)
  have hst : ({t} : Set K) ⊆ {t, x} := Set.singleton_subset_iff.2 (Set.mem_insert t {x})
  have hAB : Algebra.adjoin k {t, x} ≤ B := Algebra.adjoin_le (by
    rintro y (rfl | rfl)
    exacts [htMem2, hxB])
  have hint : ∀ b ∈ B, IsIntegral (Algebra.adjoin k {t, x}) b := by
    intro b hb
    rw [hBDef, integralClosureAdjoin, Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at hb
    exact is_integral_of_subalgebra_le3 (Algebra.adjoin_mono hst) hb
  have hA1 : evalPoly ∈ Algebra.adjoin k {t, x} :=
    Algebra.adjoin_mono hst (aeval_mem_adjoin_singleton k t)
  have hA2 : hx ∈ Algebra.adjoin k {t, x} :=
    hxDef ▸ Algebra.adjoin_mono hsx (aeval_mem_adjoin_singleton k x)
  obtain ⟨u, huSpec, hu1, hValOne25⟩ := normalizedLogConductor2 W hAB hBMem14 hint ⟨evalPoly, hA1⟩ ⟨hx, hA2⟩ hEvalValLtOne hhxValLtOne (by
    intro b hb
    obtain ⟨p, hp⟩ := hgen (Ideal.Quotient.mk Q ⟨b, hb⟩)
    have hq : W.valuation (b - aeval x p) < 1 := by
      have : (⟨b, hb⟩ - aeval xB p : B) ∈ Q := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hMkAeval, hMkEq, hp, sub_self]
      have := (hMemQIff _).1 this
      rw [Subalgebra.coe_sub, hcoe] at this
      exact this
    obtain ⟨β, hβ, γ, hγ, hqEq⟩ := hDecomp _ (B.sub_mem hb (hAevalMem p)) hq
    refine ⟨aeval x p, Algebra.adjoin_mono hsx (aeval_mem_adjoin_singleton k x), β, hβ, γ, hγ, ?_⟩
    change b = aeval x p + evalPoly * β + hx * γ
    linear_combination hqEq)
  exact ⟨x, hxB, u, huSpec, hu1, hValOne25⟩

end effective_monic_relation_proof

theorem effective_monic_relation_proof : LocalGeneratorImplication := by
  intro _ _ hChart22 hDedekind3 hPa hPl k K _ _ _ _ hModel26 t W ht hW htMem13
  by_cases hNeTop13 : W = ⊤
  · obtain ⟨W', hW', hinv⟩ : ∃ W' : ValuationSubring K, Over k W' ∧ t⁻¹ ∉ W' := by
      by_contra hcon
      push_neg at hcon
      exact ht.1 (IsAlgebraic.inv_iff.1 (((hPl k K hModel26).2.1 t⁻¹).1 hcon))
    have htMem : t ∈ W' := (W'.mem_or_inv_mem t).resolve_right hinv
    have hWPrimeNeTop : W' ≠ ⊤ := fun h => hinv (h ▸ trivial)
    obtain ⟨x, hx, u, hu, hu1, hValOne25⟩ :=
      effective_monic_relation_proof.exists_generator_and_unit_denominator hChart22 hDedekind3 hPa hPl hModel26 t W' ht hW' htMem hWPrimeNeTop
    refine ⟨x, hx, u, hu, ?_, hValOne25⟩
    subst hNeTop13
    have hu0 : u ≠ 0 := effective_monic_relation_proof.ne_zero_of_valuation_eq_one hu1
    exact (ValuationSubring.valuation_eq_one_iff ⊤ ⟨u, trivial⟩).1
      (IsUnit.of_mul_eq_one (⟨u⁻¹, trivial⟩ : (⊤ : ValuationSubring K))
        (Subtype.ext (mul_inv_cancel₀ hu0)))
  · exact effective_monic_relation_proof.exists_generator_and_unit_denominator hChart22 hDedekind3 hPa hPl hModel26 t W ht hW htMem13 hNeTop13

end ArithmeticCore.SmoothCurveData
