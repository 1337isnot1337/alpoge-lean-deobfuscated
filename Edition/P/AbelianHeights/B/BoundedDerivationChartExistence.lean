/- Reading edition
Proves existence of a chart ring with generators, monic relations and fraction
representations where derivatives of generators become integral after multiplying by a
bounded power of ℓ.
-/

module
public import P.AbelianHeights.G.GaussValuationPolynomialRings
public import P.AbelianHeights.G.GaussValuationExtension
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Algebraic.Integral

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Neron2.derivationChartImpliesScaled

open IsDedekindDomain NumberField boundedDerivationChartExists
open scoped WithZero

public theorem bounded_derivation_chart_exists_holds : boundedDerivationChartExists := by
  intro hloc L K _ _ _ _ g δ l w u D hl hlMem hu hfin hδ hEst
  classical
  set F := IntermediateField.adjoin L (Set.range u)
  haveI : FiniteDimensional F K := hfin
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap L F).injective
  haveI : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.of_finite F K
  obtain ⟨O, hO, hqMem, hq⟩ := exists_gauss_valuation_extension L K g u w hu inferInstance
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer L
  have hPiNe : π ≠ 0 := by
    rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have hPiLt : w.valuation L π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hrank := (hq π hPiNe hPiLt).2
  have hlLt : w.valuation L (l : L) < 1 := by
    have h := (w.valuation_lt_one_iff_mem (K := L) (l : 𝓞 L)).2 hlMem
    simpa using h
  have hD : ∀ j k, D j (u k) ∈ ({0, 1} : Set K) := fun j k => by
    rw [hEst]; split_ifs <;> simp
  let G : ValuationSubring F := O.comap (algebraMap F K)
  haveI : IsDiscreteValuationRing G :=
    isDiscreteValuationRing_comap_adjoin u w π O hu hO hqMem hPiNe hPiLt hrank
  letI : Algebra G K := ((algebraMap F K).comp (algebraMap G F)).toAlgebra
  haveI : IsScalarTower G F K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let C := integralClosure G K
  haveI : IsDedekindDomain C := integralClosure.isDedekindDomain G F K
  haveI : IsFractionRing C K := integralClosure.isFractionRing_of_finite_extension F K
  haveI : Module.Finite G C := IsIntegralClosure.finite G F K C
  have hMemC : ∀ y : K, y ∈ F → y ∈ O → y ∈ C := fun y hy hyO =>
    (integralClosure G K).algebraMap_mem (⟨⟨y, hy⟩, hyO⟩ : G)
  have hrange : ∀ z : K, z ∈ (algebraMap C K).range ↔ z ∈ C := fun z =>
    ⟨by rintro ⟨c, rfl⟩; exact c.2, fun hz => ⟨⟨z, hz⟩, rfl⟩⟩
  have hBaseMemF : ∀ c : L, algebraMap L K c ∈ F := fun c => IntermediateField.algebraMap_mem F c
  have huMem : ∀ i, u i ∈ F := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have hAevalMemF : ∀ P : MvPolynomial (Fin g) L, MvPolynomial.aeval u P ∈ F := fun P => by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    exact sum_mem fun d _ => mul_mem (hBaseMemF _) (prod_mem fun i _ => pow_mem (huMem i) _)
  have hUMemO : ∀ i, u i ∈ O := fun i => by
    have h := (hO (MvPolynomial.X i)).2 (fun d => by
      rw [MvPolynomial.coeff_X']; split_ifs <;> simp)
    rwa [MvPolynomial.aeval_X] at h
  have hAevalMemC : ∀ P ∈ integralCoeffPolys w g, MvPolynomial.aeval u P ∈ C := fun P hP =>
    hMemC _ (hAevalMemF P) ((hO P).2 hP)
  have hIntegralCoeffs : ∀ P : MvPolynomial (Fin g) L, (∀ d, w.valuation L (P.coeff d) ≤ 1) →
      (∃ d, w.valuation L (P.coeff d) = 1) → (MvPolynomial.aeval u P)⁻¹ ∈ C := fun P hP hP1 =>
    hMemC _ (inv_mem (hAevalMemF P)) (inv_aeval_primitive_mem u w π O hO hPiNe hPiLt hrank P hP hP1)
  have hPiF : algebraMap L K π ∈ F := hBaseMemF π
  have hPiO : algebraMap L K π ∈ O := (hqMem π).2 hPiLt.le
  let piElem : G := ⟨⟨_, hPiF⟩, hPiO⟩
  have hPiMemMaximal : piElem ∈ IsLocalRing.maximalIdeal G := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rintro ⟨v, hv⟩
    have h1 : ((((v⁻¹ : Gˣ) : G) : F) : K) ∈ O := ((v⁻¹ : Gˣ) : G).2
    have h2 : algebraMap L K π * ((((v⁻¹ : Gˣ) : G) : F) : K) = 1 := by
      have h := congrArg (fun z : G => ((z : F) : K)) v.mul_inv
      rw [hv] at h
      exact h
    have h3 : (algebraMap L K π)⁻¹ ∈ O := by
      rw [inv_eq_of_mul_eq_one_right h2]; exact h1
    rw [← map_inv₀, hqMem, map_inv₀, hπ, ← WithZero.exp_neg, neg_neg,
      WithZero.exp_le_one_iff] at h3
    norm_num at h3
  have hValLt : ∀ v : HeightOneSpectrum C, v.valuation K (algebraMap L K π) < 1 := by
    intro v
    haveI : v.asIdeal.IsMaximal := v.isMaximal
    haveI : (v.asIdeal.under G).IsMaximal :=
      Ideal.isMaximal_under_of_isIntegral_of_isMaximal v.asIdeal
    have hmax : v.asIdeal.under G = IsLocalRing.maximalIdeal G := IsLocalRing.eq_maximalIdeal this
    have hmem : algebraMap G C piElem ∈ v.asIdeal := by
      have h : piElem ∈ v.asIdeal.under G := hmax ▸ hPiMemMaximal
      exact h
    exact (v.valuation_lt_one_iff_mem (K := K) (algebraMap G C piElem)).2 hmem
  have hScaledMem : ∀ j, ∀ x ∈ C, (l : K) ^ (2 * padicValNat l δ.factorial + 2) * D j x ∈ C := by
    intro j x hx
    rw [← hrange]
    exact prime_pow_mul_derivation_mem_range hloc w u hl hlLt hu hfin hδ hπ C
      (fun c hc => (hrange _).2 (hMemC _ (hBaseMemF c) ((hqMem c).2 hc)))
      (fun i => (hrange _).2 (hMemC _ (huMem i) (hUMemO i)))
      (fun P hP hP1 => (hrange _).2 (hIntegralCoeffs P hP hP1)) hValLt (D j) (hD j) ((hrange x).2 hx)
  obtain ⟨n, c, hc⟩ := Module.Finite.exists_fin (R := G) (M := C)
  have hSpan : ∀ z : C, ∃ a : Fin n → G, ∑ i, a i • c i = z := fun z => by
    have h : z ∈ Submodule.span G (Set.range c) := hc ▸ Submodule.mem_top
    exact (Submodule.mem_span_range_iff_exists_fun G).1 h
  have hcoe : ∀ a : Fin n → G,
      (((∑ i, a i • c i : C)) : K) = ∑ i, ((a i : F) : K) * (c i : K) := by
    intro a
    rw [AddSubmonoidClass.coe_finset_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [SetLike.val_smul, Algebra.smul_def]
    rfl
  have hgen : ∀ k : Fin n, ∃ (S : MvPolynomial (Fin g) L)
      (P : Polynomial (MvPolynomial (Fin g) L)),
      S ∈ integralCoeffPolys w g ∧ (∃ d, w.valuation L (S.coeff d) = 1) ∧ P.Monic ∧
      (∀ i, P.coeff i ∈ integralCoeffPolys w g) ∧
      (P.map (MvPolynomial.aeval u).toRingHom).eval (MvPolynomial.aeval u S * c k) = 0 := by
    intro k
    obtain ⟨p, hMonic, hp⟩ := (mem_integralClosure_iff G K).1 (c k).2
    refine exists_integral_monic_relation w u O hO hqMem hπ hrank hu (p.map (algebraMap G K))
      (hMonic.map _) (fun i => ?_) ?_
    · rw [Polynomial.coeff_map]; exact ⟨((p.coeff i : G) : F).2, (p.coeff i).2⟩
    · rw [Polynomial.eval_map]; exact hp
  choose S P hS hS1 hCoordEq23 hPc hSpan36 using hgen
  let b : Fin n → K := fun k => MvPolynomial.aeval u (S k) * c k
  have hbMem : ∀ k, b k ∈ C := fun k => mul_mem (hAevalMemC _ (hS k)) (c k).2
  have hSNe : ∀ k, MvPolynomial.aeval u (S k) ≠ 0 := fun k =>
    aeval_ne_zero_of_primitive w u hu (hS1 k)
  have hExistsCoeffs2 : ∀ t : Fin g × Fin n, ∃ a : Fin n → G,
      (l : K) ^ (2 * padicValNat l δ.factorial + 2) * D t.1 (b t.2) =
        ∑ i, ((a i : F) : K) * (c i : K) := by
    intro t
    obtain ⟨a, ha⟩ := hSpan ⟨_, hScaledMem t.1 _ (hbMem t.2)⟩
    exact ⟨a, by rw [← hcoe, ha]⟩
  choose a ha using hExistsCoeffs2
  choose s p hs hs1 hp hBase48 using fun idx28 : (Fin g × Fin n) × Fin n =>
    exists_primitive_denominator2 w u O hO hu ((a idx28.1 idx28.2 : G) : F).2 (a idx28.1 idx28.2).2
  have hPrimitiveMul : ∀ P Q : MvPolynomial (Fin g) L,
      (P ∈ integralCoeffPolys w g ∧ ∃ d, w.valuation L (P.coeff d) = 1) →
      (Q ∈ integralCoeffPolys w g ∧ ∃ d, w.valuation L (Q.coeff d) = 1) →
      (P * Q ∈ integralCoeffPolys w g ∧ ∃ d, w.valuation L ((P * Q).coeff d) = 1) :=
    fun _ _ hP hQ => ⟨mul_mem hP.1 hQ.1,
      primitive_mul_of_primitive w u O hO hqMem hπ hrank hu hP.1 hP.2 hQ.1 hQ.2⟩
  have hProdMem : ∀ t : Finset (Fin n), (∏ k ∈ t, S k) ∈ integralCoeffPolys w g ∧
      ∃ d, w.valuation L ((∏ k ∈ t, S k).coeff d) = 1 := fun t =>
    primitive_prod w u O hO hqMem hπ hrank hu t S fun k _ => ⟨hS k, hS1 k⟩
  have hAuxProdPrimitive : ∀ t : Finset ((Fin g × Fin n) × Fin n),
      (∏ idx28 ∈ t, s idx28) ∈ integralCoeffPolys w g ∧
      ∃ d, w.valuation L ((∏ idx28 ∈ t, s idx28).coeff d) = 1 := fun t =>
    primitive_prod w u O hO hqMem hπ hrank hu t s fun idx28 _ => ⟨hs idx28, hs1 idx28⟩
  obtain ⟨h, hh⟩ : ∃ h : MvPolynomial (Fin g) L, h = (∏ k, S k) * ∏ idx28, s idx28 := ⟨_, rfl⟩
  have hEq := hh ▸ hPrimitiveMul _ _ (hProdMem Finset.univ) (hAuxProdPrimitive Finset.univ)
  have hInvMem : ∀ k,
      (MvPolynomial.aeval u (S k))⁻¹ ∈ chartRing4 w u (MvPolynomial.aeval u h) b := by
    intro k
    have hBound88 := hPrimitiveMul _ _ (hProdMem (Finset.univ.erase k)) (hAuxProdPrimitive Finset.univ)
    have e : h = S k * ((∏ k' ∈ Finset.univ.erase k, S k') * ∏ idx28, s idx28) := by
      rw [hh, ← mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    rw [e]
    exact inv_aeval_mem_closure_of_mul w u b _ _ hBound88.1 (aeval_ne_zero_of_primitive w u hu hBound88.2)
  have hInvEvalMem : ∀ idx28, (MvPolynomial.aeval u (s idx28))⁻¹ ∈
      chartRing4 w u (MvPolynomial.aeval u h) b := by
    intro idx28
    have hBound88 := hPrimitiveMul _ _ (hProdMem Finset.univ) (hAuxProdPrimitive (Finset.univ.erase idx28))
    have e : h = s idx28 * ((∏ k, S k) * ∏ hIntegralImage ∈ Finset.univ.erase idx28, s hIntegralImage) := by
      rw [hh, ← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ idx28)]; ring
    rw [e]
    exact inv_aeval_mem_closure_of_mul w u b _ _ hBound88.1 (aeval_ne_zero_of_primitive w u hu hBound88.2)
  have hcb : ∀ i, (c i : K) = (MvPolynomial.aeval u (S i))⁻¹ * b i := fun i => by
    simp only [b]; field_simp [hSNe i]
  refine ⟨h, n, b, P, hEq.1, hEq.2, aeval_ne_zero_of_primitive w u hu hEq.2,
    fun k => ⟨hCoordEq23 k, fun i => hPc k i, hSpan36 k⟩, ?_, ?_⟩
  ·
    intro x
    have hAlgebraic : IsAlgebraic G x :=
      (IsFractionRing.isAlgebraic_iff G F K).2 (Algebra.IsAlgebraic.isAlgebraic x)
    obtain ⟨y, hy0, hyx⟩ := hAlgebraic.exists_integral_multiple
    obtain ⟨a', ha'⟩ := hSpan ⟨_, hyx⟩
    have hyNe : ((y : F) : K) ≠ 0 := fun h0 => hy0 (Subtype.ext (Subtype.ext h0))
    have ex : x = ((y : F) : K)⁻¹ * ∑ i, ((a' i : F) : K) * (c i : K) := by
      rw [← hcoe, ha']
      change x = _ * (y • x)
      rw [Algebra.smul_def]
      change x = ((y : F) : K)⁻¹ * (((y : F) : K) * x)
      field_simp
    change IsFractionOf _ x
    rw [ex]
    have hElemCondition : ∀ z : G,
        IsFractionOf (chartRing4 w u (MvPolynomial.aeval u h) b) ((z : F) : K) := by
      intro z
      obtain ⟨sz, hCoords2, hLogHeight, huBound, hpz, hEvalOne⟩ := exists_primitive_denominator2 w u O hO hu ((z : F)).2 z.2
      exact ⟨_, aeval_mem_closure2 w u _ b hpz, _, aeval_mem_closure2 w u _ b hLogHeight,
        aeval_ne_zero_of_primitive w u hu huBound, hEvalOne⟩
    refine (hElemCondition y).inv2.mul (IsFractionOf.sum2 _ _ fun i _ => (hElemCondition (a' i)).mul ?_)
    exact ⟨b i, extra_mem_closure w u _ b i, _, aeval_mem_closure2 w u _ b (hS i), hSNe i,
      mul_comm _ _⟩
  ·
    intro j k
    rw [show D j (b k) = D (j, k).1 (b (j, k).2) from rfl, ha (j, k)]
    refine Subring.sum_mem _ fun i _ => ?_
    have hEvalNe : MvPolynomial.aeval u (s ((j, k), i)) ≠ 0 :=
      aeval_ne_zero_of_primitive w u hu (hs1 ((j, k), i))
    have e1 : ((a (j, k) i : F) : K) =
        MvPolynomial.aeval u (p ((j, k), i)) * (MvPolynomial.aeval u (s ((j, k), i)))⁻¹ := by
      rw [← hBase48 ((j, k), i)]; field_simp
    rw [e1, hcb i]
    exact mul_mem (mul_mem (aeval_mem_closure2 w u _ b (hp _)) (hInvEvalMem _))
      (mul_mem (hInvMem i) (extra_mem_closure w u _ b i))

end ArithmeticCore.AbelianHeights2.Neron2.derivationChartImpliesScaled
