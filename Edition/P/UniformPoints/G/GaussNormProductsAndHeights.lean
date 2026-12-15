/- Reading edition
Establishes Gauss norm formulas for constants and finite products, transports valuation
inequalities across embeddings and expresses products over embeddings using powers of
height.
-/

import P.UniformPoints.G.GaussValuationsAndChartPlaces
import P.UniformPoints.V.ValuationExtensionsAndProductBounds

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ValuationHeights
open MvPolynomial IntermediateField Set
open UniformBounds2 (ht)
open BoundContext (Over maxValuation2)

namespace ValuationTransfer
variable {k K M ι τ : Type} [Field k] [Field K] [Field M] [Algebra k K] [Algebra k M] [Fintype ι]

theorem gauss_norm_C (O : ValuationSubring K) (c : K) : hNormSmul O (C c : MvPolynomial τ K) = O.valuation c := by
  classical
  refine le_antisymm (Finset.sup_le fun α _ => ?_) ?_
  · rw [coeff_C]
    split_ifs <;> simp
  · by_cases c0 : c = 0
    · simp [c0]
    · have h := Finset.le_sup (f := fun α => O.valuation ((C c : MvPolynomial τ K).coeff α))
        (mem_support_iff.2 (show (C c : MvPolynomial τ K).coeff 0 ≠ 0 by rwa [coeff_zero_C]))
      rwa [coeff_zero_C] at h

theorem gauss_norm_prod (g : UniformPoints2.gaussLemmaStatement) (O : ValuationSubring K) {ν : Type} (T : Finset ν) (F : ν → MvPolynomial τ K) :
    hNormSmul O (∏ i ∈ T, F i) = ∏ i ∈ T, hNormSmul O (F i) := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, ← C_1, gauss_norm_C, map_one]
  | insert i T hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, g, ih]

theorem translateWitt (s : K →+* M) (hs : ∀ c, s (algebraMap k K c) = algebraMap k M c) {O : ValuationSubring K}
    {O' : ValuationSubring M} (h : ∀ x, s x ∈ O' ↔ x ∈ O) (y : ι → K) :
    (isGaussPlace k y O ↔ isGaussPlace k (s ∘ y) O') ∧ ∀ (τ τ' : Type) (F : MvPolynomial τ K) (G : MvPolynomial τ' K) (φ : K) (n : ℕ),
      O.valuation φ * hNormSmul O F ≤ hNormSmul O G * ht y O ^ n ↔
        O'.valuation (s φ) * hNormSmul O' (map s F) ≤ hNormSmul O' (map s G) * ht (s ∘ y) O' ^ n := by
  obtain ⟨e, e1, e2, hValMap, hRest⟩ := copyIndex s h
  have g : ∀ (τ : Type) (F : MvPolynomial τ K), e (hNormSmul O F) = hNormSmul O' (map s F) := fun τ F => by
    unfold hNormSmul
    rw [hRest, support_map_of_injective _ s.injective]
    simp only [coeff_map]
  have t : e (ht y O) = ht (s ∘ y) O' := by
    unfold ht maxValuation2
    rw [hValMap, hRest, map_one]
    rfl
  have p : ∀ (τ : Type) (P : MvPolynomial τ (MvPolynomial ι k)), map s (hScale8 y P) = hScale8 (s ∘ y) P := fun τ P => by
    have r : s.comp (aeval y : MvPolynomial ι k →ₐ[k] K).toRingHom = (aeval (s ∘ y) : MvPolynomial ι k →ₐ[k] M).toRingHom :=
      ringHom_ext (fun c => by simp [hs]) fun i => by simp
    unfold hScale8
    rw [MvPolynomial.map_map, r]
  refine ⟨and_congr (forall_congr' fun c => by rw [← hs, h]) (forall₄_congr fun τ δ P _ => ?_), fun τ τ' F G φ n => ?_⟩
  · rw [← p, ← g, ← t, ← map_pow, le_antisymm_iff, le_antisymm_iff, e2, e2]
  · rw [← e1, ← g, ← g, ← t, ← map_pow, ← map_mul, ← map_mul, e2]

theorem prod_gauss_valuation_eq_mul_height_pow (g : UniformPoints2.gaussLemmaStatement) {y : ι → K} [Fintype (K →ₐ[adjoin k (range y)] AlgebraicClosure K)]
    (ind : AlgebraicIndependent k (algebraMap K (AlgebraicClosure K) ∘ y)) {F : MvPolynomial τ K} {δ : ℕ}
    (m : ∀ α, (numeral k y F).coeff α ∈ adjoin k (range (algebraMap K (AlgebraicClosure K) ∘ y))) (h : ScaledPrimitiveForm k y δ F) :
    ∃ a : K, algebraMap K (AlgebraicClosure K) a ∈ adjoin k (range (algebraMap K (AlgebraicClosure K) ∘ y)) ∧ a ≠ 0 ∧
      ∀ O', isGaussPlace k (algebraMap K (AlgebraicClosure K) ∘ y) O' →
        ∏ s : K →ₐ[adjoin k (range y)] AlgebraicClosure K, hNormSmul O' (map s.toRingHom F) =
          O'.valuation (algebraMap K _ a) * ht (algebraMap K (AlgebraicClosure K) ∘ y) O' ^ δ := by
  obtain ⟨c, c0, P, hP, e⟩ := h
  obtain ⟨α, hα⟩ : ∃ α, P.coeff α ≠ 0 := by
    by_contra hn
    exact not_isUnit_zero (hP.1 0 fun α => zero_dvd_iff.2 (not_not.1 fun z => hn ⟨α, z⟩))
  have n0 : aeval (algebraMap K (AlgebraicClosure K) ∘ y) (P.coeff α) ≠ 0 := fun z => hα (algebraicIndependent_iff.1 ind _ z)
  have n1 : aeval (algebraMap K (AlgebraicClosure K) ∘ y) (P.coeff α) ∈
      adjoin k (range (algebraMap K (AlgebraicClosure K) ∘ y)) :=
    algebra_adjoin_le_adjoin k _ (by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩)
  have c1 : c ∈ adjoin k (range (algebraMap K (AlgebraicClosure K) ∘ y)) := by
    have h1 := m α
    have h2 : (numeral k y F).coeff α = c * aeval (algebraMap K (AlgebraicClosure K) ∘ y) (P.coeff α) := by
      rw [e, coeff_C_mul, hScale8, coeff_map]
      rfl
    have h3 := div_mem h1 n1
    rwa [h2, mul_div_cancel_right₀ _ n0] at h3
  have le : adjoin k (range (algebraMap K (AlgebraicClosure K) ∘ y)) ≤
      (IsScalarTower.toAlgHom k K (AlgebraicClosure K)).fieldRange := adjoin_le_iff.2 (by
    rintro _ ⟨i, rfl⟩
    exact ⟨y i, rfl⟩)
  obtain ⟨a, ha⟩ := le c1
  obtain rfl : algebraMap K (AlgebraicClosure K) a = c := ha
  refine ⟨a, c1, (map_ne_zero _).1 c0, fun O' v => ?_⟩
  rw [← gauss_norm_prod g, ← finprod_eq_prod_of_fintype, ← v.2 τ δ P hP, ← gauss_norm_C (τ := τ), ← g, ← e]
  rfl

end ValuationTransfer

open ValuationTransfer in
theorem height_consequence_of_gauss_norm (g : UniformPoints2.gaussLemmaStatement) (exists_polynomial_of_height_bound : UniformPoints2.degreeBoundFromValuations) (d0 : UniformPoints2.normCoeffsAndDegree) : UniformPoints2.extendedDegreeCalculus := by
  intro k K _ _ _ _ fg ι _ _ ac ne τ y tb
  have alg := tb.isAlgebraic_field
  have : Algebra.EssFiniteType k K := fg_top_iff.1 fg
  have : Algebra.EssFiniteType (adjoin k (range y)) K := Algebra.EssFiniteType.of_comp k _ _
  have : Module.Finite (adjoin k (range y)) K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have := Fintype.ofFinite (K →ₐ[adjoin k (range y)] AlgebraicClosure K)
  have ind : AlgebraicIndependent k (algebraMap K (AlgebraicClosure K) ∘ y) :=
    tb.1.map' (f := IsScalarTower.toAlgHom k K (AlgebraicClosure K)) (algebraMap K (AlgebraicClosure K)).injective
  have D := fun (τ : Type) (F : MvPolynomial τ K) => d0 k K fg ι ac ne τ y tb F
  have E := exists_polynomial_of_height_bound k (AlgebraicClosure K) ι _ ind
  have nz : ∀ {a : K}, a ≠ 0 → algebraMap K (AlgebraicClosure K) a ≠ 0 := fun h => (map_ne_zero _).2 h
  have one : ∀ φ ≠ (0 : K), ScaledPrimitiveForm k y 0 (C φ : MvPolynomial τ K) := fun φ hPhiNe7 => by
    classical
    refine ⟨∏ s : K →ₐ[adjoin k (range y)] AlgebraicClosure K, s φ,
      Finset.prod_ne_zero_iff.2 fun s _ => (map_ne_zero s).2 hPhiNe7, 1,
      ⟨fun q hq => isUnit_of_dvd_one (by simpa using hq 0), Nat.le_zero.1 (Finset.sup_le fun α _ => ?_)⟩, ?_⟩
    · rw [coeff_one]
      split_ifs <;> simp
    · unfold numeral hScale8
      rw [map_one, mul_one, finprod_eq_prod_of_fintype, map_prod]
      exact Finset.prod_congr rfl fun s _ => map_C _ _
  refine ⟨one, fun F δ δ' hF => ?_⟩
  obtain ⟨a, a1, a0, ha⟩ := prod_gauss_valuation_eq_mul_height_pow g ind (D _ F).1 hF
  refine ⟨fun G hG => ?_, fun τ' G hG hle => ?_⟩
  · obtain ⟨a', hMem125, hAlgNe, ha'⟩ := prod_gauss_valuation_eq_mul_height_pow g ind (D _ G).1 hG
    obtain ⟨m, hm⟩ := (D _ (F * G)).2.1 (mul_ne_zero ((D _ F).2.2 ⟨_, hF⟩) ((D _ G).2.2 ⟨_, hG⟩))
    obtain ⟨b, hMem126, hDenNe9, hb⟩ := prod_gauss_valuation_eq_mul_height_pow g ind (D _ (F * G)).1 hm
    have key := fun O' (v : isGaussPlace k (algebraMap K (AlgebraicClosure K) ∘ y) O') =>
      pow_comparison_of_mul_eq ((map_ne_zero O'.valuation).2 (nz a0)) ((map_ne_zero O'.valuation).2 (nz hAlgNe)) ((map_ne_zero O'.valuation).2 (nz hDenNe9))
        (H := ht (algebraMap K (AlgebraicClosure K) ∘ y) O') (n := δ) (n' := δ') (m := m) (by
          rw [← hb O' v, ← ha O' v, ← ha' O' v, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun s _ => by rw [map_mul, g])
    obtain ⟨p, -, h1⟩ := E _ (div_mem hMem126 (mul_mem a1 hMem125)) (div_ne_zero (nz hDenNe9) (mul_ne_zero (nz a0) (nz hAlgNe))) (δ + δ') m
      fun O' v => by rw [map_div₀, map_mul]; exact (key O' v).1
    obtain ⟨q, -, h2⟩ := E _ (div_mem (mul_mem a1 hMem125) hMem126) (div_ne_zero (mul_ne_zero (nz a0) (nz hAlgNe)) (nz hDenNe9)) m (δ + δ')
      fun O' v => by rw [map_div₀, map_mul]; exact (key O' v).2
    obtain rfl : m = δ + δ' := by omega
    exact hm
  obtain ⟨a', hMem125, hAlgNe, ha'⟩ := prod_gauss_valuation_eq_mul_height_pow g ind (D _ G).1 hG
  obtain ⟨φ, hPhiNe7, hφ⟩ := hle
  obtain ⟨b, hMem126, hDenNe9, hb⟩ := prod_gauss_valuation_eq_mul_height_pow g ind (D τ (C φ)).1 (one φ hPhiNe7)
  have fix : ∀ (s : K →ₐ[adjoin k (range y)] AlgebraicClosure K) (x : adjoin k (range y)),
      s.toRingHom x = algebraMap K (AlgebraicClosure K) x := fun s x =>
    (s.commutes x).trans (IsScalarTower.algebraMap_apply _ K _ x)
  have sk : ∀ (s : K →ₐ[adjoin k (range y)] AlgebraicClosure K) c,
      s.toRingHom (algebraMap k K c) = algebraMap k (AlgebraicClosure K) c := fun s c =>
    (fix s ⟨_, IntermediateField.algebraMap_mem _ c⟩).trans (IsScalarTower.algebraMap_apply k K _ c).symm
  have hEmbedFix : ∀ s : K →ₐ[adjoin k (range y)] AlgebraicClosure K,
      s.toRingHom ∘ y = algebraMap K (AlgebraicClosure K) ∘ y := fun s =>
    _root_.funext fun i => fix s ⟨_, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have key := fun O' (v : isGaussPlace k (algebraMap K (AlgebraicClosure K) ∘ y) O') =>
    prod_bound_and_factor_bound (p := fun s : K →ₐ[adjoin k (range y)] AlgebraicClosure K => O'.valuation (s.toRingHom φ))
      (b := O'.valuation (algebraMap K _ b)) (H := ht (algebraMap K (AlgebraicClosure K) ∘ y) O') ((map_ne_zero O'.valuation).2 (nz hAlgNe))
      (zero_lt_one.trans_le (le_max_left _ _)).ne' (fun s => by
        obtain ⟨t1, t2⟩ := translateWitt s.toRingHom (sk s) (O := O'.comap s.toRingHom) (O' := O') (fun _ => Iff.rfl) y
        have h1 := (t2 _ _ F G φ 0).1 (hφ _ (t1.2 (by rw [hEmbedFix]; exact v)))
        rwa [pow_zero, mul_one] at h1) (by
        have h1 := hb O' v
        rw [pow_zero, mul_one] at h1
        rw [← h1]
        exact Finset.prod_congr rfl fun s _ => by rw [map_C, gauss_norm_C]) (ha O' v) (ha' O' v)
  obtain ⟨p, -, h1⟩ := E _ (div_mem (mul_mem hMem126 a1) hMem125) (div_ne_zero (mul_ne_zero (nz hDenNe9) (nz a0)) (nz hAlgNe)) δ' δ
    fun O' v => by rw [map_div₀, map_mul]; exact (key O' v).1
  have le : δ ≤ δ' := by omega
  refine ⟨le, b * a / a' / φ, div_ne_zero (div_ne_zero (mul_ne_zero hDenNe9 a0) hAlgNe) hPhiNe7, fun O v => ?_⟩
  obtain ⟨O', hO⟩ := ValuationTransfer.ext (algebraMap K (AlgebraicClosure K)) O
  obtain ⟨t1, t2⟩ := translateWitt (algebraMap K (AlgebraicClosure K)) (fun c => (IsScalarTower.algebraMap_apply k K _ c).symm) hO y
  rw [t2]
  simp only [map_div₀, map_mul]
  exact (key O' (t1.1 v)).2 le (IsScalarTower.toAlgHom _ K _) ((map_ne_zero O'.valuation).2 (nz hPhiNe7))

end UniformPoints2.ValuationHeights
