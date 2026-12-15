/- Reading edition
Relates valuations of chart elements to membership in primes contained in a centre prime,
including polynomial expressions in transcendental coordinates, to prove a finite
specialization bound.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.P.PluriformProofDependencyGraph

noncomputable section

namespace ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2

namespace model_divisor_of_residue_independence

open MvPolynomial

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem valuation_eq_one_of_mem_and_inv_mem4 {O : ValuationSubring K} {x : K} (hx : x ≠ 0) (h1 : x ∈ O)
    (h2 : x⁻¹ ∈ O) : O.valuation x = 1 := by
  have a1 := (O.valuation_le_one_iff x).2 h1
  have a2 := (O.valuation_le_one_iff _).2 h2
  have hm : O.valuation x * O.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  refine le_antisymm a1 ?_
  calc (1 : O.ValueGroup) = O.valuation x * O.valuation x⁻¹ := hm.symm
    _ ≤ O.valuation x := mul_le_of_le_one_right' a2

theorem valuation_eq_one_of_not_mem2 {Y : ImportedModel L K} {b : Fin (Y.M + 1)} {valRing7 : ValuationSubring K}
    {c1 : PrimeSpectrum (Y.chart2 b)} (hValRingEq : (valRing7 : Set K) = Y.localRing2 b c1)
    {α : Y.chart2 b} (hα : α ∉ c1.asIdeal) : valRing7.valuation (α : K) = 1 := by
  refine valuation_eq_one_of_mem_and_inv_mem4 (ne_zero_of_notMem hα) ?_ ?_
  · rw [← SetLike.mem_coe, hValRingEq]; exact mem_local_ring_of_mem_chart c1 α.2
  · rw [← SetLike.mem_coe, hValRingEq]; exact inv_mem_local_ring_of_not_mem_prime hα

theorem mem_prime_of_valuation_lt_one {Y : ImportedModel L K} {b : Fin (Y.M + 1)} {valRing7 : ValuationSubring K}
    {c1 : PrimeSpectrum (Y.chart2 b)} (hValRingEq : (valRing7 : Set K) = Y.localRing2 b c1)
    {α : Y.chart2 b} (hlt : valRing7.valuation (α : K) < 1) : α ∈ c1.asIdeal := by
  by_contra hn
  rw [valuation_eq_one_of_not_mem2 hValRingEq hn] at hlt
  exact lt_irrefl _ hlt

theorem valuation_lt_one_of_specialization {Y : ImportedModel L K} {b : Fin (Y.M + 1)} {O valRing7 : ValuationSubring K}
    (h : ∀ a ∈ Y.chart2 b, a ∈ O) {c1 : PrimeSpectrum (Y.chart2 b)}
    (hc1 : c1.asIdeal ≤ (centerPrime O h).asIdeal) (hValRingEq : (valRing7 : Set K) = Y.localRing2 b c1)
    {x : K} (hx : x ∈ Y.localRing2 b (centerPrime O h)) (hlt : valRing7.valuation x < 1) :
    O.valuation x < 1 := by
  obtain ⟨s, hs, hsx⟩ := hx
  have hs1 : valRing7.valuation (s : K) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff, ← SetLike.mem_coe, hValRingEq]
    exact mem_local_ring_of_mem_chart c1 s.2
  have h1 : valRing7.valuation (((⟨_, hsx⟩ : Y.chart2 b)) : K) < 1 := by
    show valRing7.valuation ((s : K) * x) < 1
    rw [map_mul]; exact (mul_le_of_le_one_left' hs1).trans_lt hlt
  have h2 : O.valuation ((s : K) * x) < 1 := hc1 (mem_prime_of_valuation_lt_one hValRingEq h1)
  have hs' : ¬ O.valuation (s : K) < 1 := hs
  have hValOne : O.valuation (s : K) = 1 :=
    le_antisymm ((O.valuation_le_one_iff _).2 (h _ s.2)) (not_lt.1 hs')
  rwa [map_mul, hValOne, one_mul] at h2

theorem aeval_cons_eq_eval2_2 {n : ℕ} (z : Fin n → K) (a : K) (P : MvPolynomial (Fin (n + 1)) L) :
    aeval (Fin.cons a z : Fin (n + 1) → K) P =
      Polynomial.eval₂ (aeval z).toRingHom a (MvPolynomial.finSuccEquiv L n P) := by
  refine MvPolynomial.induction_on (motive := fun P => aeval (Fin.cons a z : Fin (n + 1) → K) P =
      Polynomial.eval₂ (aeval z).toRingHom a (MvPolynomial.finSuccEquiv L n P)) P ?_ ?_ ?_
  · intro r
    simp [MvPolynomial.finSuccEquiv_apply]
  · intro p q hp hq
    rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  · intro p i hp
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    congr 1
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [MvPolynomial.finSuccEquiv_X_zero]
    · simp [MvPolynomial.finSuccEquiv_X_succ]

theorem eval₂_mem (S : Subalgebra L K) {n : ℕ} (z : Fin n → K) (hz : ∀ i, z i ∈ S) {a : K}
    (ha : a ∈ S) (F : Polynomial (MvPolynomial (Fin n) L)) :
    Polynomial.eval₂ (aeval z).toRingHom a F ∈ S := by
  have hG : ∀ G : MvPolynomial (Fin n) L, aeval z G ∈ S := fun G => by
    refine MvPolynomial.induction_on (motive := fun G => aeval z G ∈ S) G ?_ ?_ ?_
    · intro r; rw [aeval_C]; exact S.algebraMap_mem r
    · intro p q hp hq; rw [map_add]; exact S.add_mem hp hq
    · intro p i hp; rw [map_mul, aeval_X]; exact S.mul_mem hp (hz i)
  have e : ∀ G : MvPolynomial (Fin n) L, (aeval z).toRingHom G = aeval z G := fun _ => rfl
  rw [Polynomial.eval₂_eq_sum_range]
  refine S.sum_mem fun i _ => ?_
  rw [e]
  exact S.mul_mem (hG _) (S.pow_mem ha _)

theorem mem_prime_of_poly_valuation_lt_one {n : ℕ} {Y : ImportedModel L K} {b : Fin (Y.M + 1)} {O valRing7 : ValuationSubring K}
    (h : ∀ a ∈ Y.chart2 b, a ∈ O) {c1 : PrimeSpectrum (Y.chart2 b)}
    (hc1 : c1.asIdeal ≤ (centerPrime O h).asIdeal) (hValRingEq : (valRing7 : Set K) = Y.localRing2 b c1)
    (z : Fin n → K) (hIndependent13 : HasIndependentResidues L O z) (hz : ∀ i, z i ∈ Y.localRing2 b (centerPrime O h))
    (P : MvPolynomial (Fin (n + 1)) L) (hP : P ≠ 0) (a : Y.chart2 b)
    (ha : a ∈ (centerPrime O h).asIdeal)
    (hlt : valRing7.valuation (aeval (Fin.cons (a : K) z : Fin (n + 1) → K) P) < 1) :
    a ∈ c1.asIdeal := by
  by_contra hac
  have hva : valRing7.valuation (a : K) = 1 := valuation_eq_one_of_not_mem2 hValRingEq hac
  set Q := MvPolynomial.finSuccEquiv L n P with hQDef
  have hQNe : Q ≠ 0 := by
    rw [hQDef]; exact (MvPolynomial.finSuccEquiv L n).injective.ne_iff' (map_zero _) |>.2 hP
  obtain ⟨Q', hQ'⟩ : Polynomial.X ^ Q.natTrailingDegree ∣ Q :=
    Polynomial.X_pow_dvd_iff.2 fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have hc0 : Q'.coeff 0 ≠ 0 := by
    have e := Polynomial.coeff_X_pow_mul Q' Q.natTrailingDegree 0
    rw [zero_add, ← hQ'] at e
    rw [← e]
    exact mt Polynomial.trailingCoeff_eq_zero.1 hQNe
  set ψ := (aeval z : MvPolynomial (Fin n) L →ₐ[L] K).toRingHom
  have hloc : ∀ F, Polynomial.eval₂ ψ (a : K) F ∈ compare_of_coordinate_dependence (centerPrime O h) :=
    eval₂_mem _ z hz (mem_local_ring_of_mem_chart _ a.2)
  have hR1 : valRing7.valuation (Polynomial.eval₂ ψ (a : K) Q') < 1 := by
    rw [aeval_cons_eq_eval2_2, ← hQDef, hQ', Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, map_mul,
      map_pow, hva, one_pow, one_mul] at hlt
    exact hlt
  have hSplitAux := valuation_lt_one_of_specialization h hc1 hValRingEq (hloc Q') hR1
  have hsplit := Polynomial.divX_mul_X_add Q'
  rw [← hsplit, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at hSplitAux
  have hCoeffVal : O.valuation (ψ (Q'.coeff 0)) = 1 := hIndependent13 _ hc0
  have hValLt : O.valuation (Polynomial.eval₂ ψ (a : K) Q'.divX * (a : K)) <
      O.valuation (ψ (Q'.coeff 0)) := by
    rw [hCoeffVal, map_mul]
    have hd : O.valuation (Polynomial.eval₂ ψ (a : K) Q'.divX) ≤ 1 :=
      (O.valuation_le_one_iff _).2 (localRing_center_subset O h (hloc _))
    exact (mul_le_of_le_one_left' hd).trans_lt ha
  rw [Valuation.map_add_eq_of_lt_right _ hValLt, hCoeffVal] at hSplitAux
  exact lt_irrefl _ hSplitAux

end model_divisor_of_residue_independence

theorem model_divisor_of_residue_independence : ModelDivisorOfResidueIndependence := by
  intro hSC hModular hValRel L K _ _ _ _ Y p b O z hT hM hO h hIndependent13 hz
  classical
  have hL : ∀ a : L, algebraMap L K a ∈ O := fun a => h _ ((Y.chart2 b).algebraMap_mem a)
  obtain _ | n := p
  · obtain ⟨P, i, -⟩ := hValRel L K 0 O Fin.elim0 hT hO hL (fun i => i.elim0)
    exact i.elim0
  have hFinType := hSC L K Y (n + 1) hT hM b
  have : Algebra.FiniteType L (Y.chart2 b) := (Subalgebra.fg_iff_finiteType _).1 hFinType.1
  have : IsNoetherianRing (Y.chart2 b) := Algebra.FiniteType.isNoetherianRing L _
  set c := centerPrime O h with hcEq
  obtain ⟨a0, haZeroMem2, ha0⟩ : ∃ a0 ∈ c.asIdeal, a0 ≠ 0 := by
    by_contra! imported_bound_spec
    refine hO (eq_top_iff.2 fun y _ => ?_)
    obtain ⟨α, s, hα, hs, hs0, rfl⟩ := exists_eq_div_of_mem_chart Y b y
    refine localRing_center_subset O h ⟨⟨s, hs⟩, fun hm => hs0 ?_, ?_⟩
    · exact congrArg Subtype.val (imported_bound_spec _ hm)
    · show s * (α / s) ∈ Y.chart2 b
      rwa [mul_div_cancel₀ _ hs0]
  have : Submodule.IsPrincipal (Ideal.span {a0}) := ⟨⟨a0, rfl⟩⟩
  obtain ⟨minPrime, hMinPrime, hle⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem _).2 haZeroMem2)
  have hpr : minPrime.IsPrime := hMinPrime.1.1
  have hHeightOne : minPrime.height = 1 := by
    refine le_antisymm (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hMinPrime)
      (Order.one_le_iff_ne_zero.2 fun h0 => ha0 ?_)
    have hb := Ideal.height_eq_zero_iff_eq_bot.1 h0
    have : a0 ∈ minPrime := hMinPrime.1.2 (Ideal.subset_span rfl)
    rw [hb] at this
    exact (Submodule.mem_bot _).1 this
  set c1 : PrimeSpectrum (Y.chart2 b) := ⟨minPrime, hpr⟩
  obtain ⟨valRing7, hRingSpec, hValRingEq⟩ := hModular L K (n + 1) (Y.chart2 b) hFinType hT c1 hHeightOne
  have hValSet : (valRing7 : Set K) = Y.localRing2 b c1 := hValRingEq
  have hPrimeLe : ∀ q : PrimeSpectrum (Y.chart2 b), q.asIdeal ≤ c.asIdeal → ∀ i,
      z i ∈ Y.localRing2 b q := by
    intro q hq i
    obtain ⟨g, hg, k, hk, hkv, hzi⟩ := hz i
    have hZero47 : k ≠ 0 := by
      intro hZero47; rw [hZero47, map_zero] at hkv; exact zero_ne_one hkv
    refine ⟨⟨k, hk⟩, fun hm => ?_, ?_⟩
    · have : O.valuation k < 1 := hq hm
      rw [hkv] at this; exact lt_irrefl _ this
    · show k * z i ∈ Y.chart2 b
      rwa [hzi, mul_div_cancel₀ _ hZero47]
  have hcLe : c.asIdeal ≤ minPrime := by
    intro a ha
    by_cases hZero46 : a = 0
    · rw [hZero46]; exact zero_mem _
    have hy : ∀ i, (Fin.cons (a : K) z : Fin (n + 1) → K) i ∈ valRing7 := by
      refine Fin.cases ?_ (fun j => ?_)
      · rw [Fin.cons_zero, ← SetLike.mem_coe, hValSet]; exact mem_local_ring_of_mem_chart c1 a.2
      · rw [Fin.cons_succ, ← SetLike.mem_coe, hValSet]; exact hPrimeLe c1 hle j
    obtain ⟨P, i, hlt, hValSpec⟩ := hValRel L K (n + 1) valRing7 _ hT hRingSpec.2.1 hRingSpec.1 hy
    have hP : P ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero, map_zero] at hValSpec
      exact zero_ne_one hValSpec
    exact model_divisor_of_residue_independence.mem_prime_of_poly_valuation_lt_one h (c1 := c1) hle hValSet z hIndependent13 (hPrimeLe c le_rfl) P hP a ha hlt
  have hcEq2 : c1 = c := PrimeSpectrum.ext (le_antisymm hle hcLe)
  rw [hcEq2] at hValSet
  refine ⟨hO, b, c, Set.ext fun x =>
    ⟨fun hx => ?_, fun hx => localRing_center_subset O h hx⟩⟩
  rw [← hValSet]
  by_contra hx1
  have hx0 : x ≠ 0 := by rintro rfl; exact hx1 (zero_mem valRing7)
  have hinv : x⁻¹ ∈ valRing7 := (valRing7.mem_or_inv_mem x).resolve_left hx1
  have hInvLt : valRing7.valuation x⁻¹ < 1 := by
    refine lt_of_le_of_ne ((valRing7.valuation_le_one_iff _).2 hinv) fun he => hx1 ?_
    rw [map_inv₀, inv_eq_one] at he
    exact (valRing7.valuation_le_one_iff _).1 he.le
  have hxl : x⁻¹ ∈ Y.localRing2 b c := by rw [← hValSet]; exact hinv
  have hlt := model_divisor_of_residue_independence.valuation_lt_one_of_specialization h le_rfl hValSet hxl hInvLt
  have hxVal : O.valuation x ≤ 1 := (O.valuation_le_one_iff _).2 hx
  have hm : O.valuation x * O.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
  have := (mul_le_of_le_one_left' hxVal).trans_lt hlt
  rw [hm] at this
  exact lt_irrefl _ this

end ArithmeticCore.PluriformRegularity
