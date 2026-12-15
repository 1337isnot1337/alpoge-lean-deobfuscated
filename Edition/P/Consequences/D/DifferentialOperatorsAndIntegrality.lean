/- Reading edition
Uses valuation subrings and a local derivation hypothesis to show that iterated
differential operators preserve integrality and the integrality criterion after division
by the discriminant.
-/

module
public import P.Consequences.E.EffectiveIntegralBasisReductions
import P.Vojta.N.NormalizationPreservingNonintegrality

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2.DifferentialOperatorIntegrality
open Polynomial

variable {F K : Type} [Field F] [Field K] [Algebra F K]

private theorem aeval_mem_valuation_subring8 {t : K} {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) (p : F[X]) : aeval t p ∈ O := by
  induction p using Polynomial.induction_on with
  | C a => simpa using hc a
  | add p q hp hq => simpa using add_mem hp hq
  | monomial n a _ =>
    simp only [map_mul, map_pow, aeval_X, aeval_C]
    exact mul_mem (hc a) (pow_mem ht _)

private theorem isIntegral_iff_mem_valuation_subrings {t x : K} :
    IsIntegral (Algebra.adjoin F {t}) x ↔ ∀ O : ValuationSubring K,
      (∀ c : F, algebraMap F K c ∈ O) → t ∈ O → x ∈ O := by
  constructor
  · intro hx O hc ht
    refine ArithmeticCore.V.LogJacobianBounds.IntegralNormalization2.mem_valuation_subring_of_is_integral4
      (P := (Algebra.adjoin F {t}).toSubring) ?_ hx
    intro z hz
    have hz' : z ∈ Algebra.adjoin F {t} := hz
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hz'
    obtain ⟨p, rfl⟩ := hz'
    exact aeval_mem_valuation_subring8 hc ht p
  · intro h
    by_contra hx
    obtain ⟨O, hProdMem2, hXIntegral⟩ := ArithmeticCore.V.LogJacobianBounds.IntegralNormalization2.exists_valuationSubring_excluding
      (P := (Algebra.adjoin F {t}).toSubring) (x := x) (fun h' => hx h')
    exact hXIntegral (h O (fun c => hProdMem2 (Subalgebra.algebraMap_mem _ c))
      (hProdMem2 (Algebra.subset_adjoin rfl)))

private theorem valuation_eq_one_of_mem_inv_mem {O : ValuationSubring K} {x : K} (hx : x ∈ O)
    (hx' : x⁻¹ ∈ O) (h0 : x ≠ 0) : O.valuation x = 1 := by
  apply le_antisymm ((O.valuation_le_one_iff x).2 hx)
  have h1 : O.valuation x * O.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  calc (1 : O.ValueGroup) = O.valuation x * O.valuation x⁻¹ := h1.symm
    _ ≤ O.valuation x * 1 := mul_le_mul_right ((O.valuation_le_one_iff _).2 hx') _
    _ = O.valuation x := mul_one _

private theorem valuation_algebra_map_eq_one6 {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) {c : F} (h : c ≠ 0) :
    O.valuation (algebraMap F K c) = 1 :=
  valuation_eq_one_of_mem_inv_mem (hc c) (by rw [← map_inv₀]; exact hc _) ((_root_.map_ne_zero _).2 h)

private theorem valuation_mul_lt_one_of_mem {O : ValuationSubring K} {a b : K} (ha : a ∈ O)
    (hb : O.valuation b < 1) : O.valuation (a * b) < 1 := by
  rw [map_mul]
  calc O.valuation a * O.valuation b ≤ 1 * O.valuation b :=
        mul_le_mul_left ((O.valuation_le_one_iff _).2 ha) _
    _ = O.valuation b := one_mul _
    _ < 1 := hb

private theorem valuation_derivative_eq_one_of_squarefree [CharZero F] {t : K} {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) {r : F[X]} (hr : Squarefree r)
    (hlt : O.valuation (aeval t r) < 1) : O.valuation (aeval t (derivative r)) = 1 := by
  obtain ⟨a, b, hab⟩ : IsCoprime r (derivative r) := PerfectField.separable_iff_squarefree.2 hr
  have h1 := congrArg (aeval t) hab
  simp only [map_add, map_mul, map_one] at h1
  apply le_antisymm ((O.valuation_le_one_iff _).2 (aeval_mem_valuation_subring8 hc ht _))
  refine not_lt.1 fun hlt' => ?_
  have : O.valuation (aeval t a * aeval t r + aeval t b * aeval t (derivative r)) < 1 :=
    Valuation.map_add_lt _ (valuation_mul_lt_one_of_mem (aeval_mem_valuation_subring8 hc ht a) hlt)
      (valuation_mul_lt_one_of_mem (aeval_mem_valuation_subring8 hc ht b) hlt')
  rw [h1, map_one] at this
  exact lt_irrefl _ this

private theorem valuation_aeval_eq_one_of_dvd_pow {t : K} {O : ValuationSubring K}
    (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) {r Δ : F[X]} {k : ℕ} (hk : Δ ∣ r ^ k)
    (h1 : O.valuation (aeval t r) = 1) : O.valuation (aeval t Δ) = 1 := by
  obtain ⟨s, hs⟩ := hk
  have h2 := congrArg (fun p => O.valuation (aeval t p)) hs
  simp only [map_pow, map_mul, h1, one_pow] at h2
  apply le_antisymm ((O.valuation_le_one_iff _).2 (aeval_mem_valuation_subring8 hc ht _))
  calc (1 : O.ValueGroup) = O.valuation (aeval t Δ) * O.valuation (aeval t s) := h2
    _ ≤ O.valuation (aeval t Δ) * 1 :=
        mul_le_mul_right ((O.valuation_le_one_iff _).2 (aeval_mem_valuation_subring8 hc ht _)) _
    _ = O.valuation (aeval t Δ) := mul_one _

private theorem differential_step_mem {D : Derivation F K K} {t : K} {r : F[X]}
    {O : ValuationSubring K} (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O)
    (hD : ∀ f ∈ O, D f ∈ O) (e i : ℕ) {f : K} (hf : f ∈ O) : weightedDerivative D t r e i f ∈ O :=
  add_mem (mul_mem (natCast_mem _ _) (mul_mem (aeval_mem_valuation_subring8 hc ht r) (hD f hf)))
    (mul_mem (natCast_mem _ _) (mul_mem (aeval_mem_valuation_subring8 hc ht _) hf))

private theorem pole_clearing_operator_mem {D : Derivation F K K} {t : K} {r : F[X]}
    {O : ValuationSubring K} (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O)
    (hD : ∀ f ∈ O, D f ∈ O) (n M : ℕ) {f : K} (hf : f ∈ O) : poleClearingOperator D t r n M f ∈ O := by
  have hClosed2 : ∀ i m, ∀ g ∈ O, iteratedWeightedDerivative2 D t r i m g ∈ O := by
    intro i m
    induction m with
    | zero => intro g hg; exact hg
    | succ m ih =>
      intro g hg
      exact differential_step_mem hc ht hD _ _ (ih g hg)
  induction M generalizing f with
  | zero => exact hf
  | succ M ih => exact ih (hClosed2 _ _ _ hf)

private theorem valuation_differential_step [CharZero F] {D : Derivation F K K} {t : K} {r : F[X]}
    {O : ValuationSubring K} (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O)
    (hr : Squarefree r) (hlt : O.valuation (aeval t r) < 1) {e₀ : ℕ} {π : K} (he₀ : 0 < e₀)
    (hPiNeZero : π ≠ 0) (hπ : O.valuation π < 1)
    (hValEq : ∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m)
    (hDominates3 : ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
      O.valuation (aeval t r * D f - (m : K) / e₀ * (aeval t (derivative r) * f)) <
        O.valuation f)
    {e i : ℕ} (hi : 0 < i) {f : K} (hf : f ∈ O) :
    O.valuation (weightedDerivative D t r e i f) = O.valuation f := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  rcases eq_or_ne f 0 with rfl | h0
  · simp [weightedDerivative]
  obtain ⟨m, hm⟩ := hValEq f h0
  have hm0 : 0 ≤ m := by
    have h1 : O.valuation π ^ m ≤ 1 := hm ▸ (O.valuation_le_one_iff f).2 hf
    have hPiPos2 : 0 < O.valuation π := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hPiNeZero)
    exact (zpow_le_one_iff_right_of_lt_one₀ hPiPos2 hπ).1 h1
  have hu := hDominates3 f m h0 hm
  obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le hm0
  have hc0 : ((e : F) * m' / e₀ + i) ≠ 0 := by
    have he0 : (e₀ : F) ≠ 0 := by exact_mod_cast he₀.ne'
    have : ((e : F) * m' / e₀ + i) = ((e * m' + i * e₀ : ℕ) : F) / e₀ := by
      field_simp
      push_cast
      ring
    rw [this]
    refine div_ne_zero ?_ he0
    have : 0 < e * m' + i * e₀ := by positivity
    exact_mod_cast this.ne'
  have hAux : weightedDerivative D t r e i f = (e : K) * (aeval t r * D f -
      ((m' : ℤ) : K) / e₀ * (aeval t (derivative r) * f)) +
      algebraMap F K ((e : F) * m' / e₀ + i) * (aeval t (derivative r) * f) := by
    simp only [weightedDerivative, map_add, map_div₀, map_mul, map_natCast]
    push_cast
    ring
  have hWitness : O.valuation (algebraMap F K ((e : F) * m' / e₀ + i) *
      (aeval t (derivative r) * f)) = O.valuation f := by
    rw [map_mul, map_mul, valuation_algebra_map_eq_one6 hc hc0, valuation_derivative_eq_one_of_squarefree hc ht hr hlt,
      one_mul, one_mul]
  rw [hAux, Valuation.map_add_eq_of_lt_right, hWitness]
  rw [hWitness, map_mul]
  calc O.valuation (e : K) * O.valuation (aeval t r * D f -
        ((m' : ℤ) : K) / e₀ * (aeval t (derivative r) * f))
      ≤ 1 * O.valuation (aeval t r * D f -
        ((m' : ℤ) : K) / e₀ * (aeval t (derivative r) * f)) :=
        mul_le_mul_left ((O.valuation_le_one_iff _).2 (natCast_mem _ _)) _
    _ < O.valuation f := by rw [one_mul]; exact hu

private theorem valuation_iterated_operator [CharZero F] {D : Derivation F K K} {t : K} {r : F[X]}
    {O : ValuationSubring K} (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O)
    (hr : Squarefree r) (hlt : O.valuation (aeval t r) < 1) {e₀ : ℕ} {π : K} (he₀ : 0 < e₀)
    (hPiNeZero : π ≠ 0) (hπ : O.valuation π < 1)
    (hValEq : ∀ f : K, f ≠ 0 → ∃ m : ℤ, O.valuation f = O.valuation π ^ m)
    (hDominates3 : ∀ (f : K) (m : ℤ), f ≠ 0 → O.valuation f = O.valuation π ^ m →
      O.valuation (aeval t r * D f - (m : K) / e₀ * (aeval t (derivative r) * f)) <
        O.valuation f)
    (n M : ℕ) {f : K} (hf : f ∈ O) :
    O.valuation (poleClearingOperator D t r n M f) = O.valuation f := by
  have hClosed2 : ∀ i, 0 < i → ∀ m, ∀ g ∈ O, O.valuation (iteratedWeightedDerivative2 D t r i m g) =
      O.valuation g := by
    intro i hi m
    induction m with
    | zero => intro g _; rfl
    | succ m ih =>
      intro g hg
      have h := ih g hg
      have hmem : iteratedWeightedDerivative2 D t r i m g ∈ O :=
        (O.valuation_le_one_iff _).1 (h ▸ (O.valuation_le_one_iff _).2 hg)
      simp only [iteratedWeightedDerivative2, Function.comp_apply]
      rw [valuation_differential_step hc ht hr hlt he₀ hPiNeZero hπ hValEq hDominates3 hi hmem, h]
  induction M generalizing f with
  | zero => rfl
  | succ M ih =>
    have h := hClosed2 (M + 1) (Nat.succ_pos M) n f hf
    have hmem : iteratedWeightedDerivative2 D t r (M + 1) n f ∈ O :=
      (O.valuation_le_one_iff _).1 (h ▸ (O.valuation_le_one_iff _).2 hf)
    simp only [poleClearingOperator, Function.comp_apply]
    rw [ih hmem, h]

private theorem operator_mem_and_discr_div_iff [CharZero F] (hL : LocalDerivativeValuationBounds) {P : F[X][X]}
    {t y : K} {r : F[X]} {D : Derivation F K K} {k : ℕ} (hC : IsCurveFunctionField F K) (hP : importedIsModel P t y)
    (hm : P.Monic) (hD : D t = 1) (hr : Squarefree r) (hk : P.discr ∣ r ^ k) (n M : ℕ)
    {O : ValuationSubring K} (hc : ∀ c : F, algebraMap F K c ∈ O) (ht : t ∈ O) {f : K}
    (hf : f ∈ O) : poleClearingOperator D t r n M f ∈ O ∧
      (poleClearingOperator D t r n M f / aeval t P.discr ∈ O ↔ f / aeval t P.discr ∈ O) := by
  obtain ⟨hGood, hBadCard⟩ := hL F K P t y r D k O hC hP hm hD hr hk hc ht
  rcases eq_or_lt_of_le ((O.valuation_le_one_iff _).2 (aeval_mem_valuation_subring8 hc ht r)) with h1 | hlt
  · have hAuxEstimate5 := pole_clearing_operator_mem (r := r) hc ht (hGood h1) n M hf
    have hΔ := valuation_aeval_eq_one_of_dvd_pow hc ht hk h1
    have hDivEq2 : ∀ g ∈ O, g / aeval t P.discr ∈ O := fun g hg => by
      rw [← O.valuation_le_one_iff, map_div₀, hΔ, div_one, O.valuation_le_one_iff]
      exact hg
    exact ⟨hAuxEstimate5, ⟨fun _ => hDivEq2 f hf, fun _ => hDivEq2 _ hAuxEstimate5⟩⟩
  · obtain ⟨e₀, π, he₀, -, hPiNeZero, hπ, hValEq, -, hDominates3⟩ := hBadCard hlt
    have hWitness := valuation_iterated_operator hc ht hr hlt he₀ hPiNeZero hπ hValEq hDominates3 n M hf
    refine ⟨(O.valuation_le_one_iff _).1 (hWitness ▸ (O.valuation_le_one_iff _).2 hf), ?_⟩
    rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_div₀, map_div₀, hWitness]

theorem operator_integral_and_discr_div_iff [CharZero F] (hL : LocalDerivativeValuationBounds) {P : F[X][X]}
    {t y : K} {r : F[X]} {D : Derivation F K K} {k : ℕ} (hC : IsCurveFunctionField F K) (hP : importedIsModel P t y)
    (hm : P.Monic) (hD : D t = 1) (hr : Squarefree r) (hk : P.discr ∣ r ^ k) (n M : ℕ) {f : K}
    (hf : IsIntegral (Algebra.adjoin F {t}) f) :
    IsIntegral (Algebra.adjoin F {t}) (poleClearingOperator D t r n M f) ∧
      (IsIntegral (Algebra.adjoin F {t}) (poleClearingOperator D t r n M f / aeval t P.discr) ↔
        IsIntegral (Algebra.adjoin F {t}) (f / aeval t P.discr)) := by
  have hf' := isIntegral_iff_mem_valuation_subrings.1 hf
  refine ⟨isIntegral_iff_mem_valuation_subrings.2 fun O hc ht =>
    (operator_mem_and_discr_div_iff hL hC hP hm hD hr hk n M hc ht (hf' O hc ht)).1, ?_⟩
  rw [isIntegral_iff_mem_valuation_subrings, isIntegral_iff_mem_valuation_subrings]
  exact forall_congr' fun O => imp_congr_right fun hc => imp_congr_right fun ht =>
    (operator_mem_and_discr_div_iff hL hC hP hm hD hr hk n M hc ht (hf' O hc ht)).2

end ArithmeticResults.Curves2.DifferentialOperatorIntegrality
