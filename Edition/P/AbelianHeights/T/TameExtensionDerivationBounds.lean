/- Reading edition
Develops logarithmic derivative identities and norm criteria for integrality in extensions
over Henselian discrete valuation rings, then combines them to bound derivations of units
when the degree is prime to l.
-/

module
public import P.AbelianHeights.D.DerivationDenominatorReductionChain

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

variable {L' K : Type} [Field L'] [Field K] [Algebra L' K]

private theorem logDeriv_mul7 (D : Derivation L' K K) {x z : K} (hx : x ≠ 0)
    (hz : z ≠ 0) : (x * z)⁻¹ * D (x * z) = x⁻¹ * D x + z⁻¹ * D z := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_inv]
  field_simp
  ring

private theorem logDeriv_pow (D : Derivation L' K K) {x : K} (hx : x ≠ 0) (n : ℕ) :
    (x ^ n)⁻¹ * D (x ^ n) = n * (x⁻¹ * D x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, logDeriv_mul7 D (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

private theorem valuation_lt_one_of_inv_not_mem2 (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h : x⁻¹ ∉ O) : O.valuation x < 1 := by
  rw [← O.valuation_le_one_iff, map_inv₀, not_le] at h
  have hpos : 0 < O.valuation x := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hx
  exact (one_lt_inv₀ hpos).1 h

private theorem natCast_inv_mem_of_not_dvd (O : ValuationSubring K) {l k : ℕ} (hl : l.Prime)
    (hValuationCondition : (l : K)⁻¹ ∉ O) (hk : ¬ l ∣ k) : (k : K)⁻¹ ∈ O := by
  have hLCastNeZero : (l : K) ≠ 0 := by
    rintro h
    rw [h, inv_zero] at hValuationCondition
    exact hValuationCondition O.zero_mem
  by_contra hConstantsIntegral
  have hKCastNeZero : (k : K) ≠ 0 := by
    rintro h
    rw [h, inv_zero] at hConstantsIntegral
    exact hConstantsIntegral O.zero_mem
  have hFirstValuationLtOne := valuation_lt_one_of_inv_not_mem2 O hLCastNeZero hValuationCondition
  have hSecondValuationLtOne := valuation_lt_one_of_inv_not_mem2 O hKCastNeZero hConstantsIntegral
  have hcop : IsCoprime (k : ℤ) (l : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hl).2 hk)
  obtain ⟨a, b, hab⟩ := hcop
  have hK : (a : K) * k + (b : K) * l = 1 := by exact_mod_cast congrArg (fun z : ℤ => (z : K)) hab
  have hva : O.valuation (a : K) ≤ 1 := (O.valuation_le_one_iff _).2 (intCast_mem O a)
  have hvb : O.valuation (b : K) ≤ 1 := (O.valuation_le_one_iff _).2 (intCast_mem O b)
  have h1 : O.valuation ((a : K) * k) < 1 := by
    rw [map_mul]
    calc O.valuation (a : K) * O.valuation (k : K) ≤ 1 * O.valuation (k : K) :=
          mul_le_mul' hva le_rfl
      _ < 1 := by rwa [one_mul]
  have h2 : O.valuation ((b : K) * l) < 1 := by
    rw [map_mul]
    calc O.valuation (b : K) * O.valuation (l : K) ≤ 1 * O.valuation (l : K) :=
          mul_le_mul' hvb le_rfl
      _ < 1 := by rwa [one_mul]
  have h3 := Valuation.map_add_lt O.valuation h1 h2
  rw [hK, map_one] at h3
  exact lt_irrefl _ h3


def normIntegralityCriterion : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] (F M : IntermediateField L' K)
    (O : ValuationSubring K) (hLe24 : F ≤ M), IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) →
    FiniteDimensional F (IntermediateField.extendScalars hLe24) →
    ∀ z : IntermediateField.extendScalars hLe24, (z : K) ∈ O ↔ ((Algebra.norm F z : F) : K) ∈ O

def tameDerivationUnitBound : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l c : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → ¬ l ∣ IntermediateField.relfinrank F M →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∀ D : Derivation L' K K, (∀ y ∈ F, D y ∈ F) → (∀ y ∈ M, D y ∈ M) →
    HasScaledLogDerivBound O D F ((l : K) ^ c) →
    ∀ u ∈ M, u ∈ O → u⁻¹ ∈ O → (l : K) ^ c * D u ∈ O

def uniformizerImpliesNormCriterion : Prop := HenselianValuationUnique → normIntegralityCriterion

def normCriterionImpliesDerivationBound : Prop :=
  normIntegralityCriterion → tameDerivationUnitBound → TameStepPreservesBound


private theorem exists_base_approx_of_pow_relfinrank (hN : normIntegralityCriterion) (F M : IntermediateField L' K)
    (O : ValuationSubring K) (hLe24 : F ≤ M) (hDVR : IsDiscreteValuationRing (O.comap (algebraMap F K)))
    (hValuationAux : HenselianLocalRing (O.comap (algebraMap F K)))
    (hfin : IntermediateField.relfinrank F M ≠ 0) {y : K} (hy : y ∈ M) (hy0 : y ≠ 0) :
    ∃ a ∈ F, a ≠ 0 ∧ y ^ IntermediateField.relfinrank F M * a⁻¹ ∈ O ∧
      a * (y ^ IntermediateField.relfinrank F M)⁻¹ ∈ O := by
  rw [IntermediateField.relfinrank_eq_finrank_of_le hLe24] at hfin ⊢
  have hfd : FiniteDimensional F (IntermediateField.extendScalars hLe24) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hfin)
  set y' : IntermediateField.extendScalars hLe24 := ⟨y, (IntermediateField.mem_extendScalars hLe24).2 hy⟩
  have hYNeZero : y' ≠ 0 := fun h => hy0 (congrArg Subtype.val h)
  have : Module.Free F (IntermediateField.extendScalars hLe24) := Module.Free.of_divisionRing _ _
  have hNormYNeZero : Algebra.norm F y' ≠ 0 := (Algebra.norm_ne_zero_iff).2 hYNeZero
  set n := Module.finrank F (IntermediateField.extendScalars hLe24)
  set u' : IntermediateField.extendScalars hLe24 := y' ^ n * algebraMap F _ (Algebra.norm F y')⁻¹
  have hNormUOne : Algebra.norm F u' = 1 := by
    rw [map_mul, map_pow, Algebra.norm_algebraMap, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hNormYNeZero)]
  have hu : (u' : K) = y ^ n * ((Algebra.norm F y' : F) : K)⁻¹ := rfl
  refine ⟨(Algebra.norm F y' : F), (Algebra.norm F y').2, ?_, ?_, ?_⟩
  · exact fun h => hNormYNeZero (Subtype.val_injective h)
  · rw [← hu, hN L' K F M O hLe24 hDVR hValuationAux hfd, hNormUOne]
    exact O.one_mem
  · have hinv : ((u'⁻¹ : IntermediateField.extendScalars hLe24) : K) =
        ((Algebra.norm F y' : F) : K) * (y ^ n)⁻¹ := by
      rw [IntermediateField.coe_inv, hu, mul_inv, inv_inv, mul_comm]
    have hUNeZero : u' ≠ 0 := mul_ne_zero (pow_ne_zero _ hYNeZero) ((map_ne_zero _).2 (inv_ne_zero hNormYNeZero))
    have hNormInvUOne : Algebra.norm F u'⁻¹ = 1 := by
      calc Algebra.norm F u'⁻¹ = Algebra.norm F u'⁻¹ * Algebra.norm F u' := by rw [hNormUOne, mul_one]
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hUNeZero, map_one]
    rw [← hinv, hN L' K F M O hLe24 hDVR hValuationAux hfd, hNormInvUOne]
    exact O.one_mem


theorem tame_derivation_bound : normCriterionImpliesDerivationBound := by
  intro hN hU L' K _ _ _ _ l c hl F M O hLe24 hDVR hValuationAux hFieldCondition hValuationData hValuationCondition D hDF hDerivationCondition hF y hy hy0
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L' K).injective
  have hfin : IntermediateField.relfinrank F M ≠ 0 := fun h => hFieldCondition (h ▸ dvd_zero l)
  obtain ⟨a, haF, ha0, hu1, hu2⟩ :=
    exists_base_approx_of_pow_relfinrank hN F M O hLe24 hDVR hValuationAux hfin hy hy0
  set n := IntermediateField.relfinrank F M with hn
  set u := y ^ n * a⁻¹ with hu
  have hu0 : u ≠ 0 := mul_ne_zero (pow_ne_zero n hy0) (inv_ne_zero ha0)
  have huMemM : u ∈ M := M.mul_mem (pow_mem hy n) (M.inv_mem (hLe24 haF))
  have hInvUMemO : u⁻¹ ∈ O := by rwa [hu, mul_inv, inv_inv, mul_comm]
  have hYPowEqMul : y ^ n = a * u := by rw [hu]; field_simp
  have hsum : (n : K) * (y⁻¹ * D y) = a⁻¹ * D a + u⁻¹ * D u := by
    rw [← logDeriv_pow D hy0, hYPowEqMul, logDeriv_mul7 D ha0 hu0]
  have hInvNatMem : (n : K)⁻¹ ∈ O := natCast_inv_mem_of_not_dvd O hl hValuationCondition hFieldCondition
  have hNCastNeZero : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hfin
  have key : (l : K) ^ c * (y⁻¹ * D y) =
      (n : K)⁻¹ * ((l : K) ^ c * (a⁻¹ * D a) + u⁻¹ * ((l : K) ^ c * D u)) := by
    rw [mul_left_comm u⁻¹, ← mul_add, ← hsum]
    field_simp
  rw [key]
  exact O.mul_mem _ _ hInvNatMem (O.add_mem _ _ (hF a haF ha0) (O.mul_mem _ _ hInvUMemO
    (hU L' K l c hl F M O hLe24 hDVR hValuationAux hFieldCondition hValuationData hValuationCondition D hDF hDerivationCondition hF u huMemM hu1 hInvUMemO)))


end ArithmeticCore.AbelianHeights2
