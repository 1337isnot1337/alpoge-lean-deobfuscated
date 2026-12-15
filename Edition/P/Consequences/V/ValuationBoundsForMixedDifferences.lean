/- Reading edition
Constructs a subring of quadruples with controlled first and mixed differences and proves
closure under suitable inversion and integral polynomial evaluation.
-/

module
public import P.Consequences.L.LogCotangentIntermediateStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.localGroupLawEstimate
open MvPolynomial

variable {E : Type} [Field E] (O : ValuationSubring E)

private lemma valuation_mul_sub_mul_le {γ : O.ValueGroup} {a b c d : E} (hac : O.valuation (a - c) ≤ γ)
    (hDiffLe5 : O.valuation (b - d) ≤ γ) (hb : O.valuation b ≤ 1) (hc : O.valuation c ≤ 1) :
    O.valuation (a * b - c * d) ≤ γ := by
  rw [show a * b - c * d = (a - c) * b + c * (b - d) by ring]
  refine O.valuation.map_add_le ?_ ?_ <;> rw [map_mul]
  · simpa using mul_le_mul' hac hb
  · simpa using mul_le_mul' hc hDiffLe5

private lemma mixed_difference_mul_eq (a₁₁ a₁₀ a01 a00 b₁₁ bOneZero bZeroOne bZeroZero : E) :
    a₁₁ * b₁₁ - a₁₀ * bOneZero - a01 * bZeroOne + a00 * bZeroZero = (a₁₁ - a₁₀ - a01 + a00) * b₁₁ +
      (a₁₀ - a00) * (b₁₁ - bOneZero) + (a01 - a00) * (b₁₁ - bZeroOne) + a00 * (b₁₁ - bOneZero - bZeroOne + bZeroZero) := by
  ring

private lemma valuation_three_products_le {γ γ' : O.ValueGroup} {m a b c d b₁₁ : E}
    (hm : O.valuation m ≤ γ * γ') (hbOneOneLe : O.valuation b₁₁ ≤ 1) (ha : O.valuation a ≤ γ) (hb : O.valuation b ≤ γ')
    (hc : O.valuation c ≤ γ') (hd : O.valuation d ≤ γ) :
    O.valuation (m * b₁₁ + a * b + c * d) ≤ γ * γ' := by
  refine O.valuation.map_add_le (O.valuation.map_add_le ?_ ?_) ?_ <;> rw [map_mul]
  · simpa using mul_le_mul' hm hbOneOneLe
  · exact mul_le_mul' ha hb
  · rw [mul_comm γ]; exact mul_le_mul' hc hd

def mixedDifferenceSubring (γ γ' : O.ValueGroup) : Subring (E × E × E × E) where
  carrier := {a | a.1 ∈ O ∧ a.2.1 ∈ O ∧ a.2.2.1 ∈ O ∧ a.2.2.2 ∈ O ∧
    O.valuation (a.1 - a.2.2.1) ≤ γ ∧ O.valuation (a.2.1 - a.2.2.2) ≤ γ ∧
    O.valuation (a.1 - a.2.1) ≤ γ' ∧ O.valuation (a.2.2.1 - a.2.2.2) ≤ γ' ∧
    O.valuation (a.1 - a.2.1 - a.2.2.1 + a.2.2.2) ≤ γ * γ'}
  mul_mem' := by
    rintro ⟨a₁₁, a₁₀, a01, a00⟩ ⟨b₁₁, bOneZero, bZeroOne, bZeroZero⟩ ⟨ha₁, ha₂, ha₃, hEntryNorm, hBoundTopLeft, hBoundTopRight, hBoundBottomLeft, hBoundBottomRight, hMatrixSpec5⟩
      ⟨hb₁, hb₂, hWeightEstimate, hB4, hColLe, hInvDiffLe, hRowLe, hInvDiffBound, hSecondSummand⟩
    dsimp only at *
    simp only [← O.valuation_le_one_iff] at ha₁ ha₂ ha₃ hEntryNorm hb₁ hb₂ hWeightEstimate hB4
    simp only [Prod.mk_mul_mk, Set.mem_setOf_eq, ← O.valuation_le_one_iff, map_mul]
    refine ⟨mul_le_one' ha₁ hb₁, mul_le_one' ha₂ hb₂, mul_le_one' ha₃ hWeightEstimate, mul_le_one' hEntryNorm hB4,
      valuation_mul_sub_mul_le O hBoundTopLeft hColLe hb₁ ha₃, valuation_mul_sub_mul_le O hBoundTopRight hInvDiffLe hb₂ hEntryNorm,
      valuation_mul_sub_mul_le O hBoundBottomLeft hRowLe hb₁ ha₂, valuation_mul_sub_mul_le O hBoundBottomRight hInvDiffBound hWeightEstimate hEntryNorm, ?_⟩
    rw [mixed_difference_mul_eq]
    refine O.valuation.map_add_le (valuation_three_products_le O hMatrixSpec5 hb₁ hBoundTopRight hRowLe hBoundBottomRight hColLe) ?_
    rw [map_mul]
    simpa using mul_le_mul' hEntryNorm hSecondSummand
  one_mem' := by simp
  add_mem' := by
    rintro ⟨a₁₁, a₁₀, a01, a00⟩ ⟨b₁₁, bOneZero, bZeroOne, bZeroZero⟩ ⟨ha₁, ha₂, ha₃, hEntryNorm, hBoundTopLeft, hBoundTopRight, hBoundBottomLeft, hBoundBottomRight, hMatrixSpec5⟩
      ⟨hb₁, hb₂, hWeightEstimate, hB4, hColLe, hInvDiffLe, hRowLe, hInvDiffBound, hSecondSummand⟩
    dsimp only at *
    simp only [Prod.mk_add_mk, Set.mem_setOf_eq]
    refine ⟨add_mem ha₁ hb₁, add_mem ha₂ hb₂, add_mem ha₃ hWeightEstimate, add_mem hEntryNorm hB4, ?_, ?_, ?_, ?_, ?_⟩
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le hBoundTopLeft hColLe
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le hBoundTopRight hInvDiffLe
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le hBoundBottomLeft hRowLe
    · rw [add_sub_add_comm]; exact O.valuation.map_add_le hBoundBottomRight hInvDiffBound
    · rw [show a₁₁ + b₁₁ - (a₁₀ + bOneZero) - (a01 + bZeroOne) + (a00 + bZeroZero) =
        (a₁₁ - a₁₀ - a01 + a00) + (b₁₁ - bOneZero - bZeroOne + bZeroZero) by ring]
      exact O.valuation.map_add_le hMatrixSpec5 hSecondSummand
  zero_mem' := by simp
  neg_mem' := by
    rintro ⟨a₁₁, a₁₀, a01, a00⟩ ⟨ha₁, ha₂, ha₃, hEntryNorm, hBoundTopLeft, hBoundTopRight, hBoundBottomLeft, hBoundBottomRight, hMatrixSpec5⟩
    dsimp only at *
    simp only [Prod.neg_mk, Set.mem_setOf_eq]
    refine ⟨neg_mem ha₁, neg_mem ha₂, neg_mem ha₃, neg_mem hEntryNorm, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [← neg_sub', Valuation.map_neg]
    · rwa [← neg_sub', Valuation.map_neg]
    · rwa [← neg_sub', Valuation.map_neg]
    · rwa [← neg_sub', Valuation.map_neg]
    · rw [show -a₁₁ - -a₁₀ - -a01 + -a00 = -(a₁₁ - a₁₀ - a01 + a00) by ring, Valuation.map_neg]
      exact hMatrixSpec5

private lemma mem_mixed_difference_subring_iff {γ γ' : O.ValueGroup} {a : E × E × E × E} :
    a ∈ mixedDifferenceSubring O γ γ' ↔ a.1 ∈ O ∧ a.2.1 ∈ O ∧ a.2.2.1 ∈ O ∧ a.2.2.2 ∈ O ∧
      O.valuation (a.1 - a.2.2.1) ≤ γ ∧ O.valuation (a.2.1 - a.2.2.2) ≤ γ ∧
      O.valuation (a.1 - a.2.1) ≤ γ' ∧ O.valuation (a.2.2.1 - a.2.2.2) ≤ γ' ∧
      O.valuation (a.1 - a.2.1 - a.2.2.1 + a.2.2.2) ≤ γ * γ' :=
  Iff.rfl

variable {O}

theorem valuations_eq_one_of_last_eq_one {γ γ' : O.ValueGroup} (hγ : γ < 1) (hγ' : γ' < 1) {a : E × E × E × E}
    (ha : a ∈ mixedDifferenceSubring O γ γ') (h : O.valuation a.2.2.2 = 1) :
    O.valuation a.1 = 1 ∧ O.valuation a.2.1 = 1 ∧ O.valuation a.2.2.1 = 1 := by
  obtain ⟨-, -, -, -, h₅, h₆, -, h₈, -⟩ := ha
  have h₃ : O.valuation a.2.2.1 = 1 :=
    h ▸ Valuation.map_eq_of_sub_lt _ (h ▸ h₈.trans_lt hγ')
  exact ⟨h₃ ▸ Valuation.map_eq_of_sub_lt _ (h₃ ▸ h₅.trans_lt hγ),
    h ▸ Valuation.map_eq_of_sub_lt _ (h ▸ h₆.trans_lt hγ), h₃⟩

private lemma valuation_inv_sub_inv_eq {p q : E} (hp : O.valuation p = 1) (hq : O.valuation q = 1) :
    O.valuation (p⁻¹ - q⁻¹) = O.valuation (p - q) := by
  have hp0 : p ≠ 0 := fun h0 => by simp [h0] at hp
  have hqNeZero : q ≠ 0 := fun h0 => by simp [h0] at hq
  rw [inv_sub_inv' hp0 hqNeZero, map_mul, map_mul, map_inv₀, map_inv₀, hp, hq, Valuation.map_sub_swap]
  simp

theorem inv_mem_mixed_difference_subring {γ γ' : O.ValueGroup} (hγ : γ < 1) (hγ' : γ' < 1) {a : E × E × E × E}
    (ha : a ∈ mixedDifferenceSubring O γ γ') (h : O.valuation a.2.2.2 = 1) :
    a⁻¹ ∈ mixedDifferenceSubring O γ γ' := by
  obtain ⟨h₁₁, h₁₀, h₀₁⟩ := valuations_eq_one_of_last_eq_one hγ hγ' ha h
  obtain ⟨a₁₁, a₁₀, a01, a00⟩ := a
  obtain ⟨-, -, -, -, hBoundTopLeft, hBoundTopRight, hBoundBottomLeft, hBoundBottomRight, hMatrixSpec5⟩ := ha
  dsimp only at h h₁₁ h₁₀ h₀₁ hBoundTopLeft hBoundTopRight hBoundBottomLeft hBoundBottomRight hMatrixSpec5
  have hu : ∀ {p : E}, O.valuation p = 1 → p * p⁻¹ = 1 := fun hp =>
    mul_inv_cancel₀ fun h0 => by simp [h0] at hp
  have hColLe := (valuation_inv_sub_inv_eq h₁₁ h₀₁).trans_le hBoundTopLeft
  have hInvDiffLe := (valuation_inv_sub_inv_eq h₁₀ h).trans_le hBoundTopRight
  have hRowLe := (valuation_inv_sub_inv_eq h₁₁ h₁₀).trans_le hBoundBottomLeft
  have hInvDiffBound := (valuation_inv_sub_inv_eq h₀₁ h).trans_le hBoundBottomRight
  have hinv : ∀ {p : E}, O.valuation p = 1 → O.valuation p⁻¹ ≤ 1 := fun hp => by simp [map_inv₀, hp]
  simp only [Prod.inv_mk]
  refine ⟨(O.valuation_le_one_iff _).1 (hinv h₁₁), (O.valuation_le_one_iff _).1 (hinv h₁₀),
    (O.valuation_le_one_iff _).1 (hinv h₀₁), (O.valuation_le_one_iff _).1 (hinv h), hColLe, hInvDiffLe, hRowLe, hInvDiffBound, ?_⟩
  have key : a00 * (a₁₁⁻¹ - a₁₀⁻¹ - a01⁻¹ + a00⁻¹) = -((a₁₁ - a₁₀ - a01 + a00) * a₁₁⁻¹ +
      (a₁₀ - a00) * (a₁₁⁻¹ - a₁₀⁻¹) + (a01 - a00) * (a₁₁⁻¹ - a01⁻¹)) := by
    linear_combination hu h₁₁ - hu h₁₀ - hu h₀₁ + hu h
  have hValKey := congrArg O.valuation key
  rw [map_mul, h, one_mul, Valuation.map_neg] at hValKey
  rw [hValKey]
  exact valuation_three_products_le O hMatrixSpec5 (hinv h₁₁) hBoundTopRight hRowLe hBoundBottomRight hColLe

theorem aeval_mem_mixed_difference_subring {k σ : Type} [CommRing k] [Algebra k E] (P : MvPolynomial (σ ⊕ σ) k)
    (hP : ∀ α, algebraMap k E (P.coeff α) ∈ O) {γ γ' : O.ValueGroup} {x x₀ y y₀ : σ → E} (hx : ∀ i, x i ∈ O)
    (hx₀ : ∀ i, x₀ i ∈ O) (hy : ∀ i, y i ∈ O) (hy₀ : ∀ i, y₀ i ∈ O) (hxx : ∀ i, O.valuation (x i - x₀ i) ≤ γ)
    (hYClose2 : ∀ i, O.valuation (y i - y₀ i) ≤ γ') :
    (aeval (Sum.elim x y) P, aeval (Sum.elim x y₀) P, aeval (Sum.elim x₀ y) P, aeval (Sum.elim x₀ y₀) P) ∈
      mixedDifferenceSubring O γ γ' := by
  let φ := (aeval (Sum.elim x y)).prod ((aeval (Sum.elim x y₀)).prod
    ((aeval (Sum.elim x₀ y)).prod (aeval (R := k) (Sum.elim x₀ y₀))))
  change φ P ∈ _
  rw [aeval_unique φ, aeval_def, eval₂_eq]
  refine Subring.sum_mem _ fun α _ => Subring.mul_mem _ ?_ (Subring.prod_mem _ fun i _ => Subring.pow_mem _ ?_ _)
  · simp [mem_mixed_difference_subring_iff, Prod.algebraMap_apply, hP α]
  · rcases i with i | i
    · simp [mem_mixed_difference_subring_iff, φ, hx i, hx₀ i, hxx i]
    · simp [mem_mixed_difference_subring_iff, φ, hy i, hy₀ i, hYClose2 i]

end ArithmeticResults.LogCotangent2.localGroupLawEstimate
