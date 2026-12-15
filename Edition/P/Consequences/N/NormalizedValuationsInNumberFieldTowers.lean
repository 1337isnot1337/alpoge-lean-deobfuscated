/- Reading edition
Constructs a valuation on an embedded extension field by normalizing vanishing orders with
the relative ramification index and establishes the tower relation for these indices.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.T.TorsionInertiaAndLocalOrderBounds

@[expose] public section

namespace ArithmeticResults.DegreeTheory


open StatementData IsDedekindDomain NumberField
open scoped NNReal

private lemma relative_ramification_index_pos {M M' : Type} [Field M] [NumberField M] [Field M']
    [NumberField M'] [Algebra M M'] (w' : HeightOneSpectrum (𝓞 M')) :
    0 < relativeRamificationIndex (F := M) w' :=
  w'.asIdeal.ramificationIdx_pos (𝓞 M)

theorem exists_normalized_extension_valuation {M M' : Type} [Field M] [NumberField M] [Field M']
    [NumberField M'] [Algebra M M'] (κ' : M' →+* ℂ) (w : HeightOneSpectrum (𝓞 M))
    (w' : HeightOneSpectrum (𝓞 M')) (hw : LiesAbovePrime2 w' w) :
    ∃ v' : Valuation κ'.fieldRange ℝ≥0,
      ValuationExtendsPrimeOrder (κ'.comp (algebraMap M M')) w κ'.fieldRange
        (fun x => ⟨algebraMap M M' x, rfl⟩) v' ∧
      ∀ y : M', y ≠ 0 → v' ⟨κ' y, y, rfl⟩ =
        (2 : ℝ≥0) ^ (-(projectiveVanishingOrder w' y : ℝ) / relativeRamificationIndex (F := M) w') := by
  have he : 0 < relativeRamificationIndex (F := M) w' := relative_ramification_index_pos w'
  set e := relativeRamificationIndex (F := M) w' with heDef2
  have hr : (1 : ℝ≥0) < 2 ^ ((e : ℝ)⁻¹) :=
    NNReal.one_lt_rpow (by norm_num) (by positivity)
  let v₀ : Valuation M' ℝ≥0 := (w'.valuation M').map
    (WithZeroMulInt.toNNReal (zero_lt_one.trans hr).ne')
    (WithZeroMulInt.toNNReal_strictMono hr).monotone
  let v' : Valuation κ'.fieldRange ℝ≥0 :=
    v₀.comap (κ'.rangeRestrictFieldEquiv.symm : κ'.fieldRange →+* M')
  have key : ∀ y : M', y ≠ 0 → v' ⟨κ' y, y, rfl⟩ =
      (2 : ℝ≥0) ^ (-(projectiveVanishingOrder w' y : ℝ) / e) := by
    intro y hy
    have hsymm : κ'.rangeRestrictFieldEquiv.symm ⟨κ' y, y, rfl⟩ = y := by
      rw [RingEquiv.symm_apply_eq]
      exact Subtype.ext rfl
    have hWitness : w'.valuation M' y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
    simp only [v', v₀, Valuation.comap_apply, RingHom.coe_coe, hsymm, Valuation.map_apply]
    rw [WithZeroMulInt.toNNReal_neg_apply _ hWitness, WithZero.toAdd_unzero_eq_log hWitness,
      ← NNReal.rpow_intCast, ← NNReal.rpow_mul]
    congr 1
    simp only [projectiveVanishingOrder, Int.cast_neg, neg_neg]
    field_simp
  refine ⟨v', fun x hx => ?_, key⟩
  have hx' : algebraMap M M' x ≠ 0 := (map_ne_zero _).2 hx
  change v' ⟨κ' (algebraMap M M' x), algebraMap M M' x, rfl⟩ = _
  rw [key _ hx', vanishing_order_algebraMap_eq_mul_ramification hw, ← heDef2, ← NNReal.rpow_intCast]
  congr 1
  push_cast
  field_simp

theorem relative_ramification_index_tower {L M M' : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Field M'] [NumberField M'] [Algebra L M] [Algebra M M'] [Algebra L M'] [IsScalarTower L M M']
    (w : HeightOneSpectrum (𝓞 L)) (w'' : HeightOneSpectrum (𝓞 M)) (w' : HeightOneSpectrum (𝓞 M'))
    (h₁ : LiesAbovePrime2 w' w'') (h₂ : LiesAbovePrime2 w'' w) :
    relativeRamificationIndex (F := L) w' = relativeRamificationIndex (F := M) w' * relativeRamificationIndex (F := L) w'' := by
  have : w'.asIdeal.LiesOver w''.asIdeal := ⟨h₁.symm⟩
  rw [relativeRamificationIndex, relativeRamificationIndex, relativeRamificationIndex, mul_comm]
  exact Ideal.ramificationIdx_tower (R := 𝓞 L) w''.asIdeal w'.asIdeal

end ArithmeticResults.DegreeTheory
