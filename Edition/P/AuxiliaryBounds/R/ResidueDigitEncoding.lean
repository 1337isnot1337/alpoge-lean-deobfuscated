/- Reading edition
Encodes vectors of residues as a quotient class modulo an ideal together with digit data,
and proves bounds for the resulting encoding under norm and house constraints.
-/

module
public import P.ZeroEstimates.I.IntegralBasisCoordinateAndHouseBounds
public import P.ZeroEstimates.I.IntegerLiftShiftOverflowProbability
public import P.ZeroEstimates.E.EqualBlockFiberApproximation
public import P.ZeroEstimates.G.GridCosetEncodingAndQuotientRecovery
public import P.ZeroEstimates.G.GridCosetCodingErrorBounds
public import P.AuxiliaryBounds.D.DigitShiftBijectionAndProbability

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory PrimeCoordinates

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

def residueDigitPair (b : Module.Basis D ℤ (𝓞 L)) (𝔫 : Ideal (𝓞 L)) (Ω : ℕ) {q : ℕ} (x : ResidueVector D q) :
    (𝓞 L ⧸ 𝔫) × (D → ℕ) :=
  (Ideal.Quotient.mk 𝔫 (lift2 b x), coordinateQuotient2 Ω x)

theorem residueDigit_encoding_bound {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : IntegralBasisBounds2 b c) {π : 𝓞 L} (hπ : π ≠ 0)
    {𝔫 : Ideal (𝓞 L)} (hIdealNeZero : 𝔫 ≠ ⊥) (hCongruence : 𝔫 ≤ Ideal.span {π}) {normRoot : ℝ}
    (hNormOne7 : (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ normRoot) (hOneLeDeg : 1 ≤ normRoot) {R : ℝ}
    (hR : NumberField.house (π : L) ≤ R) (hInvAux4 : NumberField.house ((π : L)⁻¹) ≤ R) {Ω : ℕ} (hPos22 : 1 ≤ Ω)
    {q modulus8 : ℕ} [NeZero q] [NeZero modulus8] {X'' : SampleDomain → ResidueVector D q} {Y₀ : SampleDomain → ResidueVector D modulus8} (hU : Uniform2 (pair2 X'' Y₀)) :
    let X : SampleDomain → ResidueVector D q := fun ω => X'' ω - coordReduce b q (π * lift2 b (Y₀ ω))
    let τ₀ : ℝ := 10 * c ^ 5 * (R * modulus8 / q + R * ((Ω : ℝ) + normRoot) / modulus8 + normRoot / Ω)
    ∃ (C : SampleDomain → ℕ) (Y' : SampleDomain → ResidueVector D modulus8), determinedBy C (pair2 X'' Y₀) ∧ Indep C X'' ∧ determinedBy Y' (pair2 X Y₀) ∧
      determinedBy Y₀ (pair2 X Y') ∧ Uniform2 (pair2 X Y') ∧
      ∃ (f : ResidueVector D q × ℕ → ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × ResidueVector D modulus8)
        (g : ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × ResidueVector D modulus8 → ResidueVector D q × ℕ),
        prob (fun ω => f (X'' ω, C ω) ≠ (residueDigitPair b 𝔫 Ω (X ω), Y' ω)) ≤ τ₀ ∧
        prob (fun ω => g (residueDigitPair b 𝔫 Ω (X ω), Y' ω) ≠ (X'' ω, C ω)) ≤ τ₀ := by
  intro X τ₀
  classical
  have hc1 : 1 ≤ c := hb.one_le
  have hdc : (Fintype.card D : ℝ) ≤ c := hb.card_le
  have hPiCastNeZero : (π : L) ≠ 0 := (NumberField.RingOfIntegers.coe_ne_zero_iff).2 hπ
  have hR1 : 1 ≤ R :=
    le_trans (NumberField.one_le_house_of_isIntegral (NumberField.RingOfIntegers.isIntegral_coe π) hPiCastNeZero) hR
  have hqPos : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hLowerPos : 0 < modulus8 := Nat.pos_of_ne_zero (NeZero.ne modulus8)
  have hIndepXDoubleYZero : Indep X'' Y₀ := (nondegenerate_pair_iff.1 hU).2.2
  have hXDoubleNondeg : Uniform2 X'' := (nondegenerate_pair_iff.1 hU).1
  let e1 : ResidueVector D q × ResidueVector D modulus8 ≃ ResidueVector D q × ResidueVector D modulus8 :=
    { toFun := fun p => (p.1 - coordReduce b q (π * lift2 b p.2), p.2)
      invFun := fun p => (p.1 + coordReduce b q (π * lift2 b p.2), p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hPairXYZeroNondeg : Uniform2 (pair2 X Y₀) := hU.comp (uniform_fibers_equiv e1)
  obtain ⟨t, ht, ht'⟩ : ∃ t : ℕ, c * normRoot ≤ t ∧ (t : ℝ) < c * normRoot + 1 :=
    ⟨⌈c * normRoot⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by nlinarith)⟩
  by_cases hCard11 : 2 * t < Ω
  swap
  · have h1 : (1 : ℝ) ≤ τ₀ :=
      GridCosetCoding.one_le_grid_bound_of_le_two_mul_t hc1 (by linarith) hOneLeDeg ht' hPos22 (by omega) hqPos hLowerPos
    exact ⟨fun _ => 0, Y₀, fun _ _ _ => rfl,
      hIndepXDoubleYZero.symm.mono (fun _ _ _ => rfl) (Locality.factors_through_self X''),
      Locality.snd_factors_through_pair _ _, Locality.snd_factors_through_pair _ _, hPairXYZeroNondeg, fun _ => 0, fun _ => 0,
      (Locality.prob_le_one2 _).trans h1, (Locality.prob_le_one2 _).trans h1⟩
  obtain ⟨rep, hrep, hRepSpec⟩ := hb.exists_measurable_rep hIdealNeZero
  have hRepLeT : ∀ r, maxCoordAbs b (rep r) ≤ t := by
    intro r
    have h1 : (maxCoordAbs b (rep r) : ℝ) ≤ t :=
      (hRepSpec r).trans ((mul_le_mul_of_nonneg_left hNormOne7 (by linarith)).trans ht)
    exact_mod_cast h1
  have hCopySumCard : (Fintype.card (ResidueVector D modulus8) : ℝ) = (modulus8 : ℝ) ^ Fintype.card D := by
    simp [ResidueVector, Fintype.card_fun, ZMod.card]
  have hExistsCounts : ∀ x : ResidueVector D q, ∃ (H : ResidueVector D modulus8 → ℕ) (I : (D → ℤ) × (𝓞 L ⧸ 𝔫) → ℕ)
      (J : ℕ → (D → ℤ) × (𝓞 L ⧸ 𝔫)),
      (∃ e : ResidueVector D modulus8 ≃ Fin (Fintype.card (ResidueVector D modulus8)),
        ∀ y, H y = (e y : ℕ) / ⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊) ∧
      (((Finset.univ.filter fun y => ¬ (GridCosetCoding.IsDecodableLabel b π 𝔫 Ω modulus8 t x (GridCosetCoding.cellAndResidue b π 𝔫 Ω x y) ∧
          J (H y) = GridCosetCoding.cellAndResidue b π 𝔫 Ω x y ∧ I (GridCosetCoding.cellAndResidue b π 𝔫 Ω x y) = H y)).card : ℕ) : ℝ) ≤
        (2 * c ^ 4 * R * (Ω + t + 1) / modulus8 +
          (1 - (⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊ : ℝ) /
            (((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫))) * Fintype.card (ResidueVector D modulus8) := by
    intro x
    have hg := GridCosetCoding.grid_coset_coding_bound hb hπ hIdealNeZero hCongruence hNormOne7 hOneLeDeg hR hInvAux4 ht hCard11 (modulus8 := modulus8) x
    dsimp only at hg
    obtain ⟨hs1, hsa, hFiberSum, hFiberSpec⟩ := hg
    exact exists_equal_block_fiber_matching (GridCosetCoding.cellAndResidue b π 𝔫 Ω x) (GridCosetCoding.IsDecodableLabel b π 𝔫 Ω modulus8 t x) hs1 hsa hFiberSum
      (by rw [hCopySumCard]; exact hFiberSpec)
  choose H I J hHNonneg2 hBound29 using hExistsCounts
  choose E hE using hHNonneg2
  let pairEquiv : ResidueVector D q × ResidueVector D modulus8 ≃ ResidueVector D q × ResidueVector D modulus8 :=
    { toFun := fun p => (p.1, p.2 + coordReduce b modulus8 (GridCosetCoding.recoverQuotient b 𝔫 rep Ω π p.1))
      invFun := fun p => (p.1, p.2 - coordReduce b modulus8 (GridCosetCoding.recoverQuotient b 𝔫 rep Ω π p.1))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  let Φ : ResidueVector D q × ResidueVector D modulus8 ≃ ResidueVector D q × Fin (Fintype.card (ResidueVector D modulus8)) :=
    { toFun := fun p => (p.1, E p.1 p.2)
      invFun := fun p => (p.1, (E p.1).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  let C : SampleDomain → ℕ := fun ω => H (X'' ω) (Y₀ ω)
  let Y' : SampleDomain → ResidueVector D modulus8 := fun ω => Y₀ ω + coordReduce b modulus8 (GridCosetCoding.recoverQuotient b 𝔫 rep Ω π (X ω))
  have hW : prob (fun ω => lift2 b (X ω) ≠ GridCosetCoding.liftDiff b π (X'' ω) (Y₀ ω)) ≤
      Fintype.card D * ⌊c ^ 3 * R * modulus8⌋₊ / q := by
    have hind : Indep X'' (fun ω => -(π * lift2 b (Y₀ ω))) :=
      hIndepXDoubleYZero.mono (Locality.factors_through_self X'') (fun ω ω' h => by
        have h' : Y₀ ω = Y₀ ω' := h
        show -(π * lift2 b (Y₀ ω)) = -(π * lift2 b (Y₀ ω'))
        rw [h'])
    have hc3 : 0 ≤ c ^ 3 := pow_nonneg (by linarith) 3
    have hB : ∀ ω, maxCoordAbs b (-(π * lift2 b (Y₀ ω))) ≤ ⌊c ^ 3 * R * modulus8⌋₊ := by
      intro ω
      apply Nat.le_floor
      have hneg : maxCoordAbs b (-(π * lift2 b (Y₀ ω))) = maxCoordAbs b (π * lift2 b (Y₀ ω)) := by
        simp [maxCoordAbs]
      rw [hneg]
      have h1 := hb.maxCoordAbs_mul_le π (lift2 b (Y₀ ω))
      have h2 : (maxCoordAbs b (lift2 b (Y₀ ω)) : ℝ) ≤ modulus8 := by exact_mod_cast (maxCoordAbs_integerLift_lt b (Y₀ ω)).le
      exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hR hc3) h2 (Nat.cast_nonneg _)
        (mul_nonneg hc3 (by linarith)))
    refine le_trans (DigitShift.prob_mono8 ?_) (prob_integerLift_shift_ne_le b hXDoubleNondeg hind hB)
    intro ω hω heq
    apply hω
    have hX : X ω = shiftByElement b (X'' ω) (-(π * lift2 b (Y₀ ω))) := by
      show X'' ω - coordReduce b q (π * lift2 b (Y₀ ω)) = X'' ω + coordReduce b q (-(π * lift2 b (Y₀ ω)))
      rw [← coordReduceHom_apply, ← coordReduceHom_apply, map_neg, sub_eq_add_neg]
    rw [hX, heq]
    simp [GridCosetCoding.liftDiff, sub_eq_add_neg]
  have hF : prob (fun ω => ¬ (GridCosetCoding.IsDecodableLabel b π 𝔫 Ω modulus8 t (X'' ω) (GridCosetCoding.cellAndResidue b π 𝔫 Ω (X'' ω) (Y₀ ω)) ∧
      J (X'' ω) (H (X'' ω) (Y₀ ω)) = GridCosetCoding.cellAndResidue b π 𝔫 Ω (X'' ω) (Y₀ ω) ∧
      I (X'' ω) (GridCosetCoding.cellAndResidue b π 𝔫 Ω (X'' ω) (Y₀ ω)) = H (X'' ω) (Y₀ ω))) ≤
      2 * c ^ 4 * R * (Ω + t + 1) / modulus8 +
          (1 - (⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊ : ℝ) /
            (((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫)) := by
    let P : ResidueVector D q × ResidueVector D modulus8 → Prop := fun p =>
      ¬ (GridCosetCoding.IsDecodableLabel b π 𝔫 Ω modulus8 t p.1 (GridCosetCoding.cellAndResidue b π 𝔫 Ω p.1 p.2) ∧
        J p.1 (H p.1 p.2) = GridCosetCoding.cellAndResidue b π 𝔫 Ω p.1 p.2 ∧
        I p.1 (GridCosetCoding.cellAndResidue b π 𝔫 Ω p.1 p.2) = H p.1 p.2)
    have hpr := Locality.prob_uniform_pred hU P
    refine (le_of_eq hpr).trans ?_
    unfold FiniteEntropy.prob
    have hp1 := Fintype.card_pos (α := ResidueVector D q)
    have hp2 := Fintype.card_pos (α := ResidueVector D modulus8)
    rw [Fintype.card_prod, Nat.cast_mul, div_le_iff₀ (by positivity)]
    refine le_trans (le_of_eq (b := ∑ x : ResidueVector D q, (((Finset.univ.filter fun y => P (x, y)).card : ℕ) : ℝ)) ?_) ?_
    · rw [← Nat.cast_sum]
      congr 1
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_filter]
      all_goals exact Finset.sum_congr rfl fun y _ => by congr
    calc ∑ x : ResidueVector D q, (((Finset.univ.filter fun y => P (x, y)).card : ℕ) : ℝ)
        ≤ ∑ _x : ResidueVector D q, (2 * c ^ 4 * R * (Ω + t + 1) / modulus8 +
          (1 - (⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊ : ℝ) /
            (((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫))) * Fintype.card (ResidueVector D modulus8) :=
          Finset.sum_le_sum fun x _ => hBound29 x
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hIdealNormPos : (0 : ℝ) < Ideal.absNorm 𝔫 := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => hIdealNeZero (Ideal.absNorm_eq_zero_iff.1 h))
  have hMeasureLeTau : prob _ ≤ τ₀ := (DigitShift.prob_or_le_add _ _).trans ((add_le_add hW hF).trans (by
    rw [← add_assoc]
    exact GridCosetCoding.floor_ceil_error_le hc1 hdc hR1 hOneLeDeg hIdealNormPos ht ht' hCard11 hqPos hLowerPos))
  let f : ResidueVector D q × ℕ → ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × ResidueVector D modulus8 := fun p =>
    (GridCosetCoding.toNatGridPair (J p.1 p.2),
      coordReduce b modulus8 (GridCosetCoding.exactDiv π (lift2 b p.1 - GridCosetCoding.gridCorner b 𝔫 rep Ω (GridCosetCoding.toNatGridPair (J p.1 p.2)))))
  let g : ((𝓞 L ⧸ 𝔫) × (D → ℕ)) × ResidueVector D modulus8 → ResidueVector D q × ℕ := fun p =>
    (coordReduce b q (GridCosetCoding.gridCorner b 𝔫 rep Ω p.1 + π * lift2 b p.2),
      I (coordReduce b q (GridCosetCoding.gridCorner b 𝔫 rep Ω p.1 + π * lift2 b p.2)) (GridCosetCoding.toIntGridPair p.1))
  refine ⟨C, Y', ?_, ?_, ?_, ?_, ?_, f, g, le_trans (DigitShift.prob_mono8 ?_) hMeasureLeTau,
    le_trans (DigitShift.prob_mono8 ?_) hMeasureLeTau⟩
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show H (X'' ω) (Y₀ ω) = H (X'' ω') (Y₀ ω')
    rw [h1, h2]
  · have hPairXDoubleENondeg : Uniform2 (pair2 X'' fun ω => E (X'' ω) (Y₀ ω)) := hU.comp (uniform_fibers_equiv Φ)
    refine (nondegenerate_pair_iff.1 hPairXDoubleENondeg).2.2.symm.mono ?_ (Locality.factors_through_self X'')
    intro ω ω' h
    have h' : E (X'' ω) (Y₀ ω) = E (X'' ω') (Y₀ ω') := h
    show H (X'' ω) (Y₀ ω) = H (X'' ω') (Y₀ ω')
    rw [hE, hE, h']
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    show Y₀ ω + coordReduce b modulus8 (GridCosetCoding.recoverQuotient b 𝔫 rep Ω π (X ω)) =
      Y₀ ω' + coordReduce b modulus8 (GridCosetCoding.recoverQuotient b 𝔫 rep Ω π (X ω'))
    rw [h1, h2]
  · intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h2' : Y₀ ω + coordReduce b modulus8 (GridCosetCoding.recoverQuotient b 𝔫 rep Ω π (X ω)) =
        Y₀ ω' + coordReduce b modulus8 (GridCosetCoding.recoverQuotient b 𝔫 rep Ω π (X ω')) := h2
    rw [h1] at h2'
    exact add_right_cancel h2'
  · exact (hU.comp (uniform_fibers_equiv e1)).comp (uniform_fibers_equiv pairEquiv)
  · intro ω hNonzero
    by_contra hc
    push_neg at hc
    obtain ⟨hw, hgd, hIndexJ, hI⟩ := hc
    obtain ⟨m1, hMeasureEq2, hSnd4, hSpec35⟩ := GridCosetCoding.grid_coset_encoding_recovery b hπ hCongruence hrep hRepLeT hPos22 (X'' ω) (Y₀ ω) hw
    apply hNonzero
    show (GridCosetCoding.toNatGridPair (J (X'' ω) (H (X'' ω) (Y₀ ω))),
      coordReduce b modulus8 (GridCosetCoding.exactDiv π (lift2 b (X'' ω) -
        GridCosetCoding.gridCorner b 𝔫 rep Ω (GridCosetCoding.toNatGridPair (J (X'' ω) (H (X'' ω) (Y₀ ω))))))) =
      (residueDigitPair b 𝔫 Ω (X ω), Y' ω)
    rw [hIndexJ]
    exact Prod.ext hMeasureEq2 hSnd4.symm
  · intro ω hNonzero
    by_contra hc
    push_neg at hc
    obtain ⟨hw, hgd, hIndexJ, hI⟩ := hc
    obtain ⟨m1, hMeasureEq2, hSnd4, hSpec35⟩ := GridCosetCoding.grid_coset_encoding_recovery b hπ hCongruence hrep hRepLeT hPos22 (X'' ω) (Y₀ ω) hw
    apply hNonzero
    have hY' : Y' ω = coordReduce b modulus8 (GridCosetCoding.exactDiv π (lift2 b (X'' ω) -
        GridCosetCoding.gridCorner b 𝔫 rep Ω (GridCosetCoding.toNatGridPair (GridCosetCoding.cellAndResidue b π 𝔫 Ω (X'' ω) (Y₀ ω))))) := hSnd4
    have hr : residueDigitPair b 𝔫 Ω (X ω) = GridCosetCoding.toNatGridPair (GridCosetCoding.cellAndResidue b π 𝔫 Ω (X'' ω) (Y₀ ω)) := hMeasureEq2.symm
    have hx : coordReduce b q (GridCosetCoding.gridCorner b 𝔫 rep Ω (residueDigitPair b 𝔫 Ω (X ω)) + π * lift2 b (Y' ω)) = X'' ω := by
      rw [hY', hr]
      exact hSpec35 hgd
    have hl : GridCosetCoding.toIntGridPair (residueDigitPair b 𝔫 Ω (X ω)) = GridCosetCoding.cellAndResidue b π 𝔫 Ω (X'' ω) (Y₀ ω) := m1
    show (coordReduce b q (GridCosetCoding.gridCorner b 𝔫 rep Ω (residueDigitPair b 𝔫 Ω (X ω)) + π * lift2 b (Y' ω)),
      I (coordReduce b q (GridCosetCoding.gridCorner b 𝔫 rep Ω (residueDigitPair b 𝔫 Ω (X ω)) + π * lift2 b (Y' ω)))
        (GridCosetCoding.toIntGridPair (residueDigitPair b 𝔫 Ω (X ω)))) = (X'' ω, C ω)
    rw [hx, hl]
    exact Prod.ext rfl hI

end ZeroEstimates.Field
