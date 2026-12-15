/- Reading edition
Proves a composite polynomial bound and finds a prime of size polylogarithmic in the
parameters, not dividing a given integer, at which a torus projection behaves well.
-/

import P.PureShimura.P.PrimeAvoidanceForCountingCurves
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.SpecialPoints.B.BoundedDataInstancesForMatrices
import P.PureShimura.E.EffectiveChebotarevStatement
import P.PureShimura.B.BoundedAdditiveWeightsAndGradings
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.A
open Matrix Finset Polynomial PureShimura2.L Module NumberField H IntermediateField
open Real (log log_le_log log_pow log_mul log_le_self log_le_sub_one_of_pos log_natCast_nonneg log_intCast_nonneg log_abs log_prod
  log_nonneg)
section
variable {F Γ : Type} [Field F] [CharZero F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
end
theorem composite_polynomial_bound (m e n W c : ℕ) : PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition m).conj2 ((PureShimuraBounds2.Y.Condition e).conj2 ((PureShimuraBounds2.Y.Condition n).conj2 ((PureShimuraBounds2.Y.Condition W).conj2 (PureShimuraBounds2.Y.Condition c))))) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun (K : ℕ) => ∀ a b d l t q : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ t → 0 ≤ d + l → d ≤ m → t ≤ (n + 1 : ℕ) * a + n + W →
    l ≤ (m ^ e : ℕ) * t → q ≤ (d + l + (b + t) + 2) ^ c → q ≤ (a + b + 2) ^ K :=
  ⟨_, fun a b d l t q a0 hBPos t0 d0 hd ht hl hq =>
    have z : 2 ≤ a + b + 2 := by linarith
    have T := ((((Le.c z (n + 1)).mul (j := 1) ⟨z, a0, by linarith⟩).add (Le.c z n)).add (Le.c z W)).of_dist_le2 t0 ht
    hq.trans ((((((Le.c z m).add ((Le.c z (m ^ e)).mul T)).add (Le.add (i := 1) ⟨z, hBPos, by linarith⟩ T)).add (Le.c z 2)).of_dist_le2
      (b := d + l + (b + t) + 2) (by linarith) (by rw [Nat.cast_two]; linarith)).pow c).2.2⟩
theorem exists_small_split_prime (wr : TorusFixesAndRegularElement) (idealUnit : hasTranslationInvariantSize.FixingEndomorphismProperties) (f1 : ThetaMatrixArithmetic.pairedRowProduct) (x_of_ground_relation_and_m : Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound) (evalRight : PureShimuraBounds2.QuantitativeReduction.ProjectiveDescentBound) (ch : E.EffectiveChebotarevFrobenius) (D : Datum2) : PureShimuraBounds2.Y.ExponentVector (PureShimuraBounds2.Y.Condition D) (PureShimuraBounds2.Y.affineLineGrading 3) PureShimuraBounds2.Y.Condition fun (c : ℕ) => PureShimuraBounds2.Y.ExponentVector (PureShimuraBounds2.Y.Condition D) (PureShimuraBounds2.Y.affineLineGrading 3) PureShimuraBounds2.Y.Condition fun (c' : ℕ) =>
    ∀ 𝔱 x δ (N j : ℕ), isAdmissibleTorusPoint D 𝔱 x → isFixedTorusConjugate D 𝔱 δ → (∀ z, δ *ᵥ z = z → z ∈ 𝔱) → 0 < N → IsIntegral ℤ ((N : ℚ) • δ) → Transfer4.Lower2 (N ^ j) δ →
      ∃ π, HasIntegralGrading 𝔱 π ∧ ∀ r : ℕ, 0 < r → ∃ q, IteratedContraction D c π q ∧ ¬ q ∣ r ∧ (q : ℝ) ≤ (log N + log r + 2) ^ c' := by
  classical
  obtain ⟨c, hc⟩ := exists_bounded_grading_of_projection wr D
  obtain ⟨e, he⟩ := evalRight
  obtain ⟨cH, ch⟩ := ch
  have hFactorialMulDetPos : 0 < (2 * c).factorial * (killingMatrix2 D.L ℤ).det.natAbs := mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.2 fun z =>
    killing_det_ne_zero (R := ℚ) D.mem ((Int.cast_det (killingMatrix2 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero])))
  have := PureShimuraBounds2.Y.FieldInequalityAt.logDetDefect (show Fintype.card (I c) ≤ 2 * c + 1 by rw [Fintype.card_coe, Int.card_Icc]; omega)
  refine ⟨c, (composite_polynomial_bound (Fintype.card (I c → I c)) e D.n ((2 * c).factorial * (killingMatrix2 D.L ℤ).det.natAbs) cH).imp_of_const
    fun K hK 𝔱 x δ N j mt i f hFCond g hGCond => ?_⟩
  obtain ⟨π, R, ν, pj, hRNonneg, hPowerComparison, t⟩ := proj idealUnit mt i f hFCond g
  obtain ⟨h, E, H, e0⟩ := hc 𝔱 x π mt pj
  refine ⟨π, pj, fun r hRCond => ?_⟩
  have Hσ := fun σ : ℂ ≃+* ℂ => (criterion_map_iff σ.toRingHom).2 H
  have hEZeroFixed : ∀ σ : ℂ ≃+* ℂ, σ.toRingHom.mapMatrix (E 0) = E 0 := fun σ => e0 ▸ Matrix.ext fun a b => map_ratCast σ _
  choose u auxVars hu using fun σ => H.binaryValuation (Hσ σ) (hEZeroFixed σ)
  obtain ⟨k, _, -, hKCond, hKAux⟩ := f1 ⊥ _ h (univ.image fun w : I c → I c => Function.invFun (ad D.L ℂ) (∑ i, (w i : ℤ) • E i))
    fun σ _ => mem_image.2 ⟨fun i => ⟨u σ i, auxVars σ i⟩, mem_univ _, (congrArg _ (by
      rw [← mul_one (ad _ _ _), ← H.sum, mul_sum, ← sum_coe_sort (I c)]
      exact sum_congr rfl fun i _ => ((hu σ i.1).trans (Int.cast_smul_eq_zsmul _ _ _)).symm)).trans
        (Function.leftInverse_invFun (ad_injective D.mem) _)⟩
  have le : adjoin ℚ (Set.range h) ≤ k := adjoin_le_iff.2 (Set.range_subset_iff.2 hKAux)
  haveI := FiniteDimensional.of_injective (inclusion le).toLinearMap (inclusion le).injective
  have dg := (LinearMap.finrank_le_finrank_of_injective (f := (inclusion le).toLinearMap) (inclusion le).injective).trans
    (hKCond.trans (Nat.mul_le_mul IntermediateField.finrank_bot.le card_image_le))
  have hMemAdjoinRange : ∀ a, h a ∈ adjoin ℚ (Set.range h) := fun a => subset_adjoin _ _ ⟨a, rfl⟩
  have fx : ∀ σ : ℂ ≃+* ℂ, σ.toRingHom ∘ h = h → ∀ b ∈ adjoin ℚ (Set.range h), σ b = b := fun σ s b m =>
    adjoin_le_subfield ℚ _ (K := σ.toRingHom.eqLocusField (.id ℂ)) (Set.range_subset_iff.2 fun a => map_ratCast σ a)
      (Set.range_subset_iff.2 (congrFun s)) m
  generalize adjoin ℚ (Set.range h) = L at this dg hMemAdjoinRange fx
  haveI : NumberField L := {}
  have hNatAbsPos := Int.natAbs_pos.2 hRNonneg
  have hValuationAux := fun (F Γ : Type) [Field F] [CharZero F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) h E
    (H : RankOneEigenDecomposition D.L c h E) e => curve_point_gives_solution v H e hGCond t
  have lt : log (N * R.natAbs * ((2 * c).factorial * (killingMatrix2 D.L ℤ).det.natAbs) : ℕ) ≤ (D.n + 1 : ℕ) * log N + D.n +
      ((2 * c).factorial * (killingMatrix2 D.L ℤ).det.natAbs : ℕ) := by
    have := log_le_log (Nat.cast_pos.2 hNatAbsPos) (Nat.cast_le.2 hPowerComparison)
    have hScaledLogTwoLe := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos two_pos) (D.n.cast_nonneg (α := ℝ))
    generalize (2 * c).factorial * _ = W at hFactorialMulDetPos
    rw [Nat.cast_pow, log_pow, Nat.cast_mul, Nat.cast_two, log_mul two_ne_zero (by positivity)] at this
    rw [Nat.cast_mul, Nat.cast_mul, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), Nat.cast_succ]
    linarith [log_le_self (W.cast_nonneg (α := ℝ))]
  have r1 := mul_pos (mul_pos hFCond hNatAbsPos) hFactorialMulDetPos
  generalize N * R.natAbs * _ = r₁ at hValuationAux lt r1
  have un : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr L → q ∣ r₁ := fun q qp d => by_contra fun nd => by
    obtain ⟨O, σ, v, hValuationCond, b, hBCond, hBAux⟩ := x_of_ground_relation_and_m _ q qp d
    obtain ⟨g1, -, g2⟩ := hValuationAux _ _ O.valuation h E H e0 (valuation_eq_one_of_dvd3 _ qp v nd)
    exact hBAux (fx σ (ad_injective D.mem (H.preserves_pairing_of_additivity _ (Hσ σ) (hEZeroFixed σ) g2 fun a => hValuationCond _
      (isAlgebraic_iff.1 (IsAlgebraic.of_finite ℚ (⟨_, hMemAdjoinRange a⟩ : L))) ((O.valuation_le_one_iff _).1 (g1 a)))) b hBCond)
  obtain ⟨q, Q, qp, nd, hQ, hn, -, l⟩ := ch L L 1 (r * r₁) (mul_pos hRCond r1)
  haveI := Fact.mk qp
  have n1 : ¬ q ∣ r₁ := fun z => nd (z.mul_left r)
  obtain ⟨ι⟩ := copyIndex (fun d => n1 (un q qp d)) (Ideal.IsMaximal.under _ Q) hn
  have hSubringCond := H.mem_hom_iff_intertwines (S := L.toSubfield.toSubring) (fun k _ => L.inv_mem (intCast_mem L k)) hMemAdjoinRange
  have H' := (criterion_map_iff ι).2 ((criterion_map_iff (algebraMap L ℂ) (h := fun a => ⟨_, hMemAdjoinRange a⟩) (E := fun i => of fun a b => ⟨_, hSubringCond i a b⟩)).1 H)
  have e1 : ι.mapMatrix (of fun a b => (⟨_, hSubringCond 0 a b⟩ : L)) = matrixCastHom ℚ_[q] π := Matrix.ext fun a b =>
    (congrArg ι (Subtype.ext ((congrFun₂ e0 a b).trans (map_ratCast (algebraMap L ℂ) _).symm))).trans (map_ratCast ι (π a b))
  have hLogNatNonneg : ∀ q : ℕ, 0 ≤ log q := log_natCast_nonneg
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)] at l
  refine ⟨q, ⟨_, _, _, H', e1, (hValuationAux _ _ NormedField.valuation _ _ H' e1 (valuation_eq_one_of_dvd3 _ qp (Padic.norm_p_lt_one (p := q)) n1)).2.1⟩,
    fun z => nd (z.mul_right _), hK _ _ _ _ _ _ (hLogNatNonneg _) (hLogNatNonneg _) (hLogNatNonneg _) (add_nonneg (Nat.cast_nonneg _) (by
      rw [log_abs]; exact log_intCast_nonneg _)) (by exact_mod_cast dg.trans_eq (one_mul _)) lt ((he L).trans (mul_le_mul
        (by exact_mod_cast Nat.pow_le_pow_left (dg.trans_eq (one_mul _)) e) ?_ (sum_nonneg fun q _ => hLogNatNonneg q) (Nat.cast_nonneg _))) l⟩
  refine (sum_le_sum_of_subset_of_nonneg (fun q m => Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors m, un q
    (Nat.prime_of_mem_primeFactors m) (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors m)), r1.ne'⟩) fun q _ _ => hLogNatNonneg q).trans ?_
  have p0 := fun q (m : q ∈ r₁.primeFactors) => Nat.pos_of_mem_primeFactors m
  rw [← log_prod fun q m => Nat.cast_ne_zero.2 (p0 q m).ne', ← Nat.cast_prod]
  exact log_le_log (Nat.cast_pos.2 (prod_pos p0)) (Nat.cast_le.2 (Nat.le_of_dvd r1 r₁.prod_primeFactors_dvd))
end PureShimura2.LatticeModel.A
