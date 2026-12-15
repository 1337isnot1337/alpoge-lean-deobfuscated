/- Reading edition
Quantizes discrete valuations below one, relates valuation depth to positive logarithms of
inverses, and compares local zero sums of polynomial values with heights to lift a
separable evaluation bound.
-/

module
public import P.Consequences.P.ProjectiveOrbitPrimitivePrimeReductions
public import P.Consequences.F.FinitePoleSupportHeightBound

@[expose] public section

noncomputable section

namespace ArithmeticResults.HomogeneousMap

open NumberField IsDedekindDomain Real Module Height Polynomial StatementData ArithmeticCore.V.Vojta ProjectiveDynamics

variable {F : Type} [Field F] [NumberField F]

private lemma valuation_le_exp_neg_one_of_lt_one (v : HeightOneSpectrum (𝓞 F)) {y : F}
    (hy : v.valuation F y < 1) : v.valuation F y ≤ WithZero.exp (-1) := by
  rw [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
  simpa using hy

private lemma valuation_le_exp_neg_two_of_lt (v : HeightOneSpectrum (𝓞 F)) {y z : F}
    (hz : v.valuation F z < 1) (hyz : v.valuation F y < v.valuation F z) :
    v.valuation F y ≤ WithZero.exp (-2) := by
  rw [← WithZero.lt_mul_exp_iff_le WithZero.exp_ne_zero, ← WithZero.exp_add]
  exact hyz.trans_le ((valuation_le_exp_neg_one_of_lt_one v hz).trans (by norm_num))

private lemma mul_log_abs_norm_le_pos_log_inv (v : HeightOneSpectrum (𝓞 F)) {y : F} (hy : y ≠ 0)
    (k : ℕ) (hk : v.valuation F y ≤ WithZero.exp (-(k : ℤ))) :
    k * log (Ideal.absNorm v.asIdeal) ≤ log⁺ (FinitePlace.mk v y⁻¹) := by
  have hN : (1 : ℝ) < Ideal.absNorm v.asIdeal :=
    mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have hle : FinitePlace.mk v y ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-(k : ℤ)) := by
    rw [FinitePlace.mk_apply, FinitePlace.norm_embedding']
    have := (WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone hk
    rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero] at this
    exact_mod_cast this
  have hpos : 0 < FinitePlace.mk v y := FinitePlace.pos_iff.2 hy
  rw [map_inv₀, ← log_pow, posLog_apply]
  refine (log_le_log (by positivity) ?_).trans (le_max_right _ _)
  rw [zpow_neg, zpow_natCast] at hle
  exact le_inv_of_le_inv₀ hpos (by simpa using hle)

private lemma finite_support_logPos_inv {y : F} (hy : y ≠ 0) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) => log⁺ (FinitePlace.mk v y⁻¹)).Finite := by
  have h := FinitePlace.hasFiniteMulSupport (K := F) (inv_ne_zero hy)
  refine (h.preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn).subset fun v hWitness => ?_
  contrapose! hWitness
  simp only [Set.mem_preimage, Function.mem_mulSupport, not_not] at hWitness
  simp only [Function.mem_support, not_not]
  exact hWitness ▸ posLog_one

private lemma finsum_logPos_inv_le_logHeight {y : F} :
    ∑ᶠ v : HeightOneSpectrum (𝓞 F), log⁺ (FinitePlace.mk v y⁻¹) ≤ logHeight₁ y := by
  have h : ∑ᶠ v : HeightOneSpectrum (𝓞 F), log⁺ (FinitePlace.mk v y⁻¹) =
      ∑ᶠ w : FinitePlace F, log⁺ (w y⁻¹) :=
    finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun w => log⁺ (w y⁻¹))
  rw [← logHeight₁_inv, NumberField.logHeight₁_eq, h, le_add_iff_nonneg_left]
  exact Finset.sum_nonneg fun w _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg

private lemma two_input_sub_le_ht_eval (P : F[X]) {x : F} (hx : P.eval x ≠ 0) :
    2 * normalizedLogRadicalAtIntegralPlaces P x - simpleZeroLogCount P x ≤ ht (P.eval x) := by
  classical
  rw [normalizedLogRadicalAtIntegralPlaces, simpleZeroLogCount, ht]
  set y := P.eval x
  have ha := finite_support_logPos_inv hx
  have hsub (Q : HeightOneSpectrum (𝓞 F) → Prop) [DecidablePred Q]
      (hQ : ∀ v, Q v → v.valuation F y < 1) :
      (fun v => if Q v then log (Ideal.absNorm v.asIdeal) else 0).support ⊆ ha.toFinset := by
    intro v hWitness
    have hQAux2 : Q v := by_contra fun h => hWitness (ite_eq_right_iff.2 fun h' => (h h').elim)
    have := mul_log_abs_norm_le_pos_log_inv v hx 1 (by simpa using valuation_le_exp_neg_one_of_lt_one v (hQ v hQAux2))
    have hN : (0 : ℝ) < log (Ideal.absNorm v.asIdeal) :=
      log_pos (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)
    simp only [Set.Finite.coe_toFinset, Function.mem_support]
    push_cast at this
    linarith
  simp only [finsum_eq_if]
  rw [finsum_eq_finsetSum_of_support_subset _ (hsub _ fun v h => h.2),
    finsum_eq_finsetSum_of_support_subset _ (hsub _ fun v h => h.2.1), mul_div_assoc',
    ← sub_div]
  refine div_le_div_of_nonneg_right (le_trans ?_ finsum_logPos_inv_le_logHeight) (Nat.cast_nonneg _)
  rw [finsum_eq_finsetSum_of_support_subset (fun v => log⁺ (FinitePlace.mk v y⁻¹))
    ha.coe_toFinset.ge, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  have h1 := mul_log_abs_norm_le_pos_log_inv v hx 1
  have h2 := mul_log_abs_norm_le_pos_log_inv v hx 2
  push_cast at h1 h2
  split_ifs with hA hB hB
  · linarith [h1 (by simpa using valuation_le_exp_neg_one_of_lt_one v hA.2)]
  · push Not at hB
    obtain ⟨z, hz, hyz⟩ := hB hA.1 hA.2
    linarith [h2 (by simpa using valuation_le_exp_neg_two_of_lt v hz hyz)]
  · exact (hA ⟨hB.1, hB.2.1⟩).elim
  · simpa using posLog_nonneg

private lemma bound_le_pole_add_input (P : F[X]) {x : F} (hx : P.eval x ≠ 0) :
    polynomialPrimeSum P x ≤ logDenominatorSupport x + normalizedLogRadicalAtIntegralPlaces P x := by
  classical
  let A : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hA (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ A v := log_natCast_nonneg _
  let s := valuationSupport x ∪ valuationSupport (P.eval x)
  have hUpperEstimate (v : HeightOneSpectrum (𝓞 F)) (h : 1 < v.valuation F x) : v ∈ s := by
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at h
    exact Finset.mem_union_left _ ((mem_valuationSupport_iff hx0).2 h.ne')
  have hZeroTerm (v : HeightOneSpectrum (𝓞 F)) (h : v.valuation F (P.eval x) < 1) : v ∈ s :=
    Finset.mem_union_right _ ((mem_valuationSupport_iff hx).2 h.ne)
  have hfin (Q : HeightOneSpectrum (𝓞 F) → Prop) (hQ : ∀ v, Q v → v ∈ s) :
      (Function.support fun v => ∑ᶠ (_ : Q v), A v).Finite := by
    refine s.finite_toSet.subset fun v hWitness => ?_
    by_contra h
    exact hWitness (show ∑ᶠ (_ : Q v), A v = 0 by rw [finsum_eq_if, ite_eq_right fun hv' => h (hQ v hv')])
  have hT := hfin (fun v => 1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1)
    fun v h => h.elim (hUpperEstimate v) (hZeroTerm v)
  have hP := hfin (fun v => 1 < v.valuation F x) hUpperEstimate
  have hR := hfin (fun v => v.valuation F x ≤ 1 ∧ v.valuation F (P.eval x) < 1)
    fun v h => hZeroTerm v h.2
  have hPoint4 (v : HeightOneSpectrum (𝓞 F)) :
      ∑ᶠ (_ : 1 < v.valuation F x ∨ v.valuation F (P.eval x) < 1), A v ≤
        ∑ᶠ (_ : 1 < v.valuation F x), A v +
          ∑ᶠ (_ : v.valuation F x ≤ 1 ∧ v.valuation F (P.eval x) < 1), A v := by
    simp only [finsum_eq_if]
    split_ifs with h₁ h₂ h₃ h₃ h₂ h₃ <;> first
      | linarith [hA v]
      | exact absurd ⟨not_lt.1 h₂, h₁.resolve_left h₂⟩ h₃
  rw [polynomialPrimeSum, logDenominatorSupport, normalizedLogRadicalAtIntegralPlaces, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← finsum_add_distrib hP hR]
  exact finsum_le_finsum hT ((hP.union hR).subset (Function.support_add _ _)) hPoint4

private lemma growth_square_bound {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    2 * G g + (g + 1) ^ 2 ≤ G' g := by
  have h₀ := hG.1.add_two_le_growth g
  have h₁ : G g ≤ G^[1] g := le_rfl
  have h₂ : g + 1 ≤ G^[1] g := by rw [Function.iterate_one]; omega
  have h₃ : 2 ≤ G^[1] g := by rw [Function.iterate_one]; omega
  have h₄ : G g + G g ≤ G^[2] g := hG.1.val_add_le h₁ h₁
  have h₅ : (g + 1) ^ 2 ≤ G^[2] g := hG.1.twice_pow_le h₂ h₃
  have : G g + G g + (g + 1) ^ 2 ≤ G^[3] g := hG.1.val_add_le h₄ h₅
  rw [two_mul]
  exact Lift.le hG this (by norm_num)

theorem lift_separable_eval_bound : PrimeSumBoundsFromPolynomialGap := by
  intro G G' hG hVal2 F _ _ g₀ hSAux g P hg hP hsep x hx
  have hSepBound2 := hSAux g P hg hP hsep x hx
  have hDivEq2 := bound_le_pole_add_input P hx
  have hUpperEstimate := finite_pole_support_le_height F x
  have hHeight := ht_nonneg x
  have hε : 1 / ((g : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [g.cast_nonneg (α := ℝ)]
  have hMulLe39 := mul_le_mul_of_nonneg_right hε hHeight
  have hC : (2 * G g + (g + 1) ^ 2 : ℝ) ≤ G' g := by exact_mod_cast growth_square_bound hG g
  have hgGrowth : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hRoot5 : ((P.natDegree : ℝ) - 3) * ht x ≤ normalizedLogRadicalAtIntegralPlaces P x + G g := by nlinarith
  refine ⟨by nlinarith [sq_nonneg ((g : ℝ) + 1)], ?_⟩
  have hAux := two_input_sub_le_ht_eval P hx
  have hEventually21 := hVal2 F P P.natDegree g x le_rfl fun k => hP.2 k
  have hn : (P.natDegree : ℝ) ≤ g := by exact_mod_cast hP.1
  have hsq : ((P.natDegree : ℝ) + 1) * ((g : ℝ) + 1) ≤ ((g : ℝ) + 1) ^ 2 := by
    rw [sq]
    gcongr
  linarith

end ArithmeticResults.HomogeneousMap
