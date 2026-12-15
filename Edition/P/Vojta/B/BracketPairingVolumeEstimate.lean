/- Reading edition
Combines rational place estimates for logarithmic derivative pairings of Lie brackets with
a numerical inequality to obtain a volume estimate.
-/

module
public import P.Vojta.L.LogDerivPairingAndGermEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly
open Matrix Height ArithmeticCore.V.Vojta ArithmeticCore.V.AbcCriteria
open ArithmeticCore.V.AtlasAssembly.CutWeightBasics
open Fintype (card)

namespace ContactApproximationReduction

private lemma projective_level_of_single_row_bound (hPL : RationalPlaces.ProductFormulaProperties) {ι A : Type} [Fintype A] (x : ι → ℚ)
    (V : Matrix A ι ℚ) (U₁ : Matrix Unit ι ℚ) (hThetaEq5 : ℚ) (Λ : ℝ) (hSqrtBudgetLtOne : hThetaEq5 ≠ 0)
    (hS : IsBoundedTangentFunctional x (fromRows V U₁) (Real.exp (-Λ)) (Sum.elim 0 fun _ => hThetaEq5)) : DeterminantDecayBound x V U₁ Λ := by
  classical
  have habs : ∀ w t, placeNorm w t = RationalPlaces.stageFactor w t := fun w t => (hPL.1 w t).symm
  have hfin := (hPL.2.2 hThetaEq5 hSqrtBudgetLtOne).1
  have hFinite : (Function.support fun w : Option Nat.Primes => w.elim Λ fun _ => (0 : ℝ)).Finite :=
    (Set.finite_singleton none).subset fun w hw => by cases w <;> simp_all
  refine ⟨fun w => Real.log (placeNorm w hThetaEq5) + w.elim Λ fun _ => 0, ?_, ?_, ?_⟩
  · refine (hfin.union hFinite).subset fun w hw => ?_
    by_contra hc
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at hc
    exact hw (show Real.log (placeNorm w hThetaEq5) + _ = 0 by rw [hc.1, hc.2, add_zero])
  · rw [finsum_add_distrib hfin hFinite, (hPL.2.2 hThetaEq5 hSqrtBudgetLtOne).2.1,
      finsum_eq_single _ none fun w hw => by cases w <;> simp_all]
    simp
  · intro w C' C hball
    have hWitness : Sum.elim (C' ()) (fun _ => C () ()) ᵥ* fromRows V U₁ = (C' * V + C * U₁) () := by
      funext l
      simp [vecMul, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type]
    have hS' := hS w _ (by rw [hWitness]; exact hball ())
    have hDot : Sum.elim (C' ()) (fun _ => C () ()) ⬝ᵥ Sum.elim (0 : A → ℚ) (fun _ : Unit => hThetaEq5) =
        C () () * hThetaEq5 := by
      simp [dotProduct, Fintype.sum_sum_type]
    rw [hDot, habs, map_mul, ← habs, ← habs] at hS'
    have hpos : 0 < placeNorm w hThetaEq5 := by rw [habs]; exact (RationalPlaces.stageFactor w).pos hSqrtBudgetLtOne
    have hExp : Real.exp (-(Real.log (placeNorm w hThetaEq5) + w.elim Λ fun _ => 0)) =
        Real.exp (-(w.elim Λ fun _ => 0)) / placeNorm w hThetaEq5 := by
      rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hpos, div_eq_mul_inv,
        mul_comm]
    rw [det_unique, hExp, le_div_iff₀ hpos]
    refine hS'.trans (le_of_eq ?_)
    cases w <;> simp

private lemma place_norm_bracket_pairing_le_exp (hSubsetF : DerivationIndependence) (hPL : RationalPlaces.ProductFormulaProperties) (hR : GermBasicProperties)
    (hBLe2 : RationalPlaceCrossTermBound) {𝒢 : Germ ℚ} {a X L R r c : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {f : ι → 𝒢.K} {f₀ g₀ : κ → 𝒢.K}
    {b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ 𝒢.K 𝒢.K} {ϑ : ℚ} {Λ : ℝ} {S : Finset Nat.Primes}
    (hsa : 𝒢.s ≤ a) (hLimitEq : a ≤ L) (hX : 2 ≤ X) (hA7 : 1 ≤ a) (hLBound : 𝒢.Admissible4 a X L 0)
    (hLBound2 : 𝒢.Admissible4 a X (L + 1 + endpointCutWeight a 1) 2) (hU : 𝒢.NonexceptionalSUnitValuationBound a X L f) (hGridBoundary : 𝒢.GridBoundary X L b)
    (hCardLe19 : ContactDerivationFrame f₀ g₀ b) (hSizePos2 : 0 < R) (w : Option Nat.Primes) (I : κ → ι) (γ : κ → 𝒢.K)
    (hGammaEq3 : ∀ x, logDerivPairing (f ∘ I) γ (b x) = logDerivPairing f₀ g₀ (b x)) (hStepError : ratioCombinationsInRange R f γ)
    (hγ : ∀ i, 𝒢.weightedSimplex X L (γ i) ∧ (placeNorm w (ϑ * 𝒢.z.val (γ i)) ≤ w.elim (Real.exp (-Λ)) fun _ => 1) ∧
      ∀ q ∉ S, |padicValRat (q : ℕ) (𝒢.z.val (f (I i)))| ≤ R)
    (e e' : Fin r ⊕ Fin c → ℚ)
    (hu : WittCoeffFiltrationBound2 w 1 (𝒢.z.val ∘ f) fun l => 𝒢.z.val ((∑ x, e x • b (.inl x)) (f l)))
    (hu' : WittCoeffFiltrationBound2 w 1 (𝒢.z.val ∘ f) fun l => 𝒢.z.val ((∑ x, e' x • b (.inl x)) (f l))) :
    placeNorm w (ϑ * 𝒢.z.val (logDerivPairing f₀ g₀ ⁅∑ x, e x • b (.inl x), ∑ x, e' x • b (.inl x)⁆)) ≤
      Real.exp (w.elim (-Λ + Real.log (2 * card κ))
        fun q => if q ∈ S then Real.log (q : ℕ) else 0) := by
  classical
  have hX1 : 1 ≤ X := by omega
  have habs : ∀ w t, placeNorm w t = RationalPlaces.stageFactor w t := fun w t => (hPL.1 w t).symm
  have hL2 : 𝒢.Admissible4 a X L 2 := locally_realizable_of_level_add_weight_le2 hLBound2 hLimitEq (by omega)
  have hBetaT2 : ∀ x j, 𝒢.weightedSimplex X L (b x (𝒢.T j)) := hGridBoundary.2
  have hfA : ∀ l, f l ∈ 𝒢.z.A := fun l => (hU.2 l).1.1
  have hfNeZero2 : ∀ l, 𝒢.z.val (f l) ≠ 0 := fun l => (hU.2 l).2
  have hfi : ∀ l, (f l)⁻¹ ∈ 𝒢.z.A := fun l => inv_mem_of_val_ne_zero (hfA l) (hfNeZero2 l)
  have hbf : ∀ x l, b x (f l) ∈ 𝒢.z.A := fun x l => (weighted_simplex_derivation hR hL2 (hU.2 l).1 (hBetaT2 x)).1
  set D := ∑ x, e x • b (.inl x) with hD
  set D' := ∑ x, e' x • b (.inl x) with hD'
  have hDSpan : ∀ e : Fin r ⊕ Fin c → ℚ,
      ∑ x, e x • b (.inl x) ∈ Submodule.span 𝒢.K (Set.range b) := fun e =>
    Submodule.sum_mem _ fun x _ => by
      rw [rat_smul_derivation_eq_cast]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hKerBound : ∀ e : Fin r ⊕ Fin c → ℚ, logDerivPairing f₀ g₀ (∑ x, e x • b (.inl x)) = 0 := fun e => by
    rw [log_deriv_pairing_sum]
    exact Finset.sum_eq_zero fun x _ => by rw [log_deriv_pairing_rat_smul, hCardLe19.kernel, mul_zero]
  have hEvalNeZero16 : logDerivPairing (f ∘ I) γ (b (.inr ())) ≠ 0 := by rw [hGammaEq3]; exact hCardLe19.ne_zero
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hEvalNeZero16
  have hGammaBound17 : ∀ i, γ i ∈ 𝒢.z.A := fun i => (hγ i).1.1
  have hv1 : 𝒢.z.val (γ i₁) ≠ 0 := val_ne_zero_of_weighted_simplex hR hLBound (hγ i₁).1 (left_ne_zero_of_mul hi₁)
  obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ (fun i => placeNorm w (𝒢.z.val (γ i)))
    ⟨i₁, Finset.mem_univ _⟩
  have hValPos2 : 0 < placeNorm w (𝒢.z.val (γ l)) :=
    (show 0 < placeNorm w (𝒢.z.val (γ i₁)) by rw [habs]; exact (RationalPlaces.stageFactor w).pos hv1).trans_le
      (hl i₁ (Finset.mem_univ _))
  have hEvalEq : 𝒢.z.val (γ l) ≠ 0 := fun h => by
    rw [h, habs, map_zero] at hValPos2
    exact lt_irrefl _ hValPos2
  have hCoordNe4 : γ l ≠ 0 := fun h => hEvalEq (by rw [h, val_zero2])
  have hInvMem12 : (γ l)⁻¹ ∈ 𝒢.z.A := inv_mem_of_val_ne_zero (hGammaBound17 l) hEvalEq
  set g' : κ → 𝒢.K := fun i => γ i / γ l with hg'
  have hGPrime5 : ∀ i, 𝒢.weightedSimplex X (L + 1 + endpointCutWeight a 1) (g' i) := fun i => by
    simp only [g', div_eq_mul_inv]
    exact weighted_simplex_mul3 hR hsa (by omega) hX hA7 (weighted_simplex_mono hX1 le_rfl (by omega) (hγ i).1)
      (weighted_simplex_inv hR hLBound (hγ l).1)
  have hgTwoA : ∀ i, g' i ∈ 𝒢.z.A := fun i => (hGPrime5 i).1
  have hBMem3 : ∀ x i, b x (g' i) ∈ 𝒢.z.A := fun x i =>
    (weighted_simplex_derivation hR hLBound2 (hGPrime5 i) fun j => weighted_simplex_mono hX1 le_rfl (by omega) (hBetaT2 x j)).1
  have hValDiv2 : ∀ i, 𝒢.z.val (g' i) = 𝒢.z.val (γ i) / 𝒢.z.val (γ l) := fun i => by
    simp only [g', div_eq_mul_inv]
    rw [mem_and_val_mul (hGammaBound17 i) hInvMem12, val_inv_of_mem (hGammaBound17 l) hInvMem12]
  have hKey : ∀ (e : Fin r ⊕ Fin c → ℚ) i, (∑ x, e x • b (.inl x)) (g' i) ∈ 𝒢.z.A := fun e i =>
    (val_linear_combination e (fun x => b (.inl x)) fun x => hBMem3 _ i).1
  have hDf : ∀ (e : Fin r ⊕ Fin c → ℚ) l, (∑ x, e x • b (.inl x)) (f l) ∈ 𝒢.z.A := fun e l =>
    (val_linear_combination e (fun x => b (.inl x)) fun x => hbf _ l).1
  have hSpan : ∀ d ∈ Submodule.span 𝒢.K (Set.range b), logDerivPairing (f ∘ I) γ d = logDerivPairing f₀ g₀ d :=
    fun d hd => log_deriv_pairing_eq_of_mem_span _ _ _ _ b hGammaEq3 hd
  have hKer : ∀ e : Fin r ⊕ Fin c → ℚ, logDerivPairing (f ∘ I) g' (∑ x, e x • b (.inl x)) = 0 := fun e => by
    rw [log_deriv_pairing_div_const, hSpan _ (hDSpan e), hKerBound, mul_zero]
  have hAux : logDerivPairing f₀ g₀ ⁅D, D'⁆ = γ l * logDifferentialPairing (f ∘ I) g' D D' := by
    rw [← hSubsetF 𝒢.K κ (f ∘ I) g' D D' (hKer _) (hKer _), log_deriv_pairing_div_const,
      hSpan _ (hCardLe19.spanBasis D (hDSpan _) D' (hDSpan _)), ← mul_assoc, mul_inv_cancel₀ hCoordNe4,
      one_mul]
  obtain ⟨hEvalLeft, hEvalRight⟩ := mem_and_val_log_deriv_two_form (f ∘ I) g' D D' (hKey _) (hKey _) (fun i => hDf _ _)
    (fun i => hDf _ _) (fun i => hfA _) (fun i => hfi _)
  have hPointwiseLe : ∀ i, placeNorm w (𝒢.z.val (g' i)) ≤ 1 := fun i => by
    rw [hValDiv2, habs, map_div₀, ← habs, ← habs]
    exact div_le_one_of_le₀ (hl i (Finset.mem_univ _)) hValPos2.le
  have hk : ∀ e : Fin r ⊕ Fin c → ℚ, ∑ i, 𝒢.z.val (g' i) *
      (𝒢.z.val ((∑ x, e x • b (.inl x)) (f (I i))) / 𝒢.z.val (f (I i))) = 0 := fun e => by
    have := val_log_deriv_pairing (f ∘ I) g' _ hgTwoA (fun i => hDf e _) (fun i => hfA _) (fun i => hfi _)
    rw [hKer, val_zero2] at this
    exact this.symm
  have hSqrtPos : ∀ n : κ → ℤ,
      𝒢.z.val (∑ i, (n i : 𝒢.K) * g' i) = ∑ i, (n i : ℚ) * 𝒢.z.val (g' i) := fun n => by
    rw [(sum_mem_and_val_sum6 Finset.univ fun i => (mem_and_val_int_mul (n i) (hgTwoA i)).1).2]
    exact Finset.sum_congr rfl fun i _ => (mem_and_val_int_mul (n i) (hgTwoA i)).2
  have hExponentBound7 : ∀ (n : κ → ℤ) (e : Fin r ⊕ Fin c → ℚ),
      𝒢.z.val ((∑ x, e x • b (.inl x)) (∑ i, (n i : 𝒢.K) * g' i)) =
      ∑ i, (n i : ℚ) * 𝒢.z.val ((∑ x, e x • b (.inl x)) (g' i)) := fun n e => by
    rw [map_sum]
    simp only [derivation_int_mul]
    rw [(sum_mem_and_val_sum6 Finset.univ fun i => (mem_and_val_int_mul (n i) (hKey e i)).1).2]
    exact Finset.sum_congr rfl fun i _ => (mem_and_val_int_mul (n i) (hKey e i)).2
  have hRelationCases : ∀ n : κ → ℤ, (∀ i, |n i| ≤ R) →
      (∑ i, (n i : ℚ) * 𝒢.z.val (D (g' i)) = 0 ∧ ∑ i, (n i : ℚ) * 𝒢.z.val (D' (g' i)) = 0) ∨
        ∃ l', (𝒢.z.val ∘ f) l' = ∑ i, (n i : ℚ) * 𝒢.z.val (g' i) ∧
          𝒢.z.val (D (f l')) = ∑ i, (n i : ℚ) * 𝒢.z.val (D (g' i)) ∧
          𝒢.z.val (D' (f l')) = ∑ i, (n i : ℚ) * 𝒢.z.val (D' (g' i)) := fun n hn => by
    rcases hStepError l n hn with h0 | ⟨l', hl'⟩
    · have hAtZero : ∑ i, (n i : 𝒢.K) * g' i = 0 := h0
      left
      refine ⟨?_, ?_⟩
      · rw [← hExponentBound7 n e, hAtZero, map_zero, val_zero2]
      · rw [← hExponentBound7 n e', hAtZero, map_zero, val_zero2]
    · have hListAll : f l' = ∑ i, (n i : 𝒢.K) * g' i := hl'
      right
      exact ⟨l', by simp only [Function.comp_apply]; rw [hListAll, hSqrtPos], by rw [hListAll, hExponentBound7],
        by rw [hListAll, hExponentBound7]⟩
  have hbSq := hBLe2 ι κ w R (𝒢.z.val ∘ f) _ _ I (fun i => 𝒢.z.val (g' i))
    (fun i => 𝒢.z.val (D (g' i))) (fun i => 𝒢.z.val (D' (g' i))) hSizePos2 hfNeZero2 hu hu' hPointwiseLe
    (hk e) (hk e') hRelationCases
  rw [hAux, mem_and_val_mul (hGammaBound17 l) hEvalLeft, hEvalRight, ← mul_assoc, habs, map_mul, ← habs, ← habs]
  have h1 := (hγ l).2.1
  have hn1 : 0 ≤ placeNorm w (ϑ * 𝒢.z.val (γ l)) := by rw [habs]; exact (RationalPlaces.stageFactor w).nonneg _
  have hn2 : 0 ≤ placeNorm w (∑ i,
      (𝒢.z.val (D' (g' i)) * (𝒢.z.val (D ((f ∘ I) i)) / 𝒢.z.val ((f ∘ I) i)) -
      𝒢.z.val (D (g' i)) * (𝒢.z.val (D' ((f ∘ I) i)) / 𝒢.z.val ((f ∘ I) i)))) := by
    rw [habs]; exact (RationalPlaces.stageFactor w).nonneg _
  cases w with
  | none =>
    have hKappaPos : (0 : ℝ) < 2 * card κ := by
      have : 0 < card κ := Fintype.card_pos_iff.mpr ⟨l⟩
      positivity
    refine (mul_le_mul h1 hbSq hn2 (Real.exp_pos _).le).trans (le_of_eq ?_)
    simp only [Option.elim]
    rw [Real.exp_add, Real.exp_log hKappaPos]
  | some q =>
    refine (mul_le_mul h1 hbSq hn2 zero_le_one).trans ?_
    have hqLower : (1 : ℝ) ≤ ((q : ℕ) : ℝ) := by exact_mod_cast q.2.one_lt.le
    simp only [Option.elim, one_mul]
    by_cases hq2 : q ∈ S
    · simp only [hq2, ite_true, Real.exp_log (show (0 : ℝ) < ((q : ℕ) : ℝ) by positivity)]
      split_ifs
      · exact hqLower
      · exact le_rfl
    · simp only [hq2, ite_false, Real.exp_zero]
      split_ifs with hc
      · exact le_rfl
      · exact absurd (fun i => (hγ i).2.2 q hq2) hc

private lemma contact_approximation_exponent_le (a r c k : ℕ) (Λ T : ℝ) (hk : k ≤ a) (hkPos : 0 < k)
    (hrc : r + c + 1 ≤ a) :
    ((c : ℝ) / 2 + 1) * Λ - c / 2 * T - 9 * ((a : ℝ) + 1) ^ 2 ≤
      Λ + (-((c : ℝ) / 2 * (-Λ + Real.log (2 * (k : ℝ)) + T)) - (c : ℝ) ^ 2) -
        4 * ((r + c + 1 + 1 : ℕ) : ℝ) ^ 2 := by
  have hk' : (k : ℝ) ≤ a := by exact_mod_cast hk
  have hrcCast : (r : ℝ) + c + 1 ≤ a := by exact_mod_cast hrc
  have hkp : (0 : ℝ) < k := by exact_mod_cast hkPos
  have hlog : Real.log (2 * k) ≤ 2 * k :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have e1 : (c : ℝ) / 2 * Real.log (2 * k) ≤ c * a :=
    calc (c : ℝ) / 2 * Real.log (2 * k)
        ≤ c / 2 * (2 * k) := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = c * k := by ring
      _ ≤ c * a := mul_le_mul_of_nonneg_left hk' hc0
  have e2 : (c : ℝ) * a ≤ (a + 1) ^ 2 := by nlinarith
  have e3 : (c : ℝ) ^ 2 ≤ (a + 1) ^ 2 := by nlinarith
  have hEstimate12 : ((r : ℝ) + c + 1 + 1) ^ 2 ≤ (a + 1) ^ 2 := by nlinarith
  push_cast
  nlinarith [e1, e2, e3, hEstimate12]

end ContactApproximationReduction

open ContactApproximationReduction in
theorem assemble_bracket_volume_estimate : ContactApproximationReduction := by
  intro hSubsetF hPL hG0 hLeG hR hPairNondeg hBLe2 𝒢 a X L R r c ι κ _ _ f f₀ g₀ b ϑ Λ S hRInput hU hU₀ hg₀ hGridBoundary
    hIndepAux2 hCardLe19 hTheta13 hSizePos2 hMinimal hGroundFamily
  classical
  obtain ⟨hsa, hLimitEq, hX, -⟩ := id hRInput
  have hTopPos : logDerivPairing f₀ g₀ (b (.inr ())) ≠ 0 := hCardLe19.ne_zero
  obtain ⟨i₀, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hTopPos
  have hκ : card κ ≤ a := hU₀.1
  have hKappaPos2 : 0 < card κ := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hA7 : 1 ≤ a := by omega
  have hc1 : 1000 ≤ endpointCutWeight a 1 := by simp only [endpointCutWeight, pow_one]; omega
  have hcBound3 : endpointCutWeight a 2 = endpointCutWeight a 1 * endpointCutWeight a 1 := by simp [endpointCutWeight]; ring
  have hcFour : endpointCutWeight a 4 = endpointCutWeight a 1 * endpointCutWeight a 1 * (endpointCutWeight a 1 * endpointCutWeight a 1) := by simp [endpointCutWeight]; ring
  have hc0 : endpointCutWeight a 0 = 1 := endpoint_cut_weight_zero a
  have hRAux : ∀ M k, a ≤ M → M + endpointCutWeight a k ≤ L + endpointCutWeight a 4 → 𝒢.Admissible4 a X M k := fun M k ha hle =>
    locally_realizable_of_level_add_weight_le2 hRInput ha hle
  have hPowLe : endpointCutWeight a 1 * endpointCutWeight a 1 * 4 ≤ endpointCutWeight a 1 * endpointCutWeight a 1 * (endpointCutWeight a 1 * endpointCutWeight a 1) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  have hWeightLeSquare : endpointCutWeight a 1 ≤ endpointCutWeight a 1 * endpointCutWeight a 1 := Nat.le_mul_of_pos_left _ (by omega)
  set N := L + endpointCutWeight a 2 + 4 * endpointCutWeight a 1 with hN
  have hN2 : 𝒢.Admissible4 a X N 2 := hRAux N 2 (by omega) (by rw [hN, hcBound3, hcFour]; nlinarith)
  have hNCast : 𝒢.Admissible4 a X (N + endpointCutWeight a 2) 0 :=
    hRAux _ 0 (by omega) (by rw [hN, hc0, hcBound3, hcFour]; nlinarith)
  have hNBound : 𝒢.Admissible4 a X N 0 := hRAux _ 0 (by omega) (by rw [hN, hc0, hcBound3, hcFour]; nlinarith)
  have hL2 : 𝒢.Admissible4 a X L 2 := hRAux L 2 hLimitEq (by rw [hcBound3, hcFour]; nlinarith)
  have hLBound : 𝒢.Admissible4 a X L 0 := hRAux L 0 hLimitEq (by rw [hc0, hcFour]; nlinarith)
  have hLBound2 : 𝒢.Admissible4 a X (L + 1 + endpointCutWeight a 1) 2 := hRAux _ 2 (by omega) (by rw [hcBound3, hcFour]; nlinarith)
  have hBetaT2 : ∀ x j, 𝒢.weightedSimplex X L (b x (𝒢.T j)) := hGridBoundary.2
  have hbf : ∀ x l, b x (f l) ∈ 𝒢.z.A := fun x l => (weighted_simplex_derivation hR hL2 (hU.2 l).1 (hBetaT2 x)).1
  have hSimplexF : ∀ i, 𝒢.weightedSimplex X L (f₀ i) := fun i => (hU₀.2 i).1
  have hcard : r + c + 1 ≤ a := by
    have := hIndepAux2.fintype_card_le_finrank
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_unit] at this
    exact this.trans hU.1
  set x : ι → ℚ := 𝒢.z.val ∘ f with hx
  set V := 𝒢.importedIteratedJumpAckermannBound (b ∘ .inl ∘ .inl) f with hV
  set W := 𝒢.importedIteratedJumpAckermannBound (b ∘ .inl ∘ .inr) f with hW
  set U₁ := 𝒢.importedIteratedJumpAckermannBound (b ∘ .inr) f with hU₁
  have hrows : 𝒢.importedIteratedJumpAckermannBound b f = fromRows (fromRows V W) U₁ := by
    ext ((j | j) | j) l <;> rfl
  have htarget : 𝒢.importedIteratedJumpAckermannBound (Sum.elim (b ∘ .inl ∘ .inr) (b ∘ .inr)) f = fromRows W U₁ := by
    ext (j | j) l <;> rfl
  have hCoeff9 : 𝒢.weightedSimplex X N (logDerivPairing f₀ g₀ (b (.inr ()))) :=
    germ_bound_log_deriv_pairing hR hsa hLimitEq hX hA7 hκ hL2 hSimplexF hg₀ (hBetaT2 _)
  have hThetaMulNeZero : ϑ * 𝒢.z.val (logDerivPairing f₀ g₀ (b (.inr ()))) ≠ 0 :=
    mul_ne_zero hTheta13 (val_ne_zero_of_weighted_simplex hR hNBound hCoeff9 hTopPos)
  have hMatrixAux5 : DeterminantDecayBound x (fromRows V W) U₁ Λ := by
    refine projective_level_of_single_row_bound hPL x _ U₁ _ Λ hThetaMulNeZero ?_
    have hθ : (fun x => ϑ * 𝒢.z.val (logDerivPairing f₀ g₀ (b x))) =
        Sum.elim (0 : Fin r ⊕ Fin c → ℚ) fun _ => ϑ * 𝒢.z.val (logDerivPairing f₀ g₀ (b (.inr ()))) := by
      funext y
      rcases y with y | y
      · simp [hCardLe19.kernel, val_zero2]
      · rfl
    rw [← hrows, ← hθ]
    exact hMinimal
  obtain ⟨SquareMatrix, htBound⟩ : ∃ SquareMatrix : Matrix (Fin c) (Fin c) 𝒢.K,
      SquareMatrix = Matrix.of fun i j => logDerivPairing f₀ g₀ ⁅b (.inl (.inr i)), b (.inl (.inr j))⁆ := ⟨_, rfl⟩
  have hSimplexPair : ∀ i j, 𝒢.weightedSimplex X N (SquareMatrix i j) := fun i j => by
    rw [htBound, of_apply, hSubsetF 𝒢.K κ f₀ g₀ _ _ (hCardLe19.kernel _) (hCardLe19.kernel _)]
    exact germ_bound_log_deriv_two_form hR hsa hLimitEq hX hA7 hκ hL2 hSimplexF hg₀ (hBetaT2 _) (hBetaT2 _)
  have hPairMem5 : ∀ i j, SquareMatrix i j ∈ 𝒢.z.A := fun i j => (hSimplexPair i j).1
  have hDetReal := ((hPairNondeg ℚ 𝒢 a X N hN2).2.1 (Fin c) SquareMatrix (by simp only [Fintype.card_fin]; omega) hSimplexPair).1
  have hDetValNe : 𝒢.z.val SquareMatrix.det ≠ 0 := val_ne_zero_of_weighted_simplex hR hNCast hDetReal (by rw [htBound]; exact hCardLe19.det_ne_zero2)
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin c) (Fin c) ℚ, B = Matrix.of fun i j => ϑ * 𝒢.z.val (SquareMatrix i j) :=
    ⟨_, rfl⟩
  have hDetB2 : B.det ≠ 0 := by
    have : B = ϑ • SquareMatrix.map 𝒢.z.val := by ext i j; simp [hB]
    rw [this, det_smul, ← val_det_of_mem SquareMatrix hPairMem5]
    exact mul_ne_zero (pow_ne_zero _ hTheta13) hDetValNe
  have thetaLevel : ∀ (hAdmissible4 : Fin r → ℚ) (y : Fin c → ℚ),
      hAdmissible4 ᵥ* V + y ᵥ* W = fun l => 𝒢.z.val ((∑ x, Sum.elim hAdmissible4 y x • b (.inl x)) (f l)) := by
    intro hAdmissible4 y
    funext l
    rw [(val_linear_combination (Sum.elim hAdmissible4 y) (fun x => b (.inl x)) fun x => hbf _ l).2]
    simp [hV, hW, Germ.importedIteratedJumpAckermannBound, vecMul, dotProduct, Fintype.sum_sum_type]
  have hBEq3 : ∀ (hAdmissible4 xPrime : Fin r → ℚ) (y y' : Fin c → ℚ), y ⬝ᵥ B *ᵥ y' =
      ϑ * 𝒢.z.val (logDerivPairing f₀ g₀
        ⁅∑ x, Sum.elim hAdmissible4 y x • b (.inl x), ∑ x, Sum.elim xPrime y' x • b (.inl x)⁆) := by
    intro hAdmissible4 xPrime y y'
    have h1 : ∀ i, (∑ j, (y i : 𝒢.K) * ((y' j : 𝒢.K) * SquareMatrix i j)) ∈ 𝒢.z.A ∧
        𝒢.z.val (∑ j, (y i : 𝒢.K) * ((y' j : 𝒢.K) * SquareMatrix i j)) =
          ∑ j, y i * (y' j * 𝒢.z.val (SquareMatrix i j)) := fun i => by
      obtain ⟨hm, hWitness⟩ := sum_mem_and_val_sum6 Finset.univ fun j =>
        (mem_and_val_rat_mul (y i) (mem_and_val_rat_mul (y' j) (hPairMem5 i j)).1).1
      refine ⟨hm, hWitness.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
      rw [(mem_and_val_rat_mul _ (mem_and_val_rat_mul (y' j) (hPairMem5 i j)).1).2,
        (mem_and_val_rat_mul _ (hPairMem5 i j)).2]
    have hM : ∀ i j, SquareMatrix i j = logDerivPairing f₀ g₀ ⁅b (.inl (.inr i)), b (.inl (.inr j))⁆ := fun i j => by
      rw [htBound, of_apply]
    rw [log_deriv_pairing_lie_sum_block f₀ g₀ b hCardLe19.radical]
    simp only [← hM]
    rw [(sum_mem_and_val_sum6 Finset.univ fun i => (h1 i).1).2, Finset.sum_congr rfl fun i _ => (h1 i).2, hB]
    simp only [dotProduct, mulVec, of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  set adjugateTracePairing : Option Nat.Primes → ℝ := fun w =>
    w.elim (-Λ + Real.log (2 * card κ)) fun q => if q ∈ S then Real.log (q : ℕ) else 0 with optionExtension
  have hSupportFinite2 : (Function.support (adjugateTracePairing ∘ some)).Finite :=
    S.finite_toSet.subset fun q hq => by
      by_contra h
      have h' : q ∉ S := by simpa using h
      exact hq (by simp [optionExtension, h'])
  have hbFinite : (Function.support adjugateTracePairing).Finite := by
    refine ((hSupportFinite2.image some).union (Set.finite_singleton none)).subset fun w hw => ?_
    cases w with
    | none => right; rfl
    | some q => left; exact ⟨q, hw, rfl⟩
  have hSumZero7 : ∑ᶠ w, adjugateTracePairing w = -Λ + Real.log (2 * card κ) + ∑ q ∈ S, Real.log (q : ℕ) := by
    rw [finsum_option hSupportFinite2, finsum_eq_sum_of_support_subset _ (s := S) fun q hq => by
      by_contra h
      have h' : q ∉ S := by simpa using h
      exact hq (by simp [optionExtension, h'])]
    simp only [optionExtension, Option.elim]
    congr 1
    exact Finset.sum_congr rfl fun q hq => by simp [hq]
  have hbound : ∀ w (hAdmissible4 xPrime : Fin r → ℚ) (y y' : Fin c → ℚ), WittCoeffFiltrationBound2 w 1 x (hAdmissible4 ᵥ* V + y ᵥ* W) →
      WittCoeffFiltrationBound2 w 1 x (xPrime ᵥ* V + y' ᵥ* W) → placeNorm w (y ⬝ᵥ B *ᵥ y') ≤ Real.exp (adjugateTracePairing w) := by
    intro w hAdmissible4 xPrime y y' hu hu'
    obtain ⟨I, γ, hGammaEq3, hStepError, hγ⟩ := hGroundFamily w
    rw [thetaLevel] at hu hu'
    rw [hBEq3 hAdmissible4 xPrime y y']
    exact place_norm_bracket_pairing_le_exp hSubsetF hPL hR hBLe2 hsa hLimitEq hX hA7 hLBound hLBound2 hU hGridBoundary hCardLe19 hSizePos2 w I γ hGammaEq3 hStepError hγ _ _
      hu hu'
  have hComparison25 := hLeG ι (Fin r) (Fin c) x V W B adjugateTracePairing hDetB2 hbFinite hbound
  have hAdd2 := hG0 ι (Fin r) (Fin c) Unit x V W U₁ Λ _ (fun l => (hU.2 l).2)
    (by rw [← hrows]; exact hIndepAux2) hMatrixAux5 hComparison25
  rw [htarget]
  refine matrix_bound_antitone4 hAdd2 ?_
  rw [hSumZero7]
  simp only [Fintype.card_fin, Fintype.card_unit]
  exact contact_approximation_exponent_le a r c (card κ) Λ _ hκ hKappaPos2 hcard

end ArithmeticCore.V.AtlasAssembly
