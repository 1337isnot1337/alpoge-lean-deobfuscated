/- Reading edition
Restricts derivations to integer scalars, identifies trivial scalar extension of Laurent
subalgebras, and compares valuations of small constants, then combines these with prior
inputs to prove the height lower bound statement.
-/

import P.GeometricBounds.H.HyperellipticHeightSharpnessAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

namespace HyperellipticEvaluationHeightBound

theorem derivative_const_add_single_one2 {F : Type} [Field F] (a : F) :
    LaurentSeries.derivative F (algebraMap F F⸨X⸩ a + HahnSeries.single 1 1) = 1 := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, algebraMap_eq_single_zero]
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_one, Nat.cast_one,
    Ring.choose_one_right]
  rcases eq_or_ne n 0 with rfl | h0
  · simp
  · rcases eq_or_ne n (-1) with rfl | h1
    · simp
    · have h2 : n + 1 ≠ 0 := by omega
      have h3 : n + 1 ≠ 1 := by omega
      simp [h0, h2, h3]

def restrictDerivationToInt2 {F L M : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup M] [Module L M]
    [Module F M] (deriv8 : Derivation F L M) : Derivation ℤ L M where
  toFun := deriv8
  map_add' := deriv8.map_add
  map_smul' n x := by
    simp only [RingHom.id_apply]
    have h1 := int_smul_eq_zsmul (inferInstance : Module ℤ M) n (deriv8 x)
    exact (map_zsmul deriv8 n x).trans h1.symm
  map_one_eq_zero' := deriv8.map_one_eq_zero
  leibniz' := deriv8.leibniz

theorem intDerivation_apply {F L M : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup M] [Module L M]
    [Module F M] (deriv8 : Derivation F L M) (f : L) :
    restrictDerivationToInt2 deriv8 f = deriv8 f := rfl

theorem extendScalars_self_eq {F : Type} [Field F] (A : Subalgebra F F⸨X⸩) :
    ArithmeticCore.MilnorWood2.extend2 A F = A := by
  have : (fun y : F⸨X⸩ => y.map (algebraMap F F)) = id := by
    funext y; ext n; simp
  simp only [ArithmeticCore.MilnorWood2.extend2, this, Set.image_id]
  exact Algebra.adjoin_eq _

theorem valuation_algebra_map_lt_one {F : Type} [Field F] (w : AbsoluteValue F ℝ) (O : ValuationSubring F⸨X⸩)
    (hO : ∀ c, algebraMap F F⸨X⸩ c ∈ O ↔ w c ≤ 1) (a : F) (ha : w a < 1) :
    O.valuation (algebraMap F F⸨X⸩ a) < 1 := by
  refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 ((hO a).2 ha.le)) fun h1 => ?_
  have ha0 : a ≠ 0 := by rintro rfl; simp at h1
  have hinv : algebraMap F F⸨X⸩ a⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, map_inv₀, h1, inv_one]
  have h2 := (hO _).1 hinv
  rw [map_inv₀, inv_le_one₀ (w.pos ha0)] at h2
  linarith

end HyperellipticEvaluationHeightBound

theorem height_below_holds : HeightLowerBoundFromLocalInputs := by
  intro GridEstimates kerFixedField periodPoints gen red hPowSubSmul hAuxLemma specialized_log_height_comparison_holds sum F _ _ e R G N a b p hN hR hValuationEq hb hab hp hHolLog
  set G' := G.map (Int.castRingHom F) with hG'
  obtain ⟨K, _, _, x, y, hKer⟩ := kerFixedField F G'
  have hGProp : IsSplitEvenHyperellipticPolynomial (e + 1) G' := hValuationEq F (by exact_mod_cast hN)
  have hgen : HasRiemannRochGenus F K (e + 1) := gen F K (e + 1) G' x y hGProp hKer
  have hb2 : b ^ 2 = G'.eval a := by
    rw [hab, Polynomial.aeval_def, hG', Polynomial.eval_map, algebraMap_int_eq]
  obtain ⟨j, hj⟩ := periodPoints F K G' x y hGProp.1 hGProp.2.1 (by rw [hGProp.2.2.1]; omega) hKer a b hb hb2
  have ht : ∃ t, (j t).order = 1 := ⟨x - algebraMap F K a, by
    rw [map_sub, hj.1, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  obtain ⟨hpc, hGrid⟩ := GridEstimates.scheme_geometric_inputs F K (e + 1) j (Nat.succ_pos e) hgen ht
  refine ⟨regularOff2 j, hpc,
    fun w hw hws => hGrid w hws (red F K (e + 1) G N x y w hValuationEq hw hKer), fun h hle => ?_⟩
  rw [HyperellipticEvaluationHeightBound.extendScalars_self_eq] at hle
  have hjMem : ∀ f : K, j f ∈ Subfield.closure (regularOff2 j : Set F⸨X⸩) := by
    intro f
    obtain ⟨c, hc0, hc, hcf⟩ := (GridEstimates.order_nonpos_and_gap_encard_eq F K (e + 1) j hgen ht).2.2 f
    have h1 : j c ∈ regularOff2 j := Algebra.subset_adjoin ⟨c, hc, rfl⟩
    have h2 : j (c * f) ∈ regularOff2 j := Algebra.subset_adjoin ⟨c * f, hcf, rfl⟩
    have hjc : j c ≠ 0 := (map_ne_zero j).mpr hc0
    have : j f = j (c * f) / j c := by rw [map_mul]; field_simp
    rw [this]
    exact Subfield.div_mem _ (Subfield.subset_closure h2) (Subfield.subset_closure h1)
  have hClosureLe : Subfield.closure {j x, j y} ≤ Subfield.closure (regularOff2 j : Set F⸨X⸩) := by
    rw [Subfield.closure_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    exacts [hjMem x, hjMem y]
  obtain ⟨deriv8, hD0⟩ := hPowSubSmul F
  have hHeightOne : HyperellipticEvaluationHeightBound.restrictDerivationToInt2 deriv8 (j x) = 1 := by
    rw [HyperellipticEvaluationHeightBound.intDerivation_apply, hD0, hj.1, HyperellipticEvaluationHeightBound.derivative_const_add_single_one2]
  have hY : j y ≠ 0 := by
    intro h0
    have := hj.2.2.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact hb this.symm
  have hCurveEq : j y ^ 2 = G.eval₂ (Int.castRingHom F⸨X⸩) (j x) := by
    rw [← map_pow, hKer.2.1, ← Polynomial.aeval_algHom_apply, hG', Polynomial.aeval_def,
      Polynomial.eval₂_map]
    congr 1
    exact RingHom.ext_int _ _
  have hQuotient : ∀ q : F[X], q.natDegree + 1 ≤ e + 1 →
      IsPluriform2 1 (regularOff2 j) (j (aeval x q / y)) ∧
        (j (aeval x q / y)).coeff 0 = q.eval a / b :=
    fun q hq => hAuxLemma F K (e + 1) G' q x y a b j hGProp hKer hgen hj hq
  let η : InfinitePlace F → F⸨X⸩ := fun v => j (aeval x (p v) / y)
  let placePoly : FinitePlace F → F[X] := fun v => if v a < 1 then C (R : F) else C (R : F) * X ^ e
  let θ : FinitePlace F → F⸨X⸩ := fun v => j (aeval x (placePoly v) / y)
  have hDegLe : ∀ v, (placePoly v).natDegree + 1 ≤ e + 1 := by
    intro v
    simp only [placePoly]
    split_ifs
    · simp
    · have := Polynomial.natDegree_C_mul_X_pow_le (R : F) e
      omega
  have hCoeffZero : ∀ v, (θ v).coeff 0 = R * (if v a < 1 then 1 else a ^ e) / b := by
    intro v
    rw [(hQuotient _ (hDegLe v)).2]
    simp only [placePoly]
    split_ifs <;> simp
  have hη : ∀ v, IsPluriform2 1 (regularOff2 j) (η v) ∧ (η v).coeff 0 ≠ 0 ∧
      ∀ σ, InfinitePlace.mk σ = v → HasUnitMass2 1 (regularOff2 j) (η v) σ := by
    intro v
    obtain ⟨hpv, hPairingNe, hm⟩ := hp v
    have hq : (p v).natDegree + 1 ≤ e + 1 := by omega
    obtain ⟨h1, h2⟩ := hQuotient _ hq
    refine ⟨h1, by rw [h2]; exact div_ne_zero hPairingNe hb, fun σ hσ => ?_⟩
    apply specialized_log_height_comparison_holds F K (e + 1) G' (p v) x y a b j hGProp hKer hgen hj hq σ
    rw [hG', Polynomial.map_map, RingHom.ext_int (σ.comp (Int.castRingHom F)) (Int.castRingHom ℂ)]
    exact hm σ hσ
  have hθ : ∀ v : FinitePlace F, IsPluriform2 1 (regularOff2 j) (θ v) ∧ (θ v).coeff 0 ≠ 0 ∧
      IsIntegralForm2 1 (regularOff2 j) (θ v) v.1 := by
    intro v
    refine ⟨(hQuotient _ (hDegLe v)).1, ?_, fun O hO => ?_⟩
    · rw [hCoeffZero]
      have hR' : (R : F) ≠ 0 := by exact_mod_cast hR
      split_ifs with hWitness
      · simpa using div_ne_zero hR' hb
      · have ha : a ≠ 0 := by
          rintro rfl
          exact hWitness (by simp)
        exact div_ne_zero (mul_ne_zero hR' (pow_ne_zero _ ha)) hb
    · obtain ⟨holLog, hLogSpec⟩ := hHolLog F⸨X⸩ (HyperellipticEvaluationHeightBound.restrictDerivationToInt2 deriv8) O (j x) (j y) hY hCurveEq
      simp only [pow_one]
      by_cases hWitness : v a < 1
      · obtain ⟨u, hu, huSpec12⟩ := hLogSpec (HyperellipticEvaluationHeightBound.valuation_algebra_map_lt_one v.1 O hO a hWitness)
        refine ⟨u, hClosureLe hu, ?_⟩
        rw [hHeightOne, mul_one, HyperellipticEvaluationHeightBound.intDerivation_apply, hD0] at huSpec12
        convert huSpec12 using 2
        simp [θ, placePoly, hWitness]
      · obtain ⟨u, hu, huSpec12⟩ := holLog
        refine ⟨u, hClosureLe hu, ?_⟩
        rw [hHeightOne, mul_one, HyperellipticEvaluationHeightBound.intDerivation_apply, hD0] at huSpec12
        convert huSpec12 using 2
        simp [θ, placePoly, hWitness]
  obtain ⟨hfin, hsum⟩ := sum F a b e R (fun v => (θ v).coeff 0) hb hR hCoeffZero
  have key := hle η θ hη hθ hfin
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((η v).coeff 0)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v ((p v).eval a)) - Real.log (v b)) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have hq : (p v).natDegree + 1 ≤ e + 1 := by have := (hp v).1; omega
    rw [(hQuotient _ hq).2, map_div₀, Real.log_div (InfinitePlace.pos_iff.2 (hp v).2.1).ne'
      (InfinitePlace.pos_iff.2 hb).ne']
  have e2 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v ((p v).eval a)) - e * log⁺ (v a)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v ((p v).eval a)) - Real.log (v b)) +
        ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v b) - e * log⁺ (v a)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e2]
  rw [e1] at key
  linarith

end ArithmeticCore.MilnorWood2.Algebra3
