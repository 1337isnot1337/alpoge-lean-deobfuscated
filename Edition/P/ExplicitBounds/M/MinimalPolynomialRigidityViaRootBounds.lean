/- Reading edition
Combines root factorization, interpolation and arithmetic estimates to establish a
rigidity statement for minimal polynomial coefficients under growth assumptions.
-/

import P.Vojta.R.RootVariationAndRigidityEstimates
import P.Vojta.G.GrowthIterationAndJumpClosurePart2

section

noncomputable section
namespace ArithBounds.CountingFieldsBounds2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity
namespace Interpolation
open ArithmeticCore.V.ArithmeticRigidity.Interpolation
open ArithmeticCore.V.Vojta

namespace MinimalPolynomialGrowthRigidity

theorem aeval_comp_ring_hom2 {σ A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (e : σ → A)
    (f : MvPolynomial σ ℤ) : MvPolynomial.aeval (φ ∘ e) f = φ (MvPolynomial.aeval e f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem segmentPoint_comp_ringHom {σ A A' : Type} [Fintype σ] [CommRing A] [CommRing A']
    (φ : A →+* A') (e v : σ → A)
    (f : MvPolynomial σ ℤ) : segmentPoint (φ ∘ e) (φ ∘ v) f = φ (segmentPoint e v f) := by
  simp only [segmentPoint, map_sum, map_mul, aeval_comp_ring_hom2, Function.comp_apply]

theorem segment_point_X {σ A : Type} [Fintype σ] [DecidableEq σ] [CommRing A] (e v : σ → A) (j : σ) :
    segmentPoint e v (MvPolynomial.X j) = v j := by
  unfold segmentPoint
  rw [Finset.sum_eq_single j]
  · simp [MvPolynomial.pderiv_X]
  · intro i _ hi
    simp [MvPolynomial.pderiv_X, Pi.single_apply, Ne.symm hi]
  · simp

theorem segmentPoint_finset_sum {σ ι A : Type} [Fintype σ] [CommRing A] (e v : σ → A) (s : Finset ι)
    (f : ι → MvPolynomial σ ℤ) : segmentPoint e v (∑ i ∈ s, f i) = ∑ i ∈ s, segmentPoint e v (f i) := by
  simp only [segmentPoint, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem padic_bound_of_dvd {σ : Type} [Fintype σ] {M M' : ℕ} {e v : σ → ℚ} {f : MvPolynomial σ ℤ}
    (h : PadicDirectionalDerivativeBound M e v f) (hM : M' ∣ M) : PadicDirectionalDerivativeBound M' e v f := by
  intro q hq
  have h₁ := h q hq
  have hn : 0 ≤ padicNorm q (MvPolynomial.aeval e f) := padicNorm.nonneg _
  have hq₁ : (1 : ℚ) ≤ q := by exact_mod_cast hq.one_lt.le
  by_cases hc : q ∣ M' ∨ padicNorm q (MvPolynomial.aeval e f) = 1
  · have hc' : q ∣ M ∨ padicNorm q (MvPolynomial.aeval e f) = 1 := hc.imp_left fun h' => h'.trans hM
    rw [if_pos hc]
    rwa [if_pos hc'] at h₁
  · rw [if_neg hc]
    split_ifs at h₁ <;> (try simp only [Nat.cast_one, mul_one] at h₁) <;> nlinarith

theorem lift_shifted_factorial_bounds {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    G (g + 2) ≤ G' g ∧ (G (g + 2)).factorial * G (g + 2) ^ G (g + 2) < G' g := by
  have h := hG.1
  have h₁ : G (g + 2) ≤ G^[2] g := h.apply_le_of_bound (i := 1) (show g + 2 ≤ G^[1] g from h.add_two_le_apply g)
  have h₂ : (G (g + 2)).factorial * G (g + 2) ^ G (g + 2) ≤ G^[4] g :=
    h.mul_le_iterate_succ (h.factorial_le_iterate_succ2 h₁) (h.pow_le_iterate_succ2 h₁ h₁)
  have h₃ : G^[4] g < G^[4 + 1] g := by
    have := h.lowerTail (G^[4] g)
    rwa [← Function.iterate_succ_apply' G 4 g] at this
  have h₄ := hG.le (Nat.succ_le_of_lt h₃) (by norm_num)
  exact ⟨hG.le h₁ (by norm_num), by omega⟩

theorem exists_root_of_prod_eval_eq_zero {d : ℕ} {K : Type} [Field K] (c : Fin d → K) (x : K)
    (h : (∏ a, (Polynomial.X - Polynomial.C (c a))).eval x = 0) : ∃ a, c a = x := by
  rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at h
  obtain ⟨a, -, ha⟩ := h
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at ha
  exact ⟨a, ha.symm⟩

theorem prod_linear_eval_root_eq_zero {d : ℕ} {K : Type} [Field K] (c : Fin d → K) (a : Fin d) :
    (∏ b, (Polynomial.X - Polynomial.C (c b))).eval (c a) = 0 := by
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)

theorem map_aeval_rat {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
    (τ : K →+* L) (x : K)
    (R : Polynomial ℚ) : τ (Polynomial.aeval x R) = Polynomial.aeval (τ x) R := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  congr 1
  exact Subsingleton.elim _ _

theorem complex_norm_ratCast (q : ℚ) : ‖(q : ℂ)‖ = |(q : ℝ)| := by
  rw [← Complex.ofReal_ratCast, Complex.norm_real, Real.norm_eq_abs]

theorem rootCoeffVariation_zero {d : ℕ} {A : Type} [CommRing A] (z : Fin d → A) : Interpolation.coefficientVariation z 0 = 0 := by
  funext i
  simp [Interpolation.coefficientVariation]

end MinimalPolynomialGrowthRigidity

open MinimalPolynomialGrowthRigidity in
theorem minpoly_rigidity_of_growth : Interpolation.MinimalPolynomialGrowthRigidity := by
  intro hAddLaws hPairModel hAux2 hSplitField G G' hG liouville_lower hInterp g n m π z hn hz
  set P := minpoly ℚ (z 0) with hP
  set d := P.natDegree with hd
  intro v hv
  set B := G (g + 2) with hB
  obtain ⟨hLowerBound, hStrictBound⟩ := lift_shifted_factorial_bounds hG g
  have hBPos : 0 < B := lt_of_lt_of_le (by omega) (hG.1.add_two_le_apply (g + 2))
  have hOneLtG : (1 : ℝ) < G' g := by
    have : 1 < G' g := lt_of_lt_of_le (by have := hG.1.add_two_le_apply (g + 2); omega) hLowerBound
    exact_mod_cast this
  have hint : IsIntegral ℤ (z 0) := hz.integral
  have hIntegralRat : IsIntegral ℚ (z 0) := hint.tower_top
  obtain ⟨F, _, _, τ, zF, hinj, hsplit⟩ := hSplitField (z 0) d hIntegralRat rfl
  obtain ⟨zc, hzcDef⟩ : ∃ zc : Fin d → ℂ, zc = fun a => τ (zF a) := ⟨_, rfl⟩
  have hzcApply : ∀ a, zc a = τ (zF a) := fun a => by rw [hzcDef]
  have hSplitC : P.map (algebraMap ℚ ℂ) = ∏ a, (Polynomial.X - Polynomial.C (zc a)) := by
    have hTauComp : τ.comp (algebraMap ℚ F) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [← hTauComp, ← Polynomial.map_map, hsplit, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hzcApply]
  have hzcRoot : ∀ a, Polynomial.aeval (zc a) P = 0 := fun a => by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hSplitC]
    exact prod_linear_eval_root_eq_zero zc a
  have hSurj : ∀ b, ∃ a, zc a = z b := fun b => by
    apply exists_root_of_prod_eval_eq_zero
    rw [← hSplitC, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (hz.conjugate (z b)).mpr ⟨b, rfl⟩
  choose io hzc using hSurj
  have hcz : ∀ a, ∃ b, z b = zc a := fun a => (hz.conjugate (zc a)).mp (hzcRoot a)
  choose preimage2 hPreimage4 using hcz
  have hzcInj : Function.Injective zc := by rw [hzcDef]; exact τ.injective.comp hinj
  have hdn : d ≤ n + 1 := by
    have : Function.Injective preimage2 := fun a a' h => hzcInj (by rw [← hPreimage4, ← hPreimage4, h])
    simpa using Fintype.card_le_of_injective preimage2 this
  have hdLe : d ≤ g + 2 := by omega
  have hsep : P.Separable := (minpoly.irreducible hIntegralRat).separable
  obtain ⟨R, hR⟩ := hAux2 d P v hsep
  obtain ⟨β, hβ⟩ : ∃ β : Fin d → ℂ, β = fun a => Polynomial.aeval (zc a) R := ⟨_, rfl⟩
  have hBetaEq : Interpolation.coefficientVariation zc β = fun i => (v i : ℂ) := by rw [hβ]; exact hR ℂ zc hSplitC
  have hCoeffsC : Interpolation.constraintCoeffs zc = fun i : Fin d => ((P.coeff i : ℚ) : ℂ) := by
    funext i
    simp only [Interpolation.constraintCoeffs]
    rw [← hSplitC, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have hCoeffsF : Interpolation.constraintCoeffs zF = fun i : Fin d => ((P.coeff i : ℚ) : F) := by
    funext i
    simp only [Interpolation.constraintCoeffs]
    rw [← hsplit, Polynomial.coeff_map]
    exact eq_ratCast _ _
  have hBetaIoEq : ∀ b, β (io b) = Polynomial.aeval (z b) R := fun b => by simp only [hβ, hzc]
  set w := NormedField.toAbsoluteValue ℂ with hwDef
  have hw : ∀ x : ℂ, w x = ‖x‖ := fun _ => rfl
  have hPairProp : Interpolation.ShiftChainCondition w B (1 / B) := (hPairModel B hBPos).1
  set Λ : ℝ := 1 / G' g with hLambdaDef
  have hΛ : 0 ≤ Λ := by positivity
  have hLambdaLt : Λ < 1 := by rw [hLambdaDef, div_lt_one (by linarith)]; exact hOneLtG
  have hSegBound : ∀ f, Bounded2 B f →
      w (segmentPoint (Interpolation.constraintCoeffs zc) (Interpolation.coefficientVariation zc β) f) ≤ Λ * w
          (MvPolynomial.aeval (Interpolation.constraintCoeffs zc) f) := by
    intro f hf
    have hf' : Bounded2 (G' g) f := (hAddLaws (Fin d) (Fin d) B (G' g) f 0).1 hLowerBound hf
    obtain ⟨h₁, -⟩ := hv f hf'
    have e₁ : segmentPoint (fun i : Fin d => ((P.coeff i : ℚ) : ℂ)) (fun i : Fin d => ((v i : ℚ) : ℂ)) f =
        ((segmentPoint (fun i : Fin d => P.coeff i) v f : ℚ) : ℂ) := segmentPoint_comp_ringHom (Rat.castHom ℂ) _ v f
    have e₂ : MvPolynomial.aeval (fun i : Fin d => ((P.coeff i : ℚ) : ℂ)) f =
        ((MvPolynomial.aeval (fun i : Fin d => P.coeff i) f : ℚ) : ℂ) :=
            aeval_comp_ring_hom2 (Rat.castHom ℂ) _ f
    rw [hCoeffsC, hBetaEq, e₁, e₂, hw, hw, complex_norm_ratCast, complex_norm_ratCast]
    have h₂ : ((G' g : ℚ) : ℝ) * |((segmentPoint (fun i : Fin d => P.coeff i) v f : ℚ) : ℝ)| ≤
        |((MvPolynomial.aeval (fun i : Fin d => P.coeff i) f : ℚ) : ℝ)| := by
      rw [← Rat.cast_abs, ← Rat.cast_abs, ← Rat.cast_mul]
      exact_mod_cast h₁
    rw [hLambdaDef, one_div, ← div_eq_inv_mul, le_div_iff₀ (by linarith)]
    push_cast at h₂
    linarith
  have hFiberSumZero : ∀ a', ∑ b ∈ Finset.univ.filter (fun b => π b = a'), β (io b) = 0 := by
    intro a'
    have hs : (Finset.univ.filter (fun b => π b = a')).card ≤ n + 1 :=
      (Finset.card_filter_le _ _).trans (by simp)
    have hx₁ := ((hAddLaws (Fin d) (Fin (n + 1)) 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      (Finset.univ.filter (fun b => π b = a')) (fun b => MvPolynomial.X (io b))
      (fun b _ => (hAddLaws (Fin d) (Fin (n + 1)) 1 1 0 0).2.2.1 (io b))).1
    have hx : Bounded2 (g + 2) (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X
        (R := ℤ) (io b)) :=
      (hAddLaws (Fin d) (Fin d) _ _ _ 0).1 (by omega) hx₁
    have hAevalZero : MvPolynomial.aeval zc
        (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X (R := ℤ) (io b)) = 0 := by
      simp only [map_sum, MvPolynomial.aeval_X, hzc]
      exact hz.fibre a'
    have hSegZero : segmentPoint zc β (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X
        (R := ℤ) (io b)) =
        ∑ b ∈ Finset.univ.filter (fun b => π b = a'), β (io b) := by
      simp only [segmentPoint_finset_sum, segment_point_X]
    by_contra hNonzero
    rw [← hSegZero] at hNonzero
    have h₁ := liouville_lower (g + 2) d ℂ w (1 / B) Λ zc β _ ((B : ℂ) ^ B / segmentPoint zc β
      (∑ b ∈ Finset.univ.filter (fun b => π b = a'), MvPolynomial.X (R := ℤ) (io b))) hdLe hx
          hPairProp hzcInj hΛ hSegBound
      (by rw [hAevalZero, mul_zero, map_zero]; exact zero_le_one)
    rw [div_mul_cancel₀ _ hNonzero, hw, norm_pow, Complex.norm_natCast, ← mul_pow, one_div,
      inv_mul_cancel₀ (by exact_mod_cast hBPos.ne'), one_pow] at h₁
    linarith
  have hnz : 0 < ‖z‖ := norm_pos_iff.mpr fun h => hz.ne (by simpa using congrFun h 0)
  have hBetaNormBound : ∀ a, ‖β a‖ ≤ (B : ℝ) ^ B * ‖z‖ * Λ := by
    intro a
    have hX : Bounded2 (g + 2) (MvPolynomial.X a : MvPolynomial (Fin d) ℤ) :=
      (hAddLaws (Fin d) (Fin d) 1 (g + 2) (MvPolynomial.X a) 0).1 (by omega)
          ((hAddLaws (Fin d) (Fin d) 1 1 0 0).2.2.1 a)
    have hle : w ((‖z‖ : ℂ)⁻¹ * MvPolynomial.aeval zc (MvPolynomial.X (R := ℤ) a)) ≤ 1 := by
      rw [MvPolynomial.aeval_X, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_norm, ← hPreimage4 a,
        inv_mul_le_iff₀ hnz, mul_one]
      exact norm_le_pi_norm z (preimage2 a)
    have h₁ := liouville_lower (g + 2) d ℂ w (1 / B) Λ zc β _ _ hdLe hX hPairProp hzcInj hΛ hSegBound hle
    rw [segment_point_X, hw, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm, one_div,
        inv_pow] at h₁
    have hc : (0 : ℝ) < (B : ℝ) ^ B := by positivity
    calc ‖β a‖ = ((B : ℝ) ^ B * ‖z‖) * (((B : ℝ) ^ B)⁻¹ * (‖z‖⁻¹ * ‖β a‖)) := by field_simp
      _ ≤ ((B : ℝ) ^ B * ‖z‖) * Λ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  obtain ⟨a₀, ha₀⟩ : ∃ a, zc a = z 0 := ⟨io 0, hzc 0⟩
  have hIntegralAll : ∀ b, IsIntegral ℤ (zF b) := by
    intro b
    have hMinpolyEq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint
    refine ⟨minpoly ℤ (z 0), minpoly.monic hint, ?_⟩
    have h₀ : Polynomial.eval (zF b) (P.map (algebraMap ℚ F)) = 0 := by
      rw [hsplit]; exact prod_linear_eval_root_eq_zero zF b
    rw [hP, hMinpolyEq, Polynomial.map_map, Polynomial.eval_map] at h₀
    rwa [show (algebraMap ℚ F).comp
        (algebraMap ℤ ℚ) = algebraMap ℤ F from RingHom.ext_int _ _] at h₀
  have hTauRadical : FieldCounting.radicalIntegral m (τ (zF a₀)) := by rw [← hzcApply, ha₀]; exact hz.radical
  have hFactBound : ∀ f, Bounded2 B f → PadicDirectionalDerivativeBound (m * B.factorial)
      (fun i : Fin d => P.coeff i) v f := fun f hf =>
    padic_bound_of_dvd (hv f ((hAddLaws (Fin d) (Fin d) _ _ f 0).1 hLowerBound hf)).2
      (mul_dvd_mul_left m (Nat.factorial_dvd_factorial hLowerBound))
  have hI := hInterp (g + 2) d m F τ zF R
      (fun i : Fin d => P.coeff i) v a₀ hdLe hinj hIntegralAll hTauRadical hCoeffsF
    (hR F zF hsplit) hFactBound
  have hAevalC : ∀ x : ℂ, Polynomial.aeval x (Polynomial.C (B.factorial : ℚ) * R) =
      (B.factorial : ℂ) * Polynomial.aeval x R := fun x => by simp
  have hIntegral : IsIntegral ℤ (Polynomial.aeval (z 0) (Polynomial.C (B.factorial : ℚ) * R)) := by
    have := hI.map τ.toIntAlgHom
    rw [hAevalC, ← ha₀, hzcApply]
    convert this using 1
    show _ = τ (_ * _)
    rw [map_mul, map_natCast, map_aeval_rat]
  have hFactors : FieldCounting.fibreSumZero π fun b => Polynomial.aeval (z b)
      (Polynomial.C (B.factorial : ℚ) * R) := by
    intro a'
    simp only [hAevalC, ← Finset.mul_sum, ← hBetaIoEq, hFiberSumZero a', mul_zero]
  have hNormLt : ‖fun b => Polynomial.aeval (z b) (Polynomial.C (B.factorial : ℚ) * R)‖ < ‖z‖ := by
    have hFactLt : (B.factorial : ℝ) * (B : ℝ) ^ B < G' g := by exact_mod_cast hStrictBound
    refine (pi_norm_lt_iff hnz).mpr fun b => ?_
    calc ‖Polynomial.aeval (z b) (Polynomial.C (B.factorial : ℚ) * R)‖ =
          (B.factorial : ℝ) * ‖β (io b)‖ := by
          rw [hAevalC, norm_mul, Complex.norm_natCast, hBetaIoEq]
      _ ≤ (B.factorial : ℝ) * ((B : ℝ) ^ B * ‖z‖ * Λ) :=
          mul_le_mul_of_nonneg_left (hBetaNormBound _) (by positivity)
      _ = ((B.factorial : ℝ) * (B : ℝ) ^ B / G' g) * ‖z‖ := by rw [hLambdaDef]; ring
      _ < 1 * ‖z‖ := mul_lt_mul_of_pos_right ((div_lt_one (by linarith)).mpr hFactLt) hnz
      _ = ‖z‖ := one_mul _
  have h₀ := hz.least _ hIntegral hFactors hNormLt
  rw [hAevalC, mul_eq_zero] at h₀
  have hR₀ : Polynomial.aeval (z 0) R = 0 :=
    h₀.resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hdvd : minpoly ℚ (z 0) ∣ R := minpoly.dvd ℚ (z 0) hR₀
  have hβ₀ : β = 0 := by
    funext a
    simp only [hβ, Pi.zero_apply]
    exact Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (hzcRoot a)
  funext i
  have := congrFun hBetaEq i
  rw [hβ₀, rootCoeffVariation_zero, Pi.zero_apply] at this
  exact_mod_cast this.symm

end ArithBounds.CountingFieldsBounds2.Interpolation
