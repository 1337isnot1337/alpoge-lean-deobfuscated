/- Reading edition
Combines frame specialization hypotheses with admissible growth and bounded inverses to
derive a specialization statement for polynomial and rational data.
-/

import P.ExplicitBounds.H.HomogenizationAndBoundedDenominators
import P.ExplicitBounds.I.IntegerPolynomialComplexityBounds

section

noncomputable section
namespace ArithBounds.ProjectiveEstimates.WittBounds
open ArithmeticCore MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ProjectiveEstimates.OrderedLevels
open Fintype (card)

open BezoutDenominator2 in
theorem frame_specialization_of_inverse_bound : SpecializationBoundReduction := by
  intro _ cover a G hG inverse g s F K γ ι Ψ _ _ _ _ _ _ _ c e x θ W B A num den hs hcard _ hW hB hA
      hMonic14 hind hx0
    hnd hWZero3 hBelowFind hBNe hBA
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set c' : γ → K := algebraMap F K ∘ c with hc'
  set t : Fin s → K := x ∘ e with ht
  set ϑ : K := evalParamsAndVars c' x θ with hTheta13
  let ev : MvPolynomial (Option (γ ⊕ Fin s)) ℤ →ₐ[ℤ] K := aeval fun o => o.elim ϑ (Sum.elim c' t)
  have hsg : s ≤ card ι := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨k, hKNeZero, hThetaAddKNeZero, hKAbsLe⟩ : ∃ k : ℤ, (k : K) ≠ 0 ∧ ϑ + k ≠ 0 ∧ k.natAbs ≤ 2 := by
    by_cases h : ϑ + 1 = 0
    · refine ⟨2, by norm_num, fun h2 => one_ne_zero (α := K) ?_, by norm_num⟩
      push_cast at h2
      linear_combination h2 - h
    · exact ⟨1, by norm_num, by simpa using h, by norm_num⟩
  have hW' := eval_derivative_ne_zero_of_minimal c' t ϑ hMonic14 hWZero3 hBelowFind
  let N₁ := 10 * (g + 1) ^ 2
  let isBoundedQuot : K → Prop := fun y => ∃ b₁ b₂ : MvPolynomial (Option (γ ⊕ Fin s)) ℤ, Bounded2 N₁ b₁ ∧
    Bounded2 N₁ b₂ ∧ ev b₂ ≠ 0 ∧ ev b₂ * y = ev b₁
  have hBoundedOne : ∀ N, Bounded2 N (1 : MvPolynomial (Option (γ ⊕ Fin s)) ℤ) := fun N => by
    simpa using DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_const_of_nat_abs_le (σ := Option (γ ⊕ Fin s)) (g := N) (m := 1)
        (by simpa using Nat.one_le_two_pow)
  have hconst : ∀ p, Bounded2 N₁ p → isBoundedQuot (ev p) := fun p hp => ⟨p, 1, hp, hBoundedOne N₁, by simp, by simp⟩
  have hβ : ev ((optionEquivLeft ℤ _).symm B ^ g) = evalAtRoot c' t ϑ B ^ g := by
    rw [map_pow]
    exact congrArg (· ^ g) (aeval_option_equiv_left_symm c' t ϑ B)
  have hBoundedPow : Bounded2 N₁ ((optionEquivLeft ℤ _).symm B ^ g) :=
    DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_pow (bounded_option_equiv_left_symm2 hB) g)
  have hLiftBounded : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, Bounded2 g Q → ∃ b, Bounded2 N₁ b ∧
      ev b = ev ((optionEquivLeft ℤ _).symm B ^ g) * evalParamsAndVars c' x Q := fun Q hQ => by
    obtain ⟨h1, h2⟩ := bounded_and_eval_clear_denominators c' x t ϑ hB hA hBA hQ
    exact ⟨_, h1, h2.trans (by rw [hβ])⟩
  have hEvPowNeZero : ev ((optionEquivLeft ℤ _).symm B ^ g) ≠ 0 := by rw [hβ]; exact pow_ne_zero _ hBNe
  have hEvalGood : ∀ Q : MvPolynomial (γ ⊕ ι) ℤ, Bounded2 g Q → isBoundedQuot (evalParamsAndVars c' x Q) :=
      fun Q hQ => by
    obtain ⟨b, hb, hbe⟩ := hLiftBounded Q hQ
    exact ⟨b, _, hb, hBoundedPow, hEvPowNeZero, hbe.symm⟩
  have hinv : ∀ y, isBoundedQuot y → y ≠ 0 → isBoundedQuot y⁻¹ := fun y ⟨b₁, b₂, h₁, h₂, h0, hy⟩ hy0 =>
    ⟨b₂, b₁, h₂, h₁, by rw [← hy]; exact mul_ne_zero h0 hy0, by
        rw [← hy, mul_assoc, mul_inv_cancel₀ hy0, mul_one]⟩
  let prodVars : MvPolynomial (γ ⊕ ι) ℤ := ∏ i, X (Sum.inr (e i))
  have hEvalProd : evalParamsAndVars c' x prodVars = ∏ i, t i := by simp [prodVars, evalParamsAndVars]; rfl
  let F₁ : Finset K := (Finset.univ.image x ∪ Finset.univ.image
    (fun f => evalParamsAndVars c' x (num f) / evalParamsAndVars c' x (den f)) ∪ Finset.univ.image
        fun f =>
        evalParamsAndVars c' x (den f)) ∪ {∏ i, t i, ϑ + k, (k : K), evalAtRoot c' t ϑ
            (Polynomial.derivative W)}
  have hF₁ : ∀ y ∈ F₁, y ≠ 0 ∧ isBoundedQuot y := by
    intro y hy
    simp only [F₁, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hy
    rcases hy with ((⟨l, rfl⟩ | ⟨f, rfl⟩) | ⟨f, rfl⟩) | rfl | rfl | rfl | rfl
    · refine ⟨hx0 l, (optionEquivLeft ℤ _).symm (A l), (optionEquivLeft ℤ _).symm B,
        DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (bounded_option_equiv_left_symm2 (hA l)),
        DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
            (bounded_option_equiv_left_symm2 hB), ?_, ?_⟩
      · exact (aeval_option_equiv_left_symm c' t ϑ B).trans_ne hBNe
      · exact (congrArg (· * x l) (aeval_option_equiv_left_symm c' t ϑ B)).trans
          ((hBA l).trans (aeval_option_equiv_left_symm c' t ϑ (A l)).symm)
    · obtain ⟨hn, hd, hfCond, hfSpec⟩ := hnd f
      obtain ⟨b₁, hb₁, he₁⟩ := hLiftBounded _ hn
      obtain ⟨b₂, hb₂, he₂⟩ := hLiftBounded _ hd
      refine ⟨div_ne_zero hfCond hfSpec, b₁, b₂, hb₁, hb₂, by rw [he₂]; exact mul_ne_zero hEvPowNeZero hfSpec, ?_⟩
      rw [he₁, he₂]
      field_simp
    · exact ⟨(hnd f).2.2.2, hEvalGood _ (hnd f).2.1⟩
    · refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => hx0 _, ?_⟩
      rw [← hEvalProd]
      exact hEvalGood prodVars (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (by simp; omega)
          (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_prod Finset.univ _
              fun i _ => DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_variable _))
    · refine ⟨hThetaAddKNeZero, ?_⟩
      have := hconst (X none + C k) (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5
          (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_add2 (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_variable none)
            (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_const_of_nat_abs_le (by simpa using hKAbsLe))))
      simpa [ev] using this
    · refine ⟨hKNeZero, ?_⟩
      have := hconst (C k) (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5
          (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_const_of_nat_abs_le (g := 1) (by simpa using hKAbsLe)))
      simpa [ev] using this
    · refine ⟨hW', ?_⟩
      have := hconst _ (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5
          (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
          (bounded_option_equiv_left_symm2 (univariate_coefficient_bound_derivative hW)))
      rwa [aeval_option_equiv_left_symm] at this
  let F₀ : Finset K := F₁ ∪ F₁.image (·⁻¹)
  have hF₀ : ∀ y ∈ F₀, y ≠ 0 ∧ y⁻¹ ∈ F₀ ∧ isBoundedQuot y := by
    intro y hy
    rcases Finset.mem_union.1 hy with h | h
    · exact ⟨(hF₁ y h).1, Finset.mem_union_right _ (Finset.mem_image_of_mem _ h), (hF₁ y h).2⟩
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h
      exact ⟨inv_ne_zero (hF₁ z hz).1, by rw [inv_inv]; exact Finset.mem_union_left _ hz,
        hinv z (hF₁ z hz).2 (hF₁ z hz).1⟩
  have hF1SubF0 : ∀ y ∈ F₁, y ∈ F₀ := fun y hy => Finset.mem_union_left _ hy
  have hF0Card : F₀.card ≤ 4 * g + 8 := by
    have h₁ : F₁.card ≤ card ι + card Ψ + card Ψ + 4 := by
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_le_four))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ?_ ?_)) ?_) <;> exact Finset.card_image_le.trans (by simp)
    have h₀ : F₀.card ≤ F₁.card + F₁.card :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)
    omega
  let N₂ := 2 * G N₁ + 1 + N₁
  have hWBounded : UnivariateCoefficientBound N₁ W := ⟨hW.1.trans (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith),
    fun j => DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (by show _ ≤ 10 * (g + 1) ^ 2; nlinarith)
        (hW.2 j)⟩
  have hrep : ∀ y : {y // y ∈ F₀}, ∃ (D : MvPolynomial (γ ⊕ Fin s) ℤ)
      (P : MvPolynomial (Option (γ ⊕ Fin s)) ℤ), Bounded2 N₂ D ∧ Bounded2 N₂ P ∧ evalParamsAndVars c' t D
          ≠ 0 ∧
          evalParamsAndVars c' t D * y.1 = ev P := by
    intro y
    obtain ⟨b₁, b₂, h₁, h₂, h0, hy⟩ := (hF₀ y.1 y.2).2.2
    obtain ⟨D, P, hD, hP, hD0, hRel⟩ := BezoutDenominator2.exists_bounded_quotient_of_inverse_bound inverse c' t ϑ hMonic14 hWBounded
        hWZero3 hBelowFind h₁
        h₂ h0 hy
    exact ⟨D, P, DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (by omega) hD, hP, hD0, hRel⟩
  choose D P hD hP hD0 hRel using hrep
  let dl : MvPolynomial (γ ⊕ Fin s) ℤ := ∏ f, D f
  have hEvalDlNe : evalParamsAndVars c' t dl ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun f _ => hD0 f
  let F : Finset K := F₀ ∪ {evalParamsAndVars c' t dl, (evalParamsAndVars c' t dl)⁻¹}
  have hMemF : ∀ y ∈ F, y ∈ F₀ ∨ y = evalParamsAndVars c' t dl ∨ y = (evalParamsAndVars c' t dl)⁻¹ :=
      fun y hy =>
    (Finset.mem_union.1 hy).imp_right fun h => by simpa using h
  have hF0SubF : ∀ y ∈ F₀, y ∈ F := fun y hy => Finset.mem_union_left _ hy
  have hF0 : ∀ y ∈ F, y ≠ 0 := fun y hy => by
    rcases hMemF y hy with h | rfl | rfl
    · exact (hF₀ y h).1
    · exact hEvalDlNe
    · exact inv_ne_zero hEvalDlNe
  have hInvMemF2 : ∀ y ∈ F, y⁻¹ ∈ F := fun y hy => by
    rcases hMemF y hy with h | rfl | rfl
    · exact hF0SubF _ (hF₀ y h).2.1
    · simp [F]
    · simp [F]
  have hcard : F.card ≤ 4 * g + 10 :=
    (Finset.card_union_le _ _).trans (by
        have := Finset.card_le_two (a := evalParamsAndVars c' t dl) (b := (evalParamsAndVars c' t
            dl)⁻¹); omega)
  let N₃ := (2 * F₀.card + 1) * N₂
  have hMulRep : ∀ f : {y // y ∈ F}, ∃ p, Bounded2 N₃ p ∧ evalParamsAndVars c' t dl * f.1 = ev p := by
    intro f
    rcases hMemF f.1 f.2 with h | h | h
    · refine ⟨P ⟨f.1, h⟩ * rename some (∏ f' ∈ Finset.univ.erase ⟨f.1, h⟩, D f'),
        DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 ?_
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mul (hP _)
            (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_rename
                (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_prod _ _ fun f' _ => hD f') some)), ?_⟩
      · have : (Finset.univ.erase (⟨f.1, h⟩ : {y // y ∈ F₀})).card ≤ F₀.card :=
          (Finset.card_erase_le).trans (by simp)
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [map_mul, ← hRel, aeval_rename_some, map_prod, map_prod,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨f.1, h⟩ : {y // y ∈ F₀}))]
        ring
    · refine ⟨rename some (dl * dl), DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 ?_
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_rename (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mul
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_prod Finset.univ _ fun f' _ => hD f')
            (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_prod Finset.univ _ fun f' _ => hD f')) some), ?_⟩
      · simp only [Finset.card_univ, Fintype.card_coe]
        show _ ≤ (2 * F₀.card + 1) * N₂
        nlinarith
      · rw [aeval_rename_some, h, map_mul]
    · refine ⟨1, hBoundedOne N₃, ?_⟩
      rw [h, mul_inv_cancel₀ hEvalDlNe, map_one]
  choose liftPoly2 hBoundF hMulRep using hMulRep
  have hF1SubF : ∀ y ∈ F₁, y ∈ F := fun y hy => hF0SubF _ (hF1SubF0 _ hy)
  have hInvF1MemF : ∀ {y}, y ∈ F₁ → y⁻¹ ∈ F := fun hy => hInvMemF2 _ (hF1SubF _ hy)
  let Φ := {y // y ∈ F}
  let co : ι → Φ := fun l => ⟨x l, hF1SubF _ (by simp [F₁])⟩
  let sym : Ψ → Φ :=
      fun f => ⟨evalParamsAndVars c' x (num f) / evalParamsAndVars c' x (den f), hF1SubF _ (by simp [F₁])⟩
  let denInv : Ψ → Φ := fun f => ⟨(evalParamsAndVars c' x (den f))⁻¹, hInvF1MemF (by simp [F₁])⟩
  let pt : Φ := ⟨∏ i, t i, hF1SubF _ (by simp [F₁])⟩
  let thetaAddK : Φ := ⟨ϑ + k, hF1SubF _ (by simp [F₁])⟩
  let sa' : Φ := ⟨k, hF1SubF _ (by simp [F₁])⟩
  let dlInv : Φ := ⟨(evalParamsAndVars c' t dl)⁻¹, by simp [F]⟩
  let derivInv : Φ := ⟨(evalAtRoot c' t ϑ (Polynomial.derivative W))⁻¹, hInvF1MemF (by simp [F₁])⟩
  let 𝓜 : Construction6.FrameSpecialization γ s Φ Unit :=
    { dl := dl
      W := W
      el := fun f => optionEquivLeft ℤ _ (liftPoly2 f)
      mp := fun _ => 1
      inv := fun f => ⟨f.1⁻¹, hInvMemF2 f.1 f.2⟩
      fr := fun _ i => co (e i)
      root := ()
      par := id
      rk := fun _ => 0
      pos := fun _ => ⟨0, hs⟩
      P := fun _ => 0
      u := fun _ => pt
      u' := fun _ => pt
      twistedBlock := fun _ => pt
      monic := ⟨hMonic14, fun _ => Polynomial.monic_one⟩
      rk_le := fun _ => Nat.zero_le _
      rk_root := rfl
      step := fun β h => absurd (Subsingleton.elim β ()) h }
  have hgen : ∀ f, evalParamsAndVars c' t 𝓜.dl * f.1 = evalAtRoot c' t ϑ (𝓜.el f) := fun f =>
    (hMulRep f).trans (eval_option_equiv_left3 c' t ϑ (liftPoly2 f)).symm
  have spec : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      vanishesOnIdeal (ArithBounds.FrameSpecialization.integerRelationIdeal c) c'' → IsUnit (evalParamsAndVars c'' T 𝓜.dl) →
          evalAtRoot c'' T Θ 𝓜.W = 0 →
      (∀ f, evalParamsAndVars c'' T 𝓜.dl * v' f = evalAtRoot c'' T Θ (𝓜.el f)) →
      ∀ H : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ, aeval (ArithBounds.FrameSpecialization.jointAssignment c' t ϑ
          Subtype.val) H = 0 →
        aeval (ArithBounds.FrameSpecialization.jointAssignment c'' T Θ v') H = 0 := by
    intro S _ c'' T Θ v' hc hu hΘ hWitness H hH
    exact cover K S γ (Fin s) Φ 𝓜.dl W 𝓜.el c' t ϑ Subtype.val c'' T Θ v' hMonic14 hBelowFind hWZero3 hgen
      (fun f hf => eval_eq_zero_of_algebraic_independent c t hind c'' T hc hf) hu hΘ hWitness H
          (RingHom.mem_ker.2 hH)
  let ρ : γ ⊕ ι → (γ ⊕ Fin s) ⊕ Option Φ :=
      Sum.elim (fun j => Sum.inl (Sum.inl j)) fun l => Sum.inr (some (co l))
  let relPoly : MvPolynomial ((γ ⊕ Fin s) ⊕ Option Φ) ℤ :=
    (Polynomial.derivative W).eval₂ (rename
        (Sum.inl : γ ⊕ Fin s → (γ ⊕ Fin s) ⊕ Option Φ)).toRingHom
      (X (Sum.inr none))
  have hUniversal : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      vanishesOnIdeal (ArithBounds.FrameSpecialization.integerRelationIdeal c) c'' → IsUnit (evalParamsAndVars c'' T 𝓜.dl) →
          evalAtRoot c'' T Θ 𝓜.W = 0 →
      (∀ f, evalParamsAndVars c'' T 𝓜.dl * v' f = evalAtRoot c'' T Θ (𝓜.el f)) → ∀ i, v' (co (e
          i)) = T i := by
    intro S _ c'' T Θ v' hc hu hΘ hWitness i
    have h := spec S c'' T Θ v' hc hu hΘ hWitness
        (X (Sum.inr (some (co (e i)))) - X (Sum.inl (Sum.inr i)))
      (by simp [ArithBounds.FrameSpecialization.jointAssignment, co, t])
    simpa [ArithBounds.FrameSpecialization.jointAssignment, sub_eq_zero] using h
  have hdiff : ∀ (S : Type) [CommRing S] (c'' : γ → S) (T : Fin s → S) (Θ : S) (v' : Φ → S),
      vanishesOnIdeal (ArithBounds.FrameSpecialization.integerRelationIdeal c) c'' → IsUnit (evalParamsAndVars c'' T 𝓜.dl) →
          evalAtRoot c'' T Θ 𝓜.W = 0 →
      (∀ f, evalParamsAndVars c'' T 𝓜.dl * v' f = evalAtRoot c'' T Θ (𝓜.el f)) →
      v' derivInv * evalAtRoot c'' T Θ (Polynomial.derivative W) = 1 := by
    intro S _ c'' T Θ v' hc hu hΘ hWitness
    have h := spec S c'' T Θ v' hc hu hΘ hWitness (X (Sum.inr (some derivInv)) * relPoly - 1) (by
      rw [map_sub, map_mul, map_one, aeval_embedded_univariate, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ hW'))
    rwa [map_sub, map_mul, map_one, aeval_embedded_univariate, aeval_X, sub_eq_zero] at h
  have hModel : satisfiesFrameIdentities 𝓜 (ArithBounds.FrameSpecialization.integerRelationIdeal c) := by
    intro S _ c'' T Θ v' hc hu hΘ hWitness
    refine ⟨IsUnit.of_mul_eq_one_right _ (hdiff S c'' T Θ v' hc hu hΘ hWitness), fun f => ?_,
      hUniversal S c'' T Θ v' hc hu hΘ hWitness, ?_, fun β hβ => absurd (Subsingleton.elim β ()) hβ⟩
    · have h := spec S c'' T Θ v' hc hu hΘ hWitness
          (X (Sum.inr (some f)) * X (Sum.inr (some (𝓜.inv f))) - 1)
        (by simp [ArithBounds.FrameSpecialization.jointAssignment, 𝓜, mul_inv_cancel₀ (hF0 f.1 f.2)])
      simpa [ArithBounds.FrameSpecialization.jointAssignment, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ hWitness (X (Sum.inr (some pt)) - ∏ i, X (Sum.inl (Sum.inr i)))
        (by simp [ArithBounds.FrameSpecialization.jointAssignment, pt])
      simpa [ArithBounds.FrameSpecialization.jointAssignment, sub_eq_zero] using h
  have complete : hasRootAndInverseRepresentatives 𝓜 (ArithBounds.FrameSpecialization.integerRelationIdeal c) := by
    refine ⟨thetaAddK, sa', dlInv, derivInv, fun S _ c'' T Θ v' hc hu hΘ hWitness =>
        ⟨?_, ?_, hdiff S c'' T Θ v' hc hu hΘ hWitness⟩⟩
    · have h := spec S c'' T Θ v' hc hu hΘ hWitness
          (X (Sum.inr (some thetaAddK)) - X (Sum.inr (some sa')) - X (Sum.inr none))
        (by simp [ArithBounds.FrameSpecialization.jointAssignment, thetaAddK, sa'])
      simpa [ArithBounds.FrameSpecialization.jointAssignment, sub_eq_zero] using h
    · have h := spec S c'' T Θ v' hc hu hΘ hWitness (X (Sum.inr (some dlInv)) * rename Sum.inl dl - 1) (by
        rw [map_sub, map_mul, map_one, aeval_rename_inl2, aeval_X]
        exact sub_eq_zero.2 (inv_mul_cancel₀ hEvalDlNe))
      rwa [map_sub, map_mul, map_one, aeval_rename_inl2, aeval_X, sub_eq_zero] at h
  have hGGrowth := thousand_mul_succ_sq_le_growth hG
  have hmono : ∀ b, b ≤ G b := fun b => by have := hGGrowth b; nlinarith
  have hN₁ : N₁ ≤ G g := le_trans (Nat.mul_le_mul_right _ (by norm_num)) (hGGrowth g)
  have h2 : G N₁ ≤ G (G g) := hG.1 hN₁
  have h12 : G g ≤ G (G g) := hmono _
  have h23 : G (G g) ≤ G (G (G g)) := hmono _
  have hG3LeG4 : G (G (G g)) ≤ G^[4] g := hmono _
  have hgy : g ≤ G (G g) := (hmono g).trans h12
  have hLeG4 : 6 * g + 11 ≤ G^[4] g :=
    le_trans (six_mul_add_eleven_le_scaled_succ_sq g) ((hGGrowth g).trans (h12.trans (h23.trans hG3LeG4)))
  have hN₂ : N₂ ≤ 3 * G (G g) + 1 := by show 2 * G N₁ + 1 + N₁ ≤ _; omega
  have hN₃ : N₃ ≤ G^[4] g := by
    have e1 : N₃ ≤ (8 * G (G g) + 17) * (3 * G (G g) + 1) := Nat.mul_le_mul (by omega) hN₂
    have e2 : (8 * G (G g) + 17) * (3 * G (G g) + 1) ≤ 1000 * (G (G g) + 1) ^ 2 := linear_factors_mul_le_scaled_succ_sq _
    exact e1.trans (e2.trans ((hGGrowth _).trans hG3LeG4))
  have bounded : EffectiveChain.frameSpecializationBounded (G^[4] g) 𝓜 := by
    refine ⟨?_, DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 ((?_ : _ ≤ N₃).trans hN₃)
        (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_prod Finset.univ _ fun f _ => hD f),
      ⟨hW.1.trans
          (by omega), fun j => DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 (by omega) (hW.2 j)⟩,
      fun f => DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.univariate_coeff_bound_of_bounded
          (DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_mono5 hN₃ (hBoundF f)), fun _ =>
              DifferentialSpecialization.PolynomialBounds7.PolynomialBoundProperties.bounded_zero _⟩
    · have hΦ : Fintype.card Φ = F.card := Fintype.card_coe F
      show s + card γ + Fintype.card Φ + card Unit ≤ _
      rw [hΦ, Fintype.card_unit]
      omega
    · simp only [Finset.card_univ, Fintype.card_coe]
      exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨Φ, inferInstance, 𝓜, Subtype.val, co, sym, ⟨hModel, complete, bounded⟩, rfl,
    ⟨isUnit_iff_ne_zero.2 hEvalDlNe, hWZero3, hgen⟩, rfl, ?_⟩
  intro S _ c'' T Θ v' hc ⟨hu, hΘ, hWitness⟩
  refine ⟨funext (hUniversal S c'' T Θ v' hc hu hΘ hWitness), fun f => ⟨?_, ?_⟩, fun h hh => ?_⟩
  · have h := spec S c'' T Θ v' hc hu hΘ hWitness (X (Sum.inr (some (denInv f))) * rename ρ (den f) - 1) (by
      rw [map_sub, map_mul, map_one, aeval_rename_coeffs_and_coordinates, aeval_X]
      exact sub_eq_zero.2 (inv_mul_cancel₀ (hnd f).2.2.2))
    rw [map_sub, map_mul, map_one, aeval_rename_coeffs_and_coordinates, aeval_X, sub_eq_zero] at h
    exact IsUnit.of_mul_eq_one_right _ h
  · have h := spec S c'' T Θ v' hc hu hΘ hWitness
        (X (Sum.inr (some (sym f))) * rename ρ (den f) - rename ρ (num f)) (by
      rw [map_sub, map_mul, aeval_rename_coeffs_and_coordinates, aeval_rename_coeffs_and_coordinates, aeval_X]
      exact sub_eq_zero.2 (div_mul_cancel₀ _ (hnd f).2.2.2))
    rwa [map_sub, map_mul, aeval_rename_coeffs_and_coordinates, aeval_rename_coeffs_and_coordinates, aeval_X,
        sub_eq_zero] at h
  · have h' := spec S c'' T Θ v' hc hu hΘ hWitness (rename ρ h)
        (by rw [aeval_rename_coeffs_and_coordinates]; exact hh)
    rwa [aeval_rename_coeffs_and_coordinates] at h'

end ArithBounds.ProjectiveEstimates.WittBounds
