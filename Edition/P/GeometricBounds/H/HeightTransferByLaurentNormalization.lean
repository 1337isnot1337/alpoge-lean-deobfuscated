/- Reading edition
Combines compatibility of Laurent normalization with coefficient maps, polynomial renaming
and explicit growth bounds to derive height transfer from the arithmetic inputs.
-/

import P.GeometricBounds.M.MarkedHeightReductionDependencies
import P.GeometricBounds.S.SpecializedGapMinorEstimates
import P.GeometricBounds.L.LinearIterationAndFactorialBounds
import P.GeometricBounds.B.BoundedPolynomialSystems
import P.GeometricBounds.P.PolynomialGeneratorSurjectivity
import P.GeometricBounds.D.DerivativeDiscriminantWitnesses
import P.GeometricBounds.L.LaurentFiltrationBaseChangeAndDescent

noncomputable section

open MvPolynomial ArithmeticCore.V.Vojta
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2
open Genus2 Genus2.LaurentFiltrations Genus2.HasUniversalTranslatedEvaluator
open HahnSeries (single)

variable {g : ℕ}

section Maps

variable {A A' : Type} [CommRing A] [CommRing A']

private theorem map_substituted_series (C : SaturatedFiltration A g) (ρ : A →+* A') {a : ℕ} (b : Fin a → A) :
    (C.map ρ).subst_computed_inputs (ρ ∘ b) = (C.subst_computed_inputs b).map ρ := by
  ext n
  simp [SaturatedFiltration.subst_computed_inputs, SaturatedFiltration.map, HahnSeries.coeff_sum, HahnSeries.coeff_smul, map_sum]

private theorem normalizing_equiv_commutes_with_map (order_zero_constant_coeff : FiltrationProperties) (ρ : A →+* A') {a : ℕ} (ha : 0 < a) (hu : IsUnit (a : A))
    {y : A⸨X⸩} (hy : IsMonicPole a y) {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : IsLeadingScaledAuto 1 Φ)
    (hPhiY2 : Φ y = single (-(a : ℤ)) 1) {Ψ : A'⸨X⸩ ≃ₐ[A'] A'⸨X⸩} (hΨ : IsLeadingScaledAuto 1 Ψ)
    (hPsiY : Ψ (y.map ρ) = single (-(a : ℤ)) 1) : ∀ z, Ψ (z.map ρ) = (Φ z).map ρ := by
  obtain ⟨Φ', hPhiSpec, hcomm⟩ := (((order_zero_constant_coeff.base2 A).2 1).2 Φ hΦ).2.2.1 A' ρ
  rw [map_one] at hPhiSpec
  have hMonicPole : IsMonicPole a (y.map ρ) :=
    ⟨by simp [HahnSeries.map_coeff, hy.1], fun n hn => by simp [HahnSeries.map_coeff, hy.2 n hn]⟩
  have hu' : IsUnit (a : A') := by simpa using hu.map ρ
  have h1 : Φ' (y.map ρ) = single (-(a : ℤ)) 1 := by
    rw [hcomm, hPhiY2, BaseChange.map_single2, map_one]
  have := (order_zero_constant_coeff.root A' a (y.map ρ) ha hu' hMonicPole).unique ⟨hΨ, hPsiY⟩ ⟨hPhiSpec, h1⟩
  intro z
  rw [this, hcomm]

private theorem two_genus_is_unit_of_small_inverse (hg : 0 < g) {t : A} (ht : (small g : A) * t = 1) :
    IsUnit ((2 * g : ℕ) : A) := by
  have hle : 2 * g ≤ (4 * g + 2) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (4 * g + 2))
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega : 0 < 2 * g) hle
  have hu : IsUnit ((small g : ℕ) : A) := ⟨⟨_, t, ht, by rw [mul_comm]; exact ht⟩, rfl⟩
  rw [small, hk, Nat.cast_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

private theorem aeval_rename_eq_map_of_agreement {κ V R : Type} [CommRing R] (γ : κ → A) (e : κ → V) (v : V → R)
    (φ : A →+* R) (h : ∀ k, φ (γ k) = v (e k)) (Q : MvPolynomial κ ℤ) :
    aeval v (rename e Q) = φ (aeval γ Q) := by
  rw [aeval_rename]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, Function.comp_apply, hp, h]

end Maps

private theorem iterate_bound_le_two_pow (g : ℕ) :
    small g ^ (ex^[20 * (5 * g + 2) + 8] g * (ex^[20 * (5 * g + 2) + 8] g + 1) + 1) ≤ 2 ^ genusBound2 g ∧
      (ex^[20 * (5 * g + 2) + 8] g * (ex^[20 * (5 * g + 2) + 8] g + 1) + 1) * (small g + 1) ≤ genusBound2 g := by
  set s := ex^[20 * (5 * g + 2) + 8] g with hs
  set A := ex s with hA
  have sq : ∀ n : ℕ, (n + 2) ^ 2 ≤ ex n := fun n => by
    unfold ex
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hB : s * (s + 1) + 1 ≤ A := by
    have := sq s
    nlinarith
  have hSmallLe2 : small g ≤ A := by
    refine (SpecializedGapMinorBounds.small_le_third_iterate g).trans ?_
    have : ex^[3] g ≤ ex^[20 * (5 * g + 2) + 9] g := SpecializedGapMinorBounds.iterate_ex_le_of_le2 (by omega) g
    rwa [show 20 * (5 * g + 2) + 9 = 1 + (20 * (5 * g + 2) + 8) by omega, Function.iterate_add_apply] at this
  have hExLt : ex A < genusBound2 g := by
    have e : ex A = ex^[20 * (5 * g + 2) + 10] g := by
      rw [hA, hs, show 20 * (5 * g + 2) + 10 = 20 * (5 * g + 2) + 8 + 1 + 1 by omega,
        Function.iterate_succ_apply' ex (20 * (5 * g + 2) + 8 + 1) g, Function.iterate_succ_apply' ex (20 * (5 * g + 2) + 8) g]
    rw [e]
    exact LinearIterationBounds.iterate_lt_bound_of_linear_count (by omega)
  constructor
  · calc small g ^ (s * (s + 1) + 1) ≤ A ^ A :=
          (Nat.pow_le_pow_left hSmallLe2 _).trans (Nat.pow_le_pow_right (by have := sq s; nlinarith) hB)
      _ ≤ (A + 2) ^ (A + 2) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ = ex A := rfl
      _ ≤ genusBound2 g := hExLt.le
      _ ≤ 2 ^ genusBound2 g := Nat.lt_two_pow_self.le
  · calc (s * (s + 1) + 1) * (small g + 1) ≤ A * (A + 1) := Nat.mul_le_mul hB (by omega)
      _ ≤ (A + 2) ^ 2 := by nlinarith
      _ ≤ ex A := sq A
      _ ≤ genusBound2 g := hExLt.le

theorem height_transfer_of_arithmetic_inputs : HeightTransferFromFieldArithmetic := by
  intro hInputs g N S co hg hS hSmall hrange
  obtain ⟨U, _, t, eqFamily, ht, hCData, hFamilySpec, hsurj, huniv, hBounded⟩ := hInputs.saturated_of_lift_base g N S co hg hS hrange
  have order_zero_constant_coeff := hInputs.cells.order_zero_constant_coeff
  let ιB : U →+* MvPolynomial (Fin (2 * g)) U := MvPolynomial.C
  let mappedFamily := eqFamily.map ιB
  have hCB : mappedFamily.IsStandard := BaseChange.isStandard_map2 ιB hCData
  have hSmallInv : (small g : MvPolynomial (Fin (2 * g)) U) * ιB t = 1 := by
    rw [← map_natCast ιB, ← map_mul, ht, map_one]
  have hMonicSubst : IsMonicPole (2 * g) (mappedFamily.subst_computed_inputs (X : Fin (2 * g) → MvPolynomial (Fin (2 * g)) U)) :=
    DerivativeDiscriminantWitnesses.is_monic_pole_subst_computed_inputs hCB le_rfl _
  obtain ⟨rootMap, ⟨hRootEval, hRootSpec⟩, -⟩ := order_zero_constant_coeff.root _ (2 * g) (mappedFamily.subst_computed_inputs X) (by omega) (two_genus_is_unit_of_small_inverse hg hSmallInv) hMonicSubst
  let γ₀ : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → MvPolynomial (Fin (2 * g)) U :=
    Sum.elim (fun p => ιB (eqFamily.coordValue3 co p)) (Sum.elim X fun _ => ιB t)
  have hSurj : Function.Surjective (aeval γ₀ : MvPolynomial _ ℤ → MvPolynomial (Fin (2 * g)) U) := by
    refine PolynomialGenerators.aeval_surjective_of_extension γ₀
      (Sum.elim (fun o : Option (Fin N) => o.elim (Sum.inr (Sum.inr 0)) Sum.inl) fun h => Sum.inr (Sum.inl h)) ?_
      (PolynomialGenerators.aeval_surjective_adjoin_variables (W := Fin (2 * g)) hsurj)
    funext x
    rcases x with (_ | p) | h <;> rfl
  obtain ⟨originData, hAdjusted, hGammaProp, hCoeffBound⟩ := hInputs.norm.1 _ _ γ₀ hSurj
  have hFinal := (SpecializedGapMinorBounds.normalized_series_and_gap_minor_bound hInputs.rowSchedule hInputs.root eqFamily hg hCData t ht co hBounded ιB X originData rootMap hAdjusted
    (hGammaProp (Sum.inr (Sum.inr 0))) (fun p => hGammaProp (Sum.inl p)) (fun h => hGammaProp (Sum.inr (Sum.inl h))) hRootEval hRootSpec S).1
  set s := ex^[20 * (5 * g + 2) + 8] g with hs
  set B := s * (s + 1) + 1 with hBDef
  have hP : ∀ l j : ℕ, ∃ P : MvPolynomial (Fin N ⊕ Fin (2 * g) ⊕ Fin 1) ℤ, Bounded2 B P ∧
      (l ≤ 4 * g + 1 → aeval γ₀ P = (rootMap (mappedFamily.f l)).coeff (-(j : ℤ))) := by
    intro l j
    by_cases hl : l ≤ 4 * g + 1
    · have hB := hFinal l hl
      by_cases hj : j ≤ s
      · obtain ⟨P, hPb, hPe⟩ := hCoeffBound ((rootMap (mappedFamily.f l)).coeff (-(j : ℤ))) (s * (s + 1)) (by
          have h2 := hB.2 (s - j)
          rw [show ((s - j : ℕ) : ℤ) - s = -(j : ℤ) by omega] at h2
          exact h2.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))))
        exact ⟨P, hPb, fun _ => hPe⟩
      · refine ⟨0, BoundedPolynomialSystems.bounded_zero _, fun _ => ?_⟩
        rw [map_zero, hB.1 _ (by omega)]
    · exact ⟨0, BoundedPolynomialSystems.bounded_zero _, fun h => absurd h hl⟩
  choose P hPb hPe using hP
  let e : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → Option (Fin N ⊕ Fin (2 * g)) :=
    Sum.elim (fun p => some (Sum.inl p)) (Sum.elim (fun h => some (Sum.inr h)) fun _ => none)
  have he : Function.Injective e := by
    rintro (p | h | i) (p' | h' | i') hh <;> simp [e] at hh ⊢
    · exact hh
    · exact hh
    · exact Subsingleton.elim i i'
  choose T hTSpec20 hT using fun l j =>
    hInputs.norm.2 (Fin N ⊕ Fin (2 * g)) (small g) B (rename e (P l j)) (BoundedPolynomialSystems.bounded_rename55 he (hPb l j))
  obtain ⟨hBSpec, hsize⟩ := iterate_bound_le_two_pow g
  refine ⟨B, T, hBSpec, fun l j => BoundedPolynomialSystems.bounded_mono221 hsize (hTSpec20 l j), ?_⟩
  intro L R _ _ _ ρ C b Φ hC hΦ hPhiY2 l hl j
  obtain ⟨hCData2, -, hCAux, hCBound⟩ := hC
  have hSmallLe2 : (small g : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  obtain ⟨ρ₀, rfl⟩ := huniv L C hSmallLe2 hCData2 hCAux hCBound
  let κ : MvPolynomial (Fin (2 * g)) U →+* R := eval₂Hom (ρ.comp ρ₀) b
  have hKappaX : κ ∘ X = b := funext fun h => eval₂Hom_X' _ _ h
  have hKappaC : ∀ x, κ (ιB x) = ρ (ρ₀ x) := fun x => eval₂Hom_C _ _ x
  have hMapEq : mappedFamily.map κ = (eqFamily.map ρ₀).map ρ := by
    show SaturatedFiltration.mk _ _ = SaturatedFiltration.mk _ _
    congr 1
    funext i
    ext n
    simp [mappedFamily, SaturatedFiltration.map, HahnSeries.map_coeff, hKappaC]
  have hSubstEq : (mappedFamily.subst_computed_inputs X).map κ = ((eqFamily.map ρ₀).map ρ).subst_computed_inputs b := by
    rw [← map_substituted_series mappedFamily κ X, hKappaX, hMapEq]
  have hcomm := normalizing_equiv_commutes_with_map order_zero_constant_coeff κ (by omega) (two_genus_is_unit_of_small_inverse hg hSmallInv) hMonicSubst hRootEval hRootSpec hΦ (by rw [hSubstEq]; exact hPhiY2)
  have hf : ((eqFamily.map ρ₀).map ρ).f l = (mappedFamily.f l).map κ := by rw [← hMapEq]; rfl
  have hSmallInvR : (small g : R) * ρ (ρ₀ t) = 1 := by
    rw [← map_natCast ρ, ← map_natCast ρ₀, ← map_mul, ← map_mul, ht, map_one, map_one]
  rw [hT l j R _ _ hSmallInvR, hf, hcomm, HahnSeries.map_coeff, ← hPe l j hl]
  congr 1
  refine aeval_rename_eq_map_of_agreement γ₀ e _ κ ?_ (P l j)
  rintro (p | h | i)
  · exact hKappaC _
  · exact eval₂Hom_X' _ _ h
  · exact hKappaC _

end ArithmeticCore.MilnorWood2.StepBounds.Scheme2
