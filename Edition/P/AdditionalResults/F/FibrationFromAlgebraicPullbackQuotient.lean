/- Reading edition
Proves that if a transcendental quotient of equal-degree forms makes its pullback quotient
algebraic over it inside an algebraically closed extension, then the self-map admits an
invariant fibration.
-/

import P.AdditionalResults.R.RationalQuotientsAndInvariantFibrations
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupplementaryConditions.TraceForms
open MvPolynomial IntermediateField ArithmeticBackground
open BoundContext (embed2)
variable {κ : Type} [Field κ]

theorem fibration_of_algebraic_pullback_quotient (Ω : Type) [Field Ω] [Algebra κ Ω] [IsAlgClosed Ω] [Algebra (Frame2 κ) Ω] [IsScalarTower κ (Frame2 κ) Ω]
    [Algebra.IsAlgebraic (Frame2 κ) Ω] [IsAlgClosed κ] [CharZero κ] (wittAdditionPullback : PullbackPrimeFacts) (ratioCriterion : AlgebraicLiftImpliesPencil) {f : HomogeneousSelfMap κ 2} (d2 : 2 ≤ f.d)
    {A B : ArithmeticCompatibleForms κ 2} {m : ℕ} (hA : A.IsHomogeneous m) (hB : B.IsHomogeneous m) (huTransc2 : Transcendental κ (survives A B))
    (al : IsAlgebraic κ⟮algebraMap (Frame2 κ) Ω (survives A B)⟯ (algebraMap (Frame2 κ) Ω (survives (f.pull A) (f.pull B)))) : HasInvariantPencil f := by
  obtain ⟨x, hx⟩ : ∃ x : Fin (2 + 1) → Ω, ∀ P : ArithmeticCompatibleForms κ 2, aeval x P = algebraMap (Frame2 κ) Ω (algebraMap (ArithmeticCompatibleForms κ 2) (Frame2 κ) P) :=
    ⟨_, fun P => (AlgHom.congr_fun (aeval_unique ((IsScalarTower.toAlgHom κ (Frame2 κ) Ω).comp
      (IsScalarTower.toAlgHom κ (ArithmeticCompatibleForms κ 2) (Frame2 κ)))) P).symm⟩
  have ind : AlgebraicIndependent κ x := algebraicIndependent_iff_injective_aeval.2 fun a b h =>
    IsFractionRing.injective (ArithmeticCompatibleForms κ 2) (Frame2 κ) ((algebraMap (Frame2 κ) Ω).injective ((hx a).symm.trans (h.trans (hx b))))
  have hAevalMem : ∀ P : ArithmeticCompatibleForms κ 2, aeval x P ∈ adjoin κ (Set.range x) := fun P => algebra_adjoin_le_adjoin κ _ (by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩)
  have hAlgMapMem : ∀ b : Frame2 κ, algebraMap (Frame2 κ) Ω b ∈ adjoin κ (Set.range x) := fun b => by
    obtain ⟨P, Q, -, rfl⟩ := IsFractionRing.div_surjective (A := ArithmeticCompatibleForms κ 2) b
    rw [map_div₀, ← hx, ← hx]; exact div_mem (hAevalMem P) (hAevalMem Q)
  have alg : ∀ a : Ω, IsAlgebraic (adjoin κ (Set.range x)) a := fun a =>
    (Algebra.IsAlgebraic.isAlgebraic (R := Frame2 κ) a).ringHom_of_comp_eq
      ((algebraMap (Frame2 κ) Ω).codRestrict (adjoin κ (Set.range x)) hAlgMapMem) (RingHom.id Ω) (RingHom.injective _) (RingHom.ext fun _ => rfl)
  obtain ⟨φ, -, hφ⟩ := wittAdditionPullback.2 κ Ω f d2 x ind alg
  have eg : ∀ A B : ArithmeticCompatibleForms κ 2, algebraMap (Frame2 κ) Ω (survives A B) = aeval x A / aeval x B := fun A B => by
    rw [hx, hx]; exact map_div₀ _ _ _
  have mu : algebraMap (Frame2 κ) Ω (survives A B) ∈ adjoin κ (embed2 x) := by rw [eg]; exact homogeneous_quotient_mem_adjoin hA hB (ind.ne_zero 0)
  have h1 := (hφ 1).app
  rw [f.pow_one2] at h1
  have hp : ∀ A : ArithmeticCompatibleForms κ 2, (φ ^ 1) (aeval x A) = aeval x (f.pull A) := fun A => by
    rw [comp_aeval_apply, HomogeneousSelfMap.aeval_pull]; exact congrArg (aeval · A) (funext h1)
  refine ratioCriterion κ Ω f d2 1 x (φ ^ 1) (algebraMap (Frame2 κ) Ω (survives A B)) one_pos ⟨hφ 1, isAlgebraic_algebraMap (⟨_, mu⟩ : adjoin κ (embed2 x)),
    (transcendental_algebraMap_iff (algebraMap (Frame2 κ) Ω).injective).2 huTransc2, ?_⟩ mu
  have e : (φ ^ 1) (algebraMap (Frame2 κ) Ω (survives A B)) = algebraMap (Frame2 κ) Ω (survives (f.pull A) (f.pull B)) := by
    rw [eg, eg, map_div₀, hp, hp]
  rw [e]; exact al

end SupplementaryConditions.TraceForms
