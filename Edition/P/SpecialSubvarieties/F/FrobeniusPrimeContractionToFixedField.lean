/- Reading edition
Uses inertia and residue degrees to show that contraction to the cyclic fixed field
preserves base norms and injects bounded Frobenius primes into the corresponding set.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.SpecialSubvarieties.E.EffectiveNumberTheoryStatements
import P.SpecialSubvarieties.C.CyclicFixedFieldsAndClassDensities
import P.Analytic.F.FrobeniusAtUnramifiedPrimes
import P.SpecialSubvarieties.C.CountingPrimesAboveFrobeniusClasses

namespace Deduction2
namespace Chebotarev

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private lemma restrictScalars_mem_zpowers (σ : Gal(L/K)) (g : Gal(L/cyclicFixedField σ)) :
    g.restrictScalars K ∈ Subgroup.zpowers σ := by
  have h : g.restrictScalars K ∈ (cyclicFixedField σ).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    exact g.commutes ⟨y, hy⟩
  have h2 : (cyclicFixedField σ).fixingSubgroup = Subgroup.zpowers σ :=
    IntermediateField.fixingSubgroup_fixedField _
  rwa [h2] at h

private lemma ideal_smul_eq_restrictScalars_smul (σ : Gal(L/K)) (g : Gal(L/cyclicFixedField σ)) (Q : Ideal (𝓞 L)) :
    g • Q = (g.restrictScalars K) • Q := rfl

private lemma fixed_field_stabilizer_eq_top (σ : Gal(L/K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    MulAction.stabilizer Gal(L/cyclicFixedField σ) Q = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [MulAction.mem_stabilizer_iff, ideal_smul_eq_restrictScalars_smul]
  have h := restrictScalars_mem_zpowers σ g
  rw [← stabilizer_eq_zpowers_frobenius hI hσ] at h
  exact MulAction.mem_stabilizer_iff.mp h

private lemma fixed_field_inertia_eq_bot (σ : Gal(L/K)) (Q : Ideal (𝓞 L))
    (hI : Q.inertia Gal(L/K) = ⊥) :
    Q.inertia Gal(L/cyclicFixedField σ) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  have h : g.restrictScalars K ∈ Q.inertia Gal(L/K) := by
    rw [Ideal.mem_inertia] at hg ⊢
    exact hg
  rw [hI, Subgroup.mem_bot] at h
  ext y
  exact congrArg (fun τ : Gal(L/K) => τ y) h

private lemma inertiaDeg_eq_orderOf_frobenius (σ : Gal(L/K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Q.inertiaDeg (𝓞 (cyclicFixedField σ)) = orderOf σ := by
  have h := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := Gal(L/cyclicFixedField σ))
    (Q.under (𝓞 (cyclicFixedField σ))) Q
  rw [fixed_field_stabilizer_eq_top σ Q hI hσ, fixed_field_inertia_eq_bot σ Q hI, Subgroup.card_top, Subgroup.card_bot,
    one_mul, card_gal_fixed_field_eq_order] at h
  exact h.symm

private lemma contracted_inertiaDeg_eq_one (σ : Gal(L/K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    (Q.under (𝓞 (cyclicFixedField σ))).inertiaDeg (𝓞 K) = 1 := by
  have ht := Ideal.inertiaDeg_tower (R := 𝓞 K) (Q.under (𝓞 (cyclicFixedField σ))) Q
  rw [inertiaDeg_eq_orderOf_frobenius σ Q hI hσ, ← orderOf_frobenius_eq_inertiaDeg hI hσ] at ht
  have hpos : 0 < orderOf σ := orderOf_pos σ
  exact (Nat.eq_of_mul_eq_mul_right hpos (ht.symm.trans (one_mul _).symm))

private lemma absNorm_under_fixed_field_eq (σ : Gal(L/K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Ideal.absNorm (Q.under (𝓞 (cyclicFixedField σ))) = Ideal.absNorm (Q.under (𝓞 K)) := by
  have h := Ideal.absNorm_pow_inertiaDeg ((Q.under (𝓞 (cyclicFixedField σ))).under (𝓞 K))
    (Q.under (𝓞 (cyclicFixedField σ)))
  rw [contracted_inertiaDeg_eq_one σ Q hI hσ, pow_one, Ideal.under_under] at h
  exact h.symm

theorem frobenius_contraction_absNorm {σ : Gal(L/K)} {x : ℝ} {Q : HeightOneSpectrum (𝓞 L)}
    (hQ : Q ∈ boundedFrobeniusPrimesAbove σ x) :
    Ideal.absNorm (primeBelow2 (cyclicFixedField σ) Q).asIdeal = Ideal.absNorm (Q.asIdeal.under (𝓞 K)) := by
  have := Q.isMaximal
  exact absNorm_under_fixed_field_eq σ Q.asIdeal hQ.1 hQ.2.1

theorem mapsTo_frobenius_contraction (σ : Gal(L/K)) (x : ℝ) :
    Set.MapsTo (primeBelow2 (cyclicFixedField σ)) (boundedFrobeniusPrimesAbove σ x)
      {w | w ∈ frobeniusPrimes (automorphismOverFixedField σ) ∧ (Ideal.absNorm w.asIdeal : ℝ) ≤ x} := by
  intro Q hQ
  have := Q.isMaximal
  have habs := frobenius_contraction_absNorm hQ
  refine ⟨⟨Q.asIdeal, Q.isMaximal, rfl, fixed_field_inertia_eq_bot σ Q.asIdeal hQ.1, ?_⟩, ?_⟩
  · intro y
    have hc : Nat.card (𝓞 (cyclicFixedField σ) ⧸ Q.asIdeal.under (𝓞 (cyclicFixedField σ))) =
        Nat.card (𝓞 K ⧸ Q.asIdeal.under (𝓞 K)) := by
      rw [← Submodule.cardQuot_apply, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
        ← Ideal.absNorm_apply]
      exact habs
    have hy : (MulSemiringAction.toAlgHom (𝓞 (cyclicFixedField σ)) (𝓞 L) (automorphismOverFixedField σ)) y =
        (MulSemiringAction.toAlgHom (𝓞 K) (𝓞 L) σ) y := by
      apply RingOfIntegers.ext
      exact automorphismOverFixedField_apply σ (y : L)
    rw [hy, hc]
    exact hQ.2.1 y
  · rw [habs]
    exact hQ.2.2

theorem injOn_frobenius_contraction (σ : Gal(L/K)) (x : ℝ) :
    Set.InjOn (primeBelow2 (cyclicFixedField σ)) (boundedFrobeniusPrimesAbove σ x) := by
  intro Q₁ hQ₁ Q₂ _ h
  have := Q₁.isMaximal
  have hw : Q₁.asIdeal.under (𝓞 (cyclicFixedField σ)) = Q₂.asIdeal.under (𝓞 (cyclicFixedField σ)) :=
    congrArg HeightOneSpectrum.asIdeal h
  have : Q₂.asIdeal.LiesOver (Q₁.asIdeal.under (𝓞 (cyclicFixedField σ))) := ⟨hw⟩
  obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
    (Q₁.asIdeal.under (𝓞 (cyclicFixedField σ))) Q₁.asIdeal Q₂.asIdeal Gal(L/cyclicFixedField σ)
  have hs : g ∈ MulAction.stabilizer Gal(L/cyclicFixedField σ) Q₁.asIdeal := by
    rw [fixed_field_stabilizer_eq_top σ Q₁.asIdeal hQ₁.1 hQ₁.2.1]
    exact Subgroup.mem_top g
  rw [MulAction.mem_stabilizer_iff.mp hs] at hg
  exact HeightOneSpectrum.ext hg

end

end Chebotarev
end Deduction2
