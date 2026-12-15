/- Reading edition
Shows that if a Hecke character inverts a realized Galois character away from a nonzero
ideal, then its base change to the abelian extension is principal, using Frobenius powers
landing in inertia.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses
import P.Analytic.F.FrobeniusPrimeSetsAndHeckeGRH
import P.Analytic.F.FrobeniusCharacterWeightedCounts
import P.Analytic.H.HeckeMangoldtAndCompletedZeta
import P.Analytic.T.TrivialHeckeCharacterAndCoefficients
import P.Analytic.P.PrincipalityAwayFromFiniteSet

namespace Deduction2.ZetaDivisibility

open NumberField NumberField.InfinitePlace Complex

noncomputable section

private theorem toFun_pow3 {L : Type} [Field L] [NumberField L] (c : HeckeCharacter L)
    (I : Ideal (𝓞 L)) (n : ℕ) : c.toFun (I ^ n) = c.toFun I ^ n := by
  induction n with
  | zero => simp [Ideal.one_eq_top, c.map_top]
  | succ n ih => rw [pow_succ, c.map_mul, ih, pow_succ]

private theorem frob_pow_inertiaDeg_mem_inertia {K K' : Type} [Field K] [NumberField K] [Field K']
    [NumberField K'] [Algebra K K'] [IsGalois K K'] (Q : Ideal (𝓞 K')) [Q.IsMaximal]
    (σ : Gal(K'/K)) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    σ ^ Q.inertiaDeg (𝓞 K) ∈ Q.inertia Gal(K'/K) := by
  set q := Nat.card (𝓞 K ⧸ Q.under (𝓞 K))
  have hk : ∀ (k : ℕ) (x : 𝓞 K'),
      Ideal.Quotient.mk Q ((σ ^ k) • x) = (Ideal.Quotient.mk Q x) ^ (q ^ k) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have h1 : Ideal.Quotient.mk Q (σ • x) = (Ideal.Quotient.mk Q x) ^ q := hσ.mk_apply x
      rw [pow_succ, mul_smul, ih, h1, ← pow_mul, pow_succ, mul_comm]
  have hcard : q ^ Q.inertiaDeg (𝓞 K) = Nat.card (𝓞 K' ⧸ Q) := by
    have := Ideal.cardQuot_pow_inertiaDeg (Q.under (𝓞 K)) Q
    simpa [Submodule.cardQuot_apply] using this
  rw [Ideal.mem_inertia]
  intro x
  rw [← Ideal.Quotient.eq, hk, hcard]
  let _ : Field (𝓞 K' ⧸ Q) := Ideal.Quotient.field Q
  let _ : Fintype (𝓞 K' ⧸ Q) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, FiniteField.pow_card]

variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
  [IsGalois K K']

theorem lift_isPrincipal_of_inverse_twist (hr : galoisCharacterRealization) (hhk : heckeAnalyticContinuation)
    (hab : ∀ a b : Gal(K'/K), a * b = b * a) (c : HeckeCharacter K) (c' : HeckeCharacter K')
    (hc' : ∀ I : Ideal (𝓞 K'), c'.toFun I = c.toFun (Ideal.relNorm (𝓞 K) I))
    (χ : Gal(K'/K) →* ℂˣ) (a : Ideal (𝓞 K)) (ha : a ≠ ⊥)
    (h : ∀ p : Ideal (𝓞 K), p.IsMaximal → ¬ a ≤ p →
      c.toFun p * (Chebotarev.realizingHeckeCharacter hr χ).toFun p = 1) :
    c'.isPrincipal2 := by
  classical
  set a' : Ideal (𝓞 K') := a.map (algebraMap (𝓞 K) (𝓞 K')) with haPrimeDef
  have ha' : a' ≠ ⊥ := by
    rw [haPrimeDef, Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)]
    exact ha
  have hMaximalIdealAux : ∀ Q : Ideal (𝓞 K'), Q.IsMaximal → ¬ a' ≤ Q →
      c'.toFun Q = (HeckeCharacter.trivialValue K').toFun Q := by
    intro Q hQ hnot
    have hNotLeUnder : ¬ a ≤ Q.under (𝓞 K) := fun hle => hnot (Ideal.map_le_iff_le_comap.mpr hle)
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(K'/K) Q
    have hrec := (hr K K' χ).choose_spec.1 Q σ hσ
    have hmul := h (Q.under (𝓞 K)) inferInstance hNotLeUnder
    have hrc : (Chebotarev.realizingHeckeCharacter hr χ).toFun (Q.under (𝓞 K)) =
        (hr K K' χ).choose.toFun (Q.under (𝓞 K)) := rfl
    rw [hrc, hrec] at hmul
    split_ifs at hmul with hCase3
    · have hχ := hCase3 _ (frob_pow_inertiaDeg_mem_inertia Q σ hσ)
      have h2 : ((χ σ : ℂˣ) : ℂ) ^ Q.inertiaDeg (𝓞 K) = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← map_pow, hχ, Units.val_one]
      have h3 : c.toFun (Q.under (𝓞 K)) ^ Q.inertiaDeg (𝓞 K) *
          ((χ σ : ℂˣ) : ℂ) ^ Q.inertiaDeg (𝓞 K) = 1 := by
        rw [← mul_pow, hmul, one_pow]
      rw [h2, mul_one] at h3
      rw [hc', Ideal.relNorm_eq_pow_of_isMaximal Q (Q.under (𝓞 K)), toFun_pow3, h3]
      rfl
    · simp at hmul
  exact (isPrincipal_iff_of_eq_away_from hhk a' ha' hMaximalIdealAux).mpr HeckeCharacter.one_isPrincipal

end

end Deduction2.ZetaDivisibility
