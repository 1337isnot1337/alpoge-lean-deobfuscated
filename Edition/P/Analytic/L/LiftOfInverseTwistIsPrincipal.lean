/- Reading edition
P.M43478 · Why is the base change of a character inverting a realized Galois character principal?

project-zeros · `Deduction2.ZetaDivisibility` (`v648205.w538264`, source line 9).
Uses `isPrincipal_iff_of_eq_away_from` (`w008666`, `P.M92337`), `realizingHeckeCharacter`
(`w043416`, `P.M71685`), `HeckeCharacter.trivialValue` (`v122109`, `P.M58045`), and
`HeckeCharacter.one_isPrincipal` (`w741520`, `P.M64010`).

Main theorem: `lift_isPrincipal_of_inverse_twist` (`w181578`, source lines 48–81).
Assumes a Galois extension `K'/K` of number fields (45–46), `hr : galoisCharacterRealization`
(`w590000`) and `hhk : heckeAnalyticContinuation` (`w632576`), `hab : ∀ a b : Gal(K'/K),
a * b = b * a`, a character `c` on `K` and its base change `c'` on `K'` with `c'.toFun I =
c.toFun (Ideal.relNorm (𝓞 K) I)`, a character `χ : Gal(K'/K) →* ℂˣ`, a nonzero ideal
`a : Ideal (𝓞 K)` (`ha : a ≠ ⊥`), and `c.toFun p * (realizingHeckeCharacter hr χ).toFun p = 1`
for every maximal ideal `p` with `¬ a ≤ p`. Proves `c'.IsPrincipalCharacter` (`v137734`).
Unused hypothesis: `hab` is accepted in the signature (line 49) but never referenced in the proof
body, since `IsArithFrobAt.exists_of_isInvariant`, `hr`, and `frob_pow_inertiaDeg_mem_inertia` do
not require `Gal(K'/K)` to be abelian.

1. Power and Frobenius helpers (15–43; write `c(I) := c.toFun I` and `c'(Q) := c'.toFun Q`).
   `toFun_pow3` (`w943153`, 15–19) gives `c(I^n) = c(I)^n`. `frob_pow_inertiaDeg_mem_inertia`
   (`w122188`, 21–43) takes an arithmetic Frobenius `σ` at a maximal ideal `Q` of `𝓞 K'`, proves
   by induction on `k` that `(σ^k) • x ≡ x^(q^k) (mod Q)` where `q = Nat.card (𝓞 K ⧸ Q.under 𝓞 K)`
   (26–34), substitutes `q^(Q.inertiaDeg (𝓞 K)) = Nat.card (𝓞 K' ⧸ Q)` (35–37), and applies
   `FiniteField.pow_card` to conclude `σ ^ Q.inertiaDeg (𝓞 K) ∈ Q.inertia Gal(K'/K)` (38–43).
2. Evaluating `c'` away from `a' := a.map (algebraMap (𝓞 K) (𝓞 K'))` (56–80).
   Injectivity of `algebraMap : 𝓞 K →+* 𝓞 K'` and `ha` give `a' ≠ ⊥` (56–59). For any maximal
   ideal `Q` with `¬ a' ≤ Q`, we have `¬ a ≤ p := Q.under (𝓞 K)` (63). Pick an arithmetic
   Frobenius `σ` at `Q` (64). Substituting `hr`'s formula into `c(p) * (realizing χ)(p) = 1`
   rules out the `0` branch (80), so `χ` is trivial on `Q.inertia Gal(K'/K)` and `c(p) * χ σ = 1`
   (70–71). Raising to `f := Q.inertiaDeg (𝓞 K)` kills `(χ σ)^f = χ (σ^f) = 1` by step 1, giving
   `c(p)^f = 1` (72–77), hence `c'(Q) = c(relNorm Q) = c(p^f) = c(p)^f = 1` (78–79).
3. Principality transfer (81).
   Applies `isPrincipal_iff_of_eq_away_from` (`P.M92337`) with `a'` and `one_isPrincipal`.

Small-case check: for a quadratic extension `K'/K` and a quadratic character `χ` (`χ² = 1`) with
`c(p) = χ(σ_p)⁻¹` outside `a`, an inert prime `Q` (`f = 2`) has `c'(Q) = c(p)² = (±1)² = 1`, while
a split prime `Q` (`f = 1`) has `χ(σ_Q) = 1` and `c'(Q) = c(p) = 1`.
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
    c'.IsPrincipalCharacter := by
  classical
  set a' : Ideal (𝓞 K') := a.map (algebraMap (𝓞 K) (𝓞 K')) with haPrimeDef
  have ha' : a' ≠ ⊥ := by
    rw [haPrimeDef, Ne, Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)]
    exact ha
  have hcPrimeEqOneAway : ∀ Q : Ideal (𝓞 K'), Q.IsMaximal → ¬ a' ≤ Q →
      c'.toFun Q = (HeckeCharacter.trivialValue K').toFun Q := by
    intro Q hQ hnot
    have hNotLeUnder : ¬ a ≤ Q.under (𝓞 K) := fun hle => hnot (Ideal.map_le_iff_le_comap.mpr hle)
    obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) Gal(K'/K) Q
    have hrec := (hr K K' χ).choose_spec.1 Q σ hσ
    have hmul := h (Q.under (𝓞 K)) inferInstance hNotLeUnder
    have hrc : (Chebotarev.realizingHeckeCharacter hr χ).toFun (Q.under (𝓞 K)) =
        (hr K K' χ).choose.toFun (Q.under (𝓞 K)) := rfl
    rw [hrc, hrec] at hmul
    split_ifs at hmul with hChiTrivInertia
    · have hχ := hChiTrivInertia _ (frob_pow_inertiaDeg_mem_inertia Q σ hσ)
      have h2 : ((χ σ : ℂˣ) : ℂ) ^ Q.inertiaDeg (𝓞 K) = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← map_pow, hχ, Units.val_one]
      have h3 : c.toFun (Q.under (𝓞 K)) ^ Q.inertiaDeg (𝓞 K) *
          ((χ σ : ℂˣ) : ℂ) ^ Q.inertiaDeg (𝓞 K) = 1 := by
        rw [← mul_pow, hmul, one_pow]
      rw [h2, mul_one] at h3
      rw [hc', Ideal.relNorm_eq_pow_of_isMaximal Q (Q.under (𝓞 K)), toFun_pow3, h3]
      rfl
    · simp at hmul
  exact (isPrincipal_iff_of_eq_away_from hhk a' ha' hcPrimeEqOneAway).mpr HeckeCharacter.one_isPrincipal

end

end Deduction2.ZetaDivisibility
