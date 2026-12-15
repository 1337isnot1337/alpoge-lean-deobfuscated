/- Reading edition
Shows arithmetic Frobenius raises roots of unity of order prime to Q to the norm, compares
Frobenius in a tower modulo inertia, and restricts Frobenius to Galois subextensions.
-/

import Mathlib
import P.Analytic.H.HeckeCharactersAndAnalyticHypotheses

namespace Deduction2

namespace RayNormReciprocity

open NumberField

noncomputable section

theorem arithFrob_smul_rootOfUnity_eq_pow {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (σ : Gal(L/K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hσ : IsArithFrobAt (𝓞 K) σ Q) {ζ : 𝓞 L} {d : ℕ} (hζ : ζ ^ d = 1) (hd : (d : 𝓞 L) ∉ Q) :
    σ • ζ = ζ ^ Ideal.absNorm (Q.under (𝓞 K)) := by
  have h := AlgHom.IsArithFrobAt.apply_of_pow_eq_one hσ hζ hd
  rw [MulSemiringAction.toAlgHom_apply] at h
  rw [h, Ideal.absNorm_apply, Submodule.cardQuot_apply]

theorem frob_mul_inv_pow_mem_inertia {K E L : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Field L] [NumberField L] [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L] [IsGalois K L] [IsGalois E L] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (σ : Gal(L/E)) (hσ : IsArithFrobAt (𝓞 E) σ Q) (τ : Gal(L/K)) (hτ : IsArithFrobAt (𝓞 K) τ Q) :
    σ.restrictScalars K * (τ ^ (Q.under (𝓞 E)).inertiaDeg (𝓞 K))⁻¹ ∈
      Q.inertia Gal(L/K) := by
  set P := Q.under (𝓞 E)
  set p := Q.under (𝓞 K)
  set f := P.inertiaDeg (𝓞 K)
  set g := τ ^ f
  have hpP : P.under (𝓞 K) = p := Ideal.under_under (B := 𝓞 E) Q
  have hResidueCardEqPow : Nat.card (𝓞 E ⧸ P) = Nat.card (𝓞 K ⧸ p) ^ f := by
    have := Ideal.absNorm_pow_inertiaDeg (P.under (𝓞 K)) P
    rw [hpP] at this
    rw [← Submodule.cardQuot_apply, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      ← Ideal.absNorm_apply, ← this]
  have hQuotientTauPowSmul : ∀ (k : ℕ) (y : 𝓞 L), Ideal.Quotient.mk Q ((τ ^ k) • y) =
      (Ideal.Quotient.mk Q y) ^ (Nat.card (𝓞 K ⧸ p) ^ k) := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [pow_succ, mul_smul, ih, pow_succ, mul_comm (Nat.card (𝓞 K ⧸ p) ^ k), pow_mul]
      congr 1
      have := hτ.mk_apply y
      rw [MulSemiringAction.toAlgHom_apply] at this
      exact this
  have key : ∀ y : 𝓞 L, Ideal.Quotient.mk Q ((σ.restrictScalars K) • y) =
      Ideal.Quotient.mk Q (g • y) := by
    intro y
    have h1 := hσ.mk_apply y
    rw [MulSemiringAction.toAlgHom_apply] at h1
    have h2 : (σ.restrictScalars K) • y = σ • y := rfl
    rw [h2, h1, hQuotientTauPowSmul, hResidueCardEqPow]
  intro x
  have := key (g⁻¹ • x)
  rw [Ideal.Quotient.eq] at this
  simpa [mul_smul] using this

theorem isArithFrobAt_restrictNormal {K F L : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Field L] [NumberField L] [Algebra K F] [Algebra F L] [Algebra K L]
    [IsScalarTower K F L] [IsGalois K F] [IsGalois K L] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (σ : Gal(L/K)) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    IsArithFrobAt (𝓞 K) (σ.restrictNormal F) (Q.under (𝓞 F)) := by
  intro x
  rw [Ideal.under_under (B := 𝓞 F) Q]
  have h := hσ (algebraMap (𝓞 F) (𝓞 L) x)
  rw [Ideal.mem_under]
  have e : algebraMap (𝓞 F) (𝓞 L) ((MulSemiringAction.toAlgHom (𝓞 K) (𝓞 F) (σ.restrictNormal F)) x)
      = (MulSemiringAction.toAlgHom (𝓞 K) (𝓞 L) σ) (algebraMap (𝓞 F) (𝓞 L) x) := by
    apply RingOfIntegers.ext
    simp only [MulSemiringAction.toAlgHom_apply]
    exact AlgEquiv.restrictNormal_commutes σ F (x : F)
  rw [map_sub, map_pow, e]
  exact h

end

end RayNormReciprocity

end Deduction2
