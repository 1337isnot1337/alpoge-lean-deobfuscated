/- Reading edition
P.M53651 · When does an entire continuation of an Artin Euler product give an entire Artin model?

In namespace ZetaTheory.ArtinHolomorphy3 (w920300.w842245, project-zeros),
entireModel_of_euler_product (w998290, source lines 16–29) bridges the Euler-product formulation
of Artin L-functions to isEntireArtinModel (w064071, from P.M64843). Let K, L : Type be number
fields with [Algebra K L] and [IsGalois K L] (source lines 14, 16), let V : Type be
finite-dimensional over ℂ, and let ρ : Representation ℂ (L ≃ₐ[K] L) V with
d = Module.finrank ℂ ρ.invariants. Given local factors P with IsEulerFactor2 ρ v (P v) (w969198,
from P.M58662) for every v : HeightOneSpectrum (𝓞 K), an entire f : ℂ → ℂ, and hEulerProd
(w728137, lines 19–21) asserting that for all s : ℂ with 1 < s.re,
  HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s / (s - 1) ^ d),
the theorem concludes isEntireArtinModel (representationTrace ρ) d f (w682963).

1. Entireness (source line 23). Reuses the hypothesis hf : Differentiable ℂ f directly.
2. Identifying the Euler product (source line 24). For 1 < s.re,
   LocalFactors.hasProd_inv_euler_factors_eq_exp (from P.M81545) shows the same family of inverse
   Euler factors has product Complex.exp (artinLogSeries (representationTrace ρ) s). Since ℂ is
   Hausdorff, HasProd.unique equates f s / (s - 1) ^ d with that exponential.
3. Clearing the denominator (source lines 25–29). Since 1 < s.re implies s ≠ 1,
   hSubOnePowNeZero (w713276) establishes (s - 1) ^ d ≠ 0 (including for d = 0, since
   (s - 1) ^ 0 = 1), and div_eq_iff yields f s = exp (artinLogSeries (representationTrace ρ) s)
   * (s - 1) ^ d.

Unlike P.M59052 and P.M00764, [IsGalois K L] is required here for the Euler-product identity in
P.M81545. Any valid family P satisfying IsEulerFactor2 works; the result does not depend on the
choice of prime Q or Frobenius element above each v.

Small cases. For V = 0, d = 0, P v z = 1, representationTrace ρ = 0, and f = 1 satisfies
1 = exp 0 * (s - 1) ^ 0. For any representation with ρ.invariants = ⊥ (such as the sign
representation of Gal(ℚ(√2)/ℚ)), d = 0 and f s directly equals the Euler product on Re s > 1.

Imported directly by P.M20033 and P.M94670 (outside all 56 entry trees).
-/

module

public import P.Zeta.A.ArtinEntireModelsAndRepInvariants
public import P.Zeta.A.ArtinEulerProductIdentity

@[expose] public section

namespace ZetaTheory.ArtinHolomorphy3

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem entireModel_of_euler_product [IsGalois K L] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ (L ≃ₐ[K] L) V)
    (P : HeightOneSpectrum (𝓞 K) → ℂ → ℂ) (hP : ∀ v, IsEulerFactor2 ρ v (P v)) (f : ℂ → ℂ)
    (hf : Differentiable ℂ f)
    (hEulerProd : ∀ s : ℂ, 1 < s.re →
      HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
        (f s / (s - 1) ^ Module.finrank ℂ ρ.invariants)) :
    isEntireArtinModel (representationTrace ρ) (Module.finrank ℂ ρ.invariants) f := by
  refine ⟨hf, fun s hs => ?_⟩
  have h2 := (hEulerProd s hs).unique (LocalFactors.hasProd_inv_euler_factors_eq_exp ρ P hP hs)
  have hSubOnePowNeZero : (s - 1) ^ Module.finrank ℂ ρ.invariants ≠ 0 := by
    refine pow_ne_zero _ (sub_ne_zero.mpr fun h => ?_)
    rw [h] at hs
    simp at hs
  rwa [div_eq_iff hSubOnePowNeZero] at h2

end

end ZetaTheory.ArtinHolomorphy3
