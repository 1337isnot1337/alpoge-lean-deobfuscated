/- Reading edition
Shows that an entire function whose quotient by (s−1)^d equals an Euler product of local
factors for Re s > 1 gives an entire Artin model, with d the invariant dimension.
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
