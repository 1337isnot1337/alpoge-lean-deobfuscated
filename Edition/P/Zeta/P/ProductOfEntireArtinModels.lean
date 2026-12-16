/- Reading edition
P.M00764 · Does multiplying two entire Artin models add their character functions and orders?

In namespace ZetaTheory.ArtinHolomorphy3 (w920300.w842245, project-zeros), let K, L : Type be
number fields with [Algebra K L] (source line 14; [IsGalois K L] is not assumed). The sole
theorem entireModel_mul (w268272, source lines 16–23) shows that for arbitrary functions
φ, φ' : (L ≃ₐ[K] L) → ℂ, natural numbers m, m' : ℕ, and f, g : ℂ → ℂ satisfying
isEntireArtinModel φ m f and isEntireArtinModel φ' m' g (w064071, from P.M64843), the pointwise
product f * g satisfies isEntireArtinModel (φ + φ') (m + m') (f * g).

1. Entireness (source line 18). Differentiable.mul gives Differentiable ℂ (f * g) from hf.1 and
   hg.1.
2. Linearity of the log series (source lines 19–21). For 1 < s.re,
   ZetaTheory.LocalFactors.artinLogSeries_linear_sum (from P.M24581), applied on
   Finset.univ : Finset (Fin 2) with constant weights 1 : ℂ and ![φ, φ'], yields
     artinLogSeries (fun x => φ x + φ' x) s = artinLogSeries φ s + artinLogSeries φ' s.
   The helper hPhiAdd (w081924, line 21) unfolds (φ + φ') to fun x => φ x + φ' x by rfl.
3. Combining factors (source lines 22–23). Expanding (f * g) s = f s * g s via hf.2 and hg.2,
   applying hPhiAdd, Complex.exp_add, and pow_add, and closing by ring gives the required formula
   for Re s > 1.

Neither φ nor φ' needs to be a character or class function, and either or both of m, m' may be 0.

Small cases. Taking φ' = 0, m' = 0, and g = 1 recovers the original model f for (φ, m). Taking
φ = φ' = 0, m = 1, and m' = 2 multiplies s - 1 by (s - 1) ^ 2 to give (s - 1) ^ 3 for (0, 3).

Imported directly only by P.M94670 (outside all 56 entry trees).
-/

module

public import P.Zeta.A.ArtinEntireModelsAndRepInvariants
public import P.Zeta.A.ArtinLogSeriesAnalyticBounds

@[expose] public section

namespace ZetaTheory.ArtinHolomorphy3

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem entireModel_mul {φ φ' : (L ≃ₐ[K] L) → ℂ} {m m' : ℕ} {f g : ℂ → ℂ} (hf : isEntireArtinModel φ m f)
    (hg : isEntireArtinModel φ' m' g) : isEntireArtinModel (φ + φ') (m + m') (f * g) := by
  refine ⟨hf.1.mul hg.1, fun s hs => ?_⟩
  have h := ZetaTheory.LocalFactors.artinLogSeries_linear_sum (Finset.univ : Finset (Fin 2)) (fun _ => (1 : ℂ)) ![φ, φ'] hs
  simp only [Fin.sum_univ_two, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  have hPhiAdd : (φ + φ') = fun x => φ x + φ' x := rfl
  rw [Pi.mul_apply, hf.2 s hs, hg.2 s hs, hPhiAdd, h, Complex.exp_add, pow_add]
  ring

end

end ZetaTheory.ArtinHolomorphy3
