/- Reading edition
P.M59052 · Is an entire Artin model unique, and is its analytic order finite everywhere?

In namespace ZetaTheory.ArtinHolomorphy3 (w920300.w842245, project-zeros), let K, L : Type be
number fields with [Algebra K L] (source line 13; [IsGalois K L] is not assumed). Recall from
P.M64843 that isEntireArtinModel φ m f (w064071), for arbitrary φ : (L ≃ₐ[K] L) → ℂ and m : ℕ,
means Differentiable ℂ f and f s = Complex.exp (artinLogSeries φ s) * (s - 1) ^ m whenever
1 < s.re. Note φ need not be a representation trace or a class function.

1. Uniqueness (entireModel_unique, w685783, source lines 15–20). If f and g both satisfy
   isEntireArtinModel φ m (for the same φ and m), they agree on the open half-plane
   {s : ℂ | 1 < s.re}, which is a neighborhood of 2 : ℂ (lines 17–18). Since both are entire
   and hence analytic at every point of ℂ, AnalyticOnNhd.eq_of_eventuallyEq gives f = g
   everywhere (lines 19–20).
2. Finite analytic order (analyticOrder_ne_top_of_ne_zero, v796581, source lines 22–29). Given
   isEntireArtinModel φ m f and any s₀ : ℂ, evaluating at s = 2 (lines 24–26) gives f 2 ≠ 0
   because Complex.exp _ ≠ 0 and (2 - 1 : ℂ) ^ m ≠ 0 (including for m = 0). Thus
   analyticOrderAt f 2 ≠ ⊤ (line 27; otherwise f would vanish near 2, hence at 2). Since f is
   analytic on the preconnected set Set.univ : Set ℂ, analyticOrderAt f s₀ ≠ ⊤ for every s₀
   (lines 28–29).

Because analyticOrderAt takes values in ℕ∞, finite order means f does not vanish identically on
any neighborhood of s₀ (so .toNat recovers its exact integer vanishing order); f may still vanish
at s₀, e.g. at s₀ = 1 when m > 0. Neither theorem asserts existence of an entire model.

Small cases. For φ = 0 and m = 0, artinLogSeries 0 = 0 and the unique entire model is f s = 1,
with analyticOrderAt f s₀ = 0 ≠ ⊤ everywhere. For φ = 0 and m = 2, the unique entire model is
f s = (s - 1) ^ 2, with f 2 = 1 ≠ 0, order 2 at s₀ = 1, and order 0 for s₀ ≠ 1.

Imported directly only by P.M94670 (outside all 56 entry trees).
-/

module

public import P.Zeta.A.ArtinEntireModelsAndRepInvariants

@[expose] public section

namespace ZetaTheory.ArtinHolomorphy3

noncomputable section

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem entireModel_unique {φ : (L ≃ₐ[K] L) → ℂ} {m : ℕ} {f g : ℂ → ℂ} (hf : isEntireArtinModel φ m f)
    (hg : isEntireArtinModel φ m g) : f = g := by
  have hU : ∀ᶠ s in nhds (2 : ℂ), 1 < s.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show (1 : ℝ) < (2 : ℂ).re; norm_num)
  exact AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hf.1.analyticAt z)
    (fun z _ => hg.1.analyticAt z) (hU.mono fun s hs => (hf.2 s hs).trans (hg.2 s hs).symm)

theorem analyticOrder_ne_top_of_ne_zero {φ : (L ≃ₐ[K] L) → ℂ} {m : ℕ} {f : ℂ → ℂ} (hf : isEntireArtinModel φ m f)
    (s₀ : ℂ) : analyticOrderAt f s₀ ≠ ⊤ := by
  have h2 : f 2 ≠ 0 := by
    rw [hf.2 2 (by norm_num)]
    exact mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero _ (by norm_num))
  have h2t : analyticOrderAt f 2 ≠ ⊤ := fun h => h2 (analyticOrderAt_eq_top.1 h).self_of_nhds
  exact AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected (U := Set.univ)
    (fun z _ => hf.1.analyticAt z) isPreconnected_univ (Set.mem_univ _) (Set.mem_univ _) h2t

end

end ZetaTheory.ArtinHolomorphy3
