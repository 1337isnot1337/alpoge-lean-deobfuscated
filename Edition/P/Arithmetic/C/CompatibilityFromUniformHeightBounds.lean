/- Reading edition
Combines monotonicity of the height bound with a characterization of polynomial roots
under field embeddings to derive compatibility from uniform bounds.
-/

import P.Arithmetic.C.CurveHeightHypothesisChain
import P.Arithmetic.D.DerivationRatiosAndHeightCompatibility

noncomputable section
namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V Module Polynomial Height
open SmoothCurveData SmoothCurveData.WeightedCopyFamily SmoothCurveData.MainAssembly Localization5

namespace DerivationRatioComparison

theorem mono {K L : Type} [Field K] [Field L] [Algebra K L] {g m N : ℕ} {x : Place2 K L} {y : Fin m → Place2 K L} {τ : L}
    {T : Finset (QuadraticRecursion K L)} {h h' : ℝ} (H : hasSmallHeightValues g x y τ T N h) (le : h ≤ h') : hasSmallHeightValues g x y τ T N h' := by
  obtain ⟨s, hs⟩ := H
  refine ⟨s, fun E _ _ σ hσ => ?_⟩
  obtain ⟨μ, μ', h₁, h₂, h₃⟩ := hs E σ hσ
  exact ⟨μ, μ', h₁, h₂, h₃.trans (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _))⟩

theorem aeval_eq_zero_iff_eq_mapped_root {F E K : Type} [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K] (ψ : E →ₐ[F] K) {f : F[X]}
    {n : ℕ} {α : Fin n → E} (h : f.map (algebraMap F E) = ∏ i, (Polynomial.X - C (α i))) (a : K) :
    aeval a f = 0 ↔ ∃ i, a = ψ (α i) := by
  have e : aeval a f = eval₂ (ψ : E →+* K) a (f.map (algebraMap F E)) := by
    rw [eval₂_map, ψ.comp_algebraMap, aeval_def]
  rw [e, h, eval₂_finsetProd, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

end DerivationRatioComparison
open DerivationRatioComparison

theorem compatibility_of_uniform_bounds (h : FullHypotheses2) : CurveHeightHypotheses.DiscsHypothesis := by
  intro g m hyp Φ₀ ν ν' s r k hBound pos hSpec
  let Φ : WeilFamily2 := ⟨Φ₀, ν, ν', s, r, k, hBound, pos, hSpec⟩
  obtain ⟨N, hN⟩ := h.bounded6 Φ g m hyp
  obtain ⟨c₁, hc₁⟩ := h.lineFamilyEstimates2 N N.pos
  obtain ⟨c₂, hc₂⟩ := h.pencilEstimates N N.pos
  refine ⟨2 * Real.log N + max c₁ c₂, fun F _ _ P w hg hw => ?_⟩
  let K := AlgebraicClosure F
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.trans ℚ F K
  obtain ⟨L, _, _, _, ι, x, y, d, S, E, _, _, σ, a, b, param2, top, low, size, hCompat, hCond, e⟩ := h.productCompatibility Φ m F K P w hw
  obtain ⟨T, good, hT⟩ := hN K L d S x y (param2.genus2.trans hg) top param2.pairwise_first_rows_independent low
  have coefficientVariation : ∀ τ, x.ord2 τ = 1 → ∀ c ≤ max c₁ c₂,
      hasSmallHeightValues g x y τ T N (w + (2 * Real.log N + max c₁ c₂) - c) := fun τ hτ c hc => by
    obtain ⟨l, hlCond, hl⟩ := h.massBound4 K L Φ d S x τ _ _ hτ (size τ hτ) hCompat hCond
    let : Algebra E K := σ.toAlgebra
    have : Algebra.IsAlgebraic E K := .tower_top (K := ℚ) E
    refine mono (h.transferMono K L E g m _ _ Φ.k N x y τ T a b l pos (Localization5.DerivationRatioComparison.ne_zero6 hCompat.1) (Localization5.DerivationRatioComparison.ne_zero6 hCond.1) hlCond
      fun β hβ => ?_) (by rw [← e]; linarith)
    obtain ⟨Δ, hΔ, wi, hWi⟩ := hT β hβ
    exact ⟨Δ, hΔ, wi, hl _ _ (good Δ hΔ).1.ord hWi⟩
  refine ⟨fun E' _ _ _ u f n α hu hf => ?_, fun j I interp2 hj hI => ?_⟩
  · obtain ⟨z, mem, ord, inj, root⟩ := h.rootExistence K L F P ι m x y u f param2 hu
    obtain rfl : g = 0 := hg.symm.trans z
    have : Algebra.IsAlgebraic F E' := Algebra.IsAlgebraic.tower_top (K := ℚ) F
    let ψ : E' →ₐ[F] K := IsAlgClosed.lift
    let : Algebra E' K := ψ.toRingHom.toAlgebra
    have : Algebra.IsAlgebraic E' K := .tower_top (K := ℚ) E'
    have o : x.ord2 (ι u)⁻¹ = 1 := by rw [← zpow_neg_one, x.order_zpow2, ord]; rfl
    have two : ∃ i i', α i ≠ α i' := by
      obtain ⟨i, hi⟩ := (aeval_eq_zero_iff_eq_mapped_root ψ hf _).1 ((root _).2 ⟨⟨0, by omega⟩, rfl⟩)
      obtain ⟨i', hi'⟩ := (aeval_eq_zero_iff_eq_mapped_root ψ hf _).1 ((root _).2 ⟨⟨1, by omega⟩, rfl⟩)
      exact ⟨i, i', fun c => zero_ne_one (congrArg Fin.val (inj (hi.trans (c ▸ hi'.symm))))⟩
    have := hc₁ K L E' m n x y (ι u) T _ α mem ord param2.pairwise_first_rows_independent two
      (fun i => (root _).1 ((aeval_eq_zero_iff_eq_mapped_root ψ hf _).2 ⟨i, rfl⟩))
      (fun Δ hΔ => (good Δ hΔ).1) (coefficientVariation _ o c₁ (le_max_left _ _))
    rwa [sub_add_cancel] at this
  · obtain ⟨ψ, τ, ring, deg, hSpec2⟩ := h.coefficientVanishing K L F P ι m x y j I param2 hj hI
    subst hg
    have := hc₂ K L F _ I ψ _ m x y τ T _ interp2 deg ring param2.pairwise_first_rows_independent hSpec2 good (coefficientVariation τ ring.param c₂ (le_max_right _ _))
    rwa [sub_add_cancel] at this

end ArithmeticCore.Pipeline.CurveHeightHypotheses
