/- Reading edition
Proves for nonzero ρ in a number field that the sum of finite-place orders times log prime
norms equals the sum of log ‖σρ‖ over complex embeddings, via finite product logarithms.
-/

module
public import P.Consequences.E.EmbeddingSumOverInfinitePlacesPart3
public import P.Consequences.F.FinitePlaceLogsAndVanishingOrdersPart2

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module

private theorem log_finprod_eq_finsum_log {α : Type*} {g : α → ℝ} (hg : g.HasFiniteMulSupport)
    (hpos : ∀ a, 0 < g a) : log (∏ᶠ a, g a) = ∑ᶠ a, log (g a) := by
  have hs : Function.mulSupport g ⊆ (hg.toFinset : Set α) := by
    simp [Function.mulSupport]
  rw [finprod_eq_prod_of_mulSupport_subset g hs,
    finsum_eq_sum_of_support_subset (fun a ↦ log (g a)) (s := hg.toFinset) ?_]
  · exact log_prod fun a _ ↦ (hpos a).ne'
  · intro a ha
    apply hs
    intro h1
    exact ha (by simp [h1])

private theorem finprod_pos_of_finite_mul_support {α : Type*} {g : α → ℝ} (hg : g.HasFiniteMulSupport)
    (hpos : ∀ a, 0 < g a) : 0 < ∏ᶠ a, g a := by
  have hs : Function.mulSupport g ⊆ (hg.toFinset : Set α) := by
    simp [Function.mulSupport]
  rw [finprod_eq_prod_of_mulSupport_subset g hs]
  exact Finset.prod_pos fun a _ ↦ hpos a

theorem finsum_order_log_norm_eq_sum_log_abs {L : Type} [Field L] [NumberField L] {ρ : L} (hρ : ρ ≠ 0) :
    ∑ᶠ v : HeightOneSpectrum (𝓞 L), (projectiveVanishingOrder v ρ : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) =
      ∑ σ : L →+* ℂ, log ‖σ ρ‖ := by
  have hinf : ∀ v : InfinitePlace L, 0 < v ρ := fun v ↦ v.pos_iff.mpr hρ
  have hfin : ∀ w : FinitePlace L, 0 < w ρ := fun w ↦ (w.pos_iff).mpr hρ
  have h := congrArg log (prod_abs_eq_one hρ)
  rw [log_one, log_mul (Finset.prod_pos fun v _ ↦ pow_pos (hinf v) _).ne'
    (finprod_pos_of_finite_mul_support (FinitePlace.hasFiniteMulSupport hρ) hfin).ne',
    log_prod fun v _ ↦ (pow_pos (hinf v) _).ne',
    log_finprod_eq_finsum_log (FinitePlace.hasFiniteMulSupport hρ) hfin, finsum_finite_place_eq_finsum_height_one] at h
  simp_rw [log_pow] at h
  rw [sum_embeddings_eq_sum_infinitePlaces_mult2 log ρ]
  have hf : ∑ᶠ v : HeightOneSpectrum (𝓞 L), log (FinitePlace.mk v ρ) =
      -∑ᶠ v : HeightOneSpectrum (𝓞 L), (projectiveVanishingOrder v ρ : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
    rw [← finsum_neg_distrib]
    exact finsum_congr fun v ↦ by rw [log_finite_place_eq_neg_order_mul_log hρ v, neg_mul]
  rw [hf] at h
  linarith

end ArithmeticResults
