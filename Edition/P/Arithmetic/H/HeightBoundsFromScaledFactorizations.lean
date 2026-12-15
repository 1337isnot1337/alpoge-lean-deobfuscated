/- Reading edition
Descends scaled factorizations through field embeddings and derives a bound involving the
normalized difference of logarithmic heights and an additive 2 log N.
-/

import P.Arithmetic.C.CurveHeightHypothesisChain
import P.Arithmetic.N.NumberFieldEmbeddingDescent

namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open NumberField Module Height SmoothCurveData SmoothCurveData.WeightedCopyFamily Localization5 ScaledFactorizations
namespace ScaledFactorizations

theorem le_of_map_le {E K : Type} [Field E] [Field K] (σ : E →+* K) {n k : ℕ} {b : Fin n → E} {l a μ : E} {s : Set K}
    (hk : 0 < k) (hb : b ≠ 0) (hl : l ≠ 0) (H : ∀ j, ∃ G ∈ s, σ l * σ (b j) = G * σ a * σ μ ^ k) :
    μ ≠ 0 ∧ ∀ j, ∃ G, σ G ∈ s ∧ l * b j ^ 1 = G * a ^ 1 * μ ^ k := by
  simp only [mul_assoc, ← map_pow, ← map_mul, pow_one] at H ⊢
  have ne : a * μ ^ k ≠ 0 := fun z => by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hb
    obtain ⟨G, -, e⟩ := H j
    rw [z, map_zero, mul_zero, map_eq_zero] at e
    exact mul_ne_zero hl hj e
  refine ⟨fun z => ne (by rw [z, zero_pow hk.ne', mul_zero]), fun j => ⟨_, ?_, (div_mul_cancel₀ _ ne).symm⟩⟩
  obtain ⟨G, m, e⟩ := H j
  rwa [map_div₀, e, mul_div_cancel_right₀ _ ((map_ne_zero σ).2 ne)]

end ScaledFactorizations

theorem height_bound_of_scaled_factorizations (_h : WithHeightRelation) : CurveHeightHypotheses.heightBoundFromRelations := by
  classical
  intro K L _ _ _ _ _ _ F _ _ _ _ g m n n' k N x y τ T a b l hk ha hb hl H
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.trans ℚ F K
  refine ⟨insert l (T.image (fun Δ => x.ev (τ / Δ.u)) ∪ Finset.univ.image fun i => algebraMap F K (finBasis ℚ F i)),
    fun E _ _ σ hs => ?_⟩
  obtain ⟨ι, hι⟩ := exists_embedding_lift (algebraMap F K) σ fun i => hs (by simp)
  obtain ⟨l, rfl⟩ := hs (Finset.mem_insert_self _ _)
  have hl' : l ≠ 0 := (map_ne_zero σ).1 hl
  have key : ∀ β : ℕ+ → Set K, IsHomogeneousGauge β → ∃ μ : E, (∃ Δ ∈ T, σ μ = x.ev (τ / Δ.u) ∧ Δ.SupportedIn g x y (β N)) ∧ μ ≠ 0 ∧
      ∃ i, ∀ j, ∃ G, σ G ∈ β N ∧ l * (ι ∘ b) j ^ 1 = G * (ι ∘ a) i ^ 1 * μ ^ k := fun β hβ => by
    obtain ⟨Δ, hDelta32, w, i, e⟩ := H β hβ
    obtain ⟨μ, hμ⟩ := hs (a := x.ev (τ / Δ.u))
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hDelta32)))
    have := le_of_map_le σ (a := (ι ∘ a) i) (μ := μ) (s := β N) hk (WeightedHeightComparison.comp_ringHom_ne_zero ι hb) hl'
      (by simpa only [Function.comp_apply, hι, hμ] using e)
    exact ⟨μ, ⟨Δ, hDelta32, hμ, w⟩, this.1, i, this.2⟩
  choose χ hχ using fun v : InfinitePlace E => WeightedHeightComparison.exists_embedding_extension σ v.embedding
  choose W hW using extend2 σ
  choose μ hμ hMuNe10 hm using fun v => key _ ((copy_family_assembly.weightProperties K).2.1 (χ v))
  choose μ' hμ' hMuSpec6 hm' using fun v => key _ ((copy_family_assembly.weightProperties K).1 (W v))
  have hNormEmbedding : ∀ v a, ‖χ v (σ a)‖ = v a := fun v a => by rw [hχ, InfinitePlace.norm_embedding_eq]
  refine ⟨μ, μ', fun v => ?_, fun v => ?_, ?_⟩
  · obtain ⟨Δ, hDelta32, e, w⟩ := hμ v
    exact ⟨Δ, hDelta32, e, χ v, hNormEmbedding v, w⟩
  · obtain ⟨Δ, hDelta32, e, w⟩ := hμ' v
    exact ⟨Δ, hDelta32, e, W v, hW v, w⟩
  have := copy_family_assembly.comparison9 E _ _ 1 k N (ι ∘ b) (ι ∘ a) l μ μ' one_pos N.pos (WeightedHeightComparison.comp_ringHom_ne_zero ι hb)
    (WeightedHeightComparison.comp_ringHom_ne_zero ι ha) hl'
    (finite_range_of_finset σ T (fun Δ => x.ev (τ / Δ.u)) fun v => (hμ' v).imp fun _ h => ⟨h.1, h.2.1⟩)
    (fun v => ⟨hMuNe10 v, (hm v).imp fun i h j => (h j).imp fun G e => ⟨(hNormEmbedding v G).ge.trans e.1, e.2⟩⟩)
    fun v => ⟨hMuSpec6 v, (hm' v).imp fun i h j => (h j).imp fun G e => ⟨(hW v _).1 (by
      rw [map_mul, map_natCast]; exact e.1), e.2⟩⟩
  simp only [WeightedHeightComparison.logHeight_comp_embedding, Nat.cast_one, one_mul] at this
  have p : (0 : ℝ) < finrank ℚ E := Nat.cast_pos.2 finrank_pos
  have p' : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have q : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have r : 0 ≤ finrank ℚ E * Real.log (N : ℕ) := mul_nonneg p.le (Real.log_natCast_nonneg _)
  refine le_of_mul_le_mul_left ?_ (one_pos.trans_le q)
  have e : (k : ℝ) * (finrank ℚ E * ((logHeight a - logHeight b) / (k * finrank ℚ F) + 2 * Real.log (N : ℕ))) =
      finrank ℚ E * (logHeight a / finrank ℚ F) - finrank ℚ E * (logHeight b / finrank ℚ F) +
        k * (2 * (finrank ℚ E * Real.log (N : ℕ))) := by field_simp
  rw [e]
  nlinarith

end ArithmeticCore.Pipeline.CurveHeightHypotheses
