/- Reading edition
Combines uniformizer rescaling with logarithmic sums over number field places to obtain a
positive genus ideal bound with an explicit additive constant.
-/

import P.Arithmetic.C.CurveHeightHypothesisChain
import P.Arithmetic.N.NumberFieldEmbeddingDescent

namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V NumberField Module SmoothCurveData SmoothCurveData.WeightedCopyFamily.number_field_height_estimate ScaledFactorizations WithZero MilnorWood2
namespace HeightRescaling

section
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [hasGraphSizeBound K L] {x : Place2 K L} {τ u : L} {ρ : K}

omit [IsAlgClosed K] [hasGraphSizeBound K L] in
theorem order_inv_smul_uniformizer (hρ : ρ ≠ 0) (ou : x.ord2 u = 1) : x.ord2 (ρ⁻¹ • u) = 1 := by
  have u0 : u ≠ 0 := fun h => by simp [h, Place2.ord2] at ou
  rw [Algebra.smul_def, x.order_mul3 ((map_ne_zero _).2 (inv_ne_zero hρ)) u0, x.order_algebraMap, ou, zero_add]

theorem ev_div_smul (hTauVal2 : x.ord2 τ = 1) (ou : x.ord2 u = 1) : x.ev (τ / ρ⁻¹ • u) = x.ev (τ / u) * ρ := by
  have u0 : u ≠ 0 := fun h => by simp [h, Place2.ord2] at ou
  have hTauNe : τ ≠ 0 := fun h => by simp [h, Place2.ord2] at hTauVal2
  rw [Algebra.smul_def, map_inv₀, mul_comm, ← div_div, div_inv_eq_mul, x.ev_mul _ (valuation_constant_le_one x ρ),
    x.ev_eq_of_residue (f := algebraMap K L ρ) (a := ρ) (by simp)]
  rw [map_div₀, x.v_eq_sum_V u0, x.v_eq_sum_V hTauNe, hTauVal2, ou, div_self exp_ne_zero]

end

variable {E : Type} [Field E] [NumberField E]

theorem sum_infinite_log_nat (M : ℕ) : ∑ v : InfinitePlace E, v.mult * Real.log (v (M : E)) = finrank ℚ E * Real.log M := by
  simp only [InfinitePlace.map_natCast]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

theorem sum_log_scale_eq {M M' : ℕ} (hM : M ≠ 0) (hM' : M' ≠ 0) {μ : InfinitePlace E → E} {μ' : FinitePlace E → E}
    (h : ∀ v, μ v ≠ 0) (h' : ∀ v, μ' v ≠ 0) (fin : (Set.range μ').Finite) :
    ∑ v : InfinitePlace E, v.mult * Real.log (v (μ v * (M : E)⁻¹)) + ∑ᶠ v : FinitePlace E, Real.log (v (μ' v * M')) =
      ∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (μ' v)) -
        finrank ℚ E * (Real.log M + Real.log M') := by
  have n : (M : E) ≠ 0 := Nat.cast_ne_zero.2 hM
  have n' : (M' : E) ≠ 0 := Nat.cast_ne_zero.2 hM'
  have e : ∀ v : InfinitePlace E, Real.log (v (μ v * (M : E)⁻¹)) = Real.log (v (μ v)) - Real.log (v M) := fun v => by
    rw [map_mul, map_inv₀, ← div_eq_mul_inv,
      Real.log_div (InfinitePlace.pos_iff.2 (h v)).ne' (InfinitePlace.pos_iff.2 n).ne']
  have e' : ∀ v : FinitePlace E, Real.log (v (μ' v * M')) = Real.log (v (μ' v)) + Real.log (v M') := fun v => by
    rw [map_mul, Real.log_mul (FinitePlace.pos_iff.2 (h' v)).ne' (FinitePlace.pos_iff.2 n').ne']
  have := sum_log_places_eq_zero9 n'
  simp only [e, e', mul_sub, Finset.sum_sub_distrib]
  rw [finsum_add_distrib (finiteSupport_log_place_of_finite_range fin h') (finiteSupport_log_place_of_finite_range Set.finite_range_const fun _ => n')]
  rw [sum_infinite_log_nat] at this ⊢
  linarith

theorem finite_places_ne_one_of_finite_range {ν : FinitePlace E → E} (fin : (Set.range ν).Finite) (h : ∀ v, ν v ≠ 0) :
    {v : FinitePlace E | v (ν v) ≠ 1}.Finite :=
  (finiteSupport_log_place_of_finite_range fin h).subset fun v hNeOne => Real.log_ne_zero_of_pos_of_ne_one (FinitePlace.pos_iff.2 (h v)) hNeOne

end HeightRescaling
open HeightRescaling

theorem positive_genus_ideal_bound (h : WithTwistedDisks) : CurveHeightHypotheses.IsAdapted4 := by
  classical
  intro N hN
  refine ⟨Real.log (8 * N ^ 5 : ℕ) + Real.log (N ^ 3 : ℕ), ?_⟩
  intro K L _ _ _ _ _ _ F _ _ _ _ A I ψ g m x y τ T H hg hm hA ap hI hT ⟨s, hs⟩
  subst hm
  have M0 : 8 * N ^ 5 ≠ 0 := by positivity
  have hNCubeNe : N ^ 3 ≠ 0 := by positivity
  obtain ⟨s₁, h₁⟩ := h.pointBounds2 K L F A ψ _ x y τ hA ap
  choose! s₂ h₂ using fun (ρ : K) (hρ : ρ ≠ 0) (Δ : QuadraticRecursion K L) (hDeltaMem10 : Δ ∈ T) => h.matrixBounds K L F A ψ g _ x y τ
    (ρ⁻¹ • Δ.u) (fun k => ρ ^ k • Δ.z k) hA ap (order_inv_smul_uniformizer hρ (hT Δ hDeltaMem10).1.ord)
  obtain ⟨E, _, _, _, σ, sub⟩ := exists_numberField_containing F
    ((s ∪ s₁) ∪ (T.biUnion (s₂ ((8 * N ^ 5 : ℕ) : K)⁻¹) ∪ T.biUnion (s₂ (N ^ 3 : ℕ))))
  simp only [Finset.coe_union, Set.union_subset_iff, Finset.coe_biUnion, Set.iUnion₂_subset_iff] at sub
  obtain ⟨μ, μ', hμ, hμ', le⟩ := hs E σ sub.1.1
  obtain ⟨χ, inj, hχ⟩ := h₁ E σ sub.1.2
  have fin := finite_range_of_finset (σ : E →+* K) T (fun Δ => x.ev (τ / Δ.u)) fun v => (hμ' v).imp fun _ h => ⟨h.1, h.2.1⟩
  have d : ∀ v : InfinitePlace E, ∃ ι, IsTwistedSmoothFormDisk g χ v.1 ι (μ v * ((8 * N ^ 5 : ℕ) : E)⁻¹) := fun v => by
    obtain ⟨Δ, hDeltaMem10, e, φ, hφ, w⟩ := hμ v
    refine h₂ _ (inv_ne_zero (Nat.cast_ne_zero.2 M0)) Δ hDeltaMem10 E σ χ _ _ {a | ‖φ a‖ ≤ 1} (sub.2.1 Δ hDeltaMem10) hχ ?_
      (fun a m => (hφ a).ge.trans m)
      ((h.infiniteDepthScaling K L g _ N x y Δ _ hg hN ap (hT Δ hDeltaMem10).1).2 φ (by push_cast; rfl) (hT Δ hDeltaMem10).2 w)
    rw [ev_div_smul hA.param (hT Δ hDeltaMem10).1.ord, map_mul, map_inv₀, map_natCast, ← e, RingHom.coe_coe]
  have d' : ∀ v : FinitePlace E, ∃ ι, IsTwistedSmoothFormDisk g χ v.1 ι (μ' v * (N ^ 3 : ℕ)) := fun v => by
    obtain ⟨Δ, hDeltaMem10, e, W, hW, w⟩ := hμ' v
    refine h₂ _ (Nat.cast_ne_zero.2 hNCubeNe) Δ hDeltaMem10 E σ χ _ _ W.toSubring (sub.2.2 Δ hDeltaMem10) hχ ?_ (fun a m => (hW a).1 m)
      ((h.infiniteDepthScaling K L g _ N x y Δ _ hg hN ap (hT Δ hDeltaMem10).1).1 W.toSubring (by push_cast; rfl) w)
    rw [ev_div_smul hA.param (hT Δ hDeltaMem10).1.ord, map_mul, map_natCast, ← e, RingHom.coe_coe]
  refine ⟨E, _, inferInstance, _, χ, _, _, inj, fun i f m => σ.injective ?_, d, d', finite_places_ne_one_of_finite_range
    ((fin.image (· * ((N ^ 3 : ℕ) : E))).subset ?_) fun v => (d' v).elim fun _ e => e.1, ?_⟩
  · exact ((hχ i f).trans (((y i).ev_eq_zero_iff_lt_one (hI f m i).le).2 (hI f m i))).trans (map_zero σ).symm
  · rintro _ ⟨v, rfl⟩
    exact ⟨_, ⟨v, rfl⟩, rfl⟩
  rw [sum_log_scale_eq M0 hNCubeNe (fun v => (d v).elim fun _ e => left_ne_zero_of_mul e.1)
    (fun v => (d' v).elim fun _ e => left_ne_zero_of_mul e.1) fin, ← mul_assoc, ← Nat.cast_mul, mul_comm (finrank F E),
    finrank_mul_finrank]
  linarith

end ArithmeticCore.Pipeline.CurveHeightHypotheses
