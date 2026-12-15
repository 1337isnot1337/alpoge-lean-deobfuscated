/- Reading edition
Shows that the derivative ratio of two uniformizers is regular with the same residue as
their ratio and normalizes finite families to realize prescribed residues.
-/

import P.Arithmetic.C.CurveHeightHypothesisChain

noncomputable section
namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V WithZero SmoothCurveData SmoothCurveData.WeightedCopyFamily SmoothCurveData.MainAssembly Localization5
open scoped Classical

namespace DerivativeResidues
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed K] [hasGraphSizeBound K L] (x : Place2 K L)

theorem eval_iterate_bind {f : L} (h : x.1 f ≤ 1) (n : ℕ) : x.ev (f ^ n) = x.ev f ^ n := by
  obtain ⟨φ, e⟩ := x.exists_residue_ring_hom
  exact (e (⟨f, h⟩ ^ n)).symm.trans ((map_pow φ _ n).trans (congrArg (· ^ n) (e ⟨f, h⟩)))

theorem deriv_ratio_regular_and_ev_eq {d : Derivation K L L} (d0 : d ≠ 0) {τ u : L} (hτ : x.ord2 τ = 1) (hu : x.ord2 u = 1) :
    x.1 (d τ / d u) ≤ 1 ∧ x.ev (d τ / d u) = x.ev (τ / u) := by
  obtain ⟨u0, hUVal⟩ := ne_zero_and_val_eq_of_order_one x hu
  obtain ⟨du, hDuSpec⟩ := deriv_uniformizer_ne_zero_and_val_eq d0 x hu
  have hRatioLe : x.1 (τ / u) ≤ 1 := by
    rw [map_div₀, (ne_zero_and_val_eq_of_order_one x hτ).2, hUVal]
    exact div_self_le_one _
  have e : d τ / d u = τ / u + u * (d (τ / u) / d u) := by
    have : d τ = d (τ / u * u) := by rw [div_mul_cancel₀ _ u0]
    rw [this, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_div, mul_div_cancel_right₀ _ du, mul_div_assoc]
  have s : x.1 (u * (d (τ / u) / d u)) < 1 := by
    rw [map_mul]
    refine mul_lt_one_of_lt_of_le ((x.order_pos_iff_valuation_lt_one u0).1 (by omega)) ?_
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 du)), hDuSpec]
    exact valuation_derivation_le_uniformizer d x hRatioLe
  rw [e, x.ev_add hRatioLe s.le, (x.ev_eq_zero_iff_lt_one s.le).2 s, add_zero]
  exact ⟨x.1.map_add_le hRatioLe s.le, rfl⟩

theorem exists_normalizer {n : ℕ} {A : Fin n → L} {a : Fin n → K} (h : GoodReductionCriterion2 x.1.valuationSubring A a) {i : Fin n}
    (hi : ∀ i', x.1.valuationSubring.valuation (A i') ≤ x.1.valuationSubring.valuation (A i)) :
    ∃ μ, x.1 (μ * A i) = 1 ∧ ∀ i', x.1 (μ * A i') ≤ 1 ∧ x.ev (μ * A i') = a i' := by
  obtain ⟨a0, μ, hμ⟩ := h
  have q := x.1.isEquiv_valuation_valuationSubring
  have k : ∀ i', x.1 (μ * A i') ≤ 1 ∧ x.ev (μ * A i') = a i' := fun i' =>
    have := q.lt_one_iff_lt_one.2 (hμ i')
    ⟨val_le_one_of_sub_constant_lt_one x this, x.ev_eq_of_residue this⟩
  obtain ⟨i', h'⟩ := Function.ne_iff.1 a0
  refine ⟨μ, le_antisymm (k i).1 ?_, k⟩
  have : 1 ≤ x.1 (μ * A i') := not_lt.1 fun c => h' ((k i').2.symm.trans ((x.ev_eq_zero_iff_lt_one c.le).2 c))
  refine this.trans ?_
  rw [map_mul, map_mul]
  exact mul_le_mul' le_rfl ((q _ _).2 (hi i'))

end DerivativeResidues
open DerivativeResidues

theorem residue_comparison_of_normalization (_h : WithUniformBound) : CurveHeightHypotheses.heightRelationTransfer := by
  intro K L _ _ _ _ _ _ Φ d S x τ a b hτ ⟨t0, i₀, j₀, hi, hj, e⟩ hChannel hChannelSide
  obtain ⟨μ, μ1, hμ⟩ := exists_normalizer x hChannel hi
  obtain ⟨ν, hNuSpec, hν⟩ := exists_normalizer x hChannelSide hj
  have d0 : d ≠ 0 := fun c => t0 (by simp [c])
  have hNuNeZero : ν ≠ 0 := fun c => by simp [c] at hNuSpec
  rw [← map_pow, ← map_mul] at e
  have e' := x.1.isEquiv_valuation_valuationSubring.eq_iff.2 e
  have one : x.1 (d τ ^ Φ.k * μ / ν) = 1 := by
    have : x.1 (d τ ^ Φ.k * μ / ν) * x.1 (ν * S.B j₀) = 1 := by
      rw [← map_mul, ← mul_assoc, div_mul_cancel₀ _ hNuNeZero, mul_right_comm, map_mul, ← e', ← map_mul, mul_comm, μ1]
    rwa [hNuSpec, mul_one] at this
  refine ⟨x.ev (d τ ^ Φ.k * μ / ν), fun c => ((x.ev_eq_zero_iff_lt_one one.le).1 c).ne one, ?_⟩
  rintro u β hu ⟨i, a0, hEntries⟩
  refine ⟨i, fun j => ⟨_, (hEntries j).2, ?_⟩⟩
  obtain ⟨r, hRSpec⟩ := deriv_ratio_regular_and_ev_eq x d0 hτ hu
  have du := (deriv_uniformizer_ne_zero_and_val_eq d0 x hu).1
  have p1 : x.1 (d u ^ Φ.k * S.B j / S.A i * (μ * S.A i)) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' (hEntries j).1 (hμ i).1
  have p2 : x.1 ((d τ / d u) ^ Φ.k) ≤ 1 := by rw [map_pow]; exact pow_le_one' r _
  rw [← (hν j).2, ← (hμ i).2, ← hRSpec, ← eval_iterate_bind x r, ← x.ev_mul one.le (hν j).1, ← x.ev_mul (hEntries j).1 (hμ i).1,
    ← x.ev_mul p1 p2]
  congr 1
  rw [div_pow]
  field_simp

end ArithmeticCore.Pipeline.CurveHeightHypotheses
