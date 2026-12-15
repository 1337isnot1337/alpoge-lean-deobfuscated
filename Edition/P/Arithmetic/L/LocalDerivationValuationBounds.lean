/- Reading edition
Bounds logarithmic derivatives using a uniformizer, derives local derivative estimates
from an attained valuation bound, and establishes product compatibility under the supplied
hypotheses.
-/

import P.Arithmetic.C.CurveHeightHypothesisChain
import P.Arithmetic.C.CurveBaseChangeAndPoleSpaces
import P.Arithmetic.D.DerivationRatiosAndHeightCompatibility

noncomputable section
namespace ArithmeticCore.Pipeline.CurveHeightHypotheses
open coordinateData.V Module IntermediateField CategoryTheory AlgebraicGeometry WithZero
open SmoothCurveData SmoothCurveData.WeightedCopyFamily SmoothCurveData.MainAssembly Localization5 Descent3

namespace LocalDerivationBounds

section
variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [hasGraphSizeBound K L]

theorem logarithmic_bound (d : Derivation K L L) (P : Place2 K L) (v : L) : P.1 (d v / v) ≤ P.1 (d P.u / P.u) := by
  by_cases v0 : v = 0
  · simp [v0]
  obtain ⟨u1, -, u0⟩ := P.uniformizer_spec
  obtain ⟨w, n, hw, rfl⟩ : ∃ (w : L) (n : ℤ), P.1 w = 1 ∧ v = w * P.u ^ n := by
    refine ⟨v / P.u ^ P.ord2 v, P.ord2 v, ?_, (div_mul_cancel₀ _ (zpow_ne_zero _ u0)).symm⟩
    rw [map_div₀, map_zpow₀, u1, P.v_eq_sum_V v0, ← exp_zsmul]
    simp
  have hWNeZero : w ≠ 0 := left_ne_zero_of_mul v0
  have e : d (w * P.u ^ n) / (w * P.u ^ n) = algebraMap K L n * (d P.u / P.u) + d w / w := by
    rw [d.leibniz, d.leibniz_zpow, zpow_sub_one₀ u0]
    simp only [smul_eq_mul, zsmul_eq_mul, map_intCast]
    field_simp
  rw [e]
  refine P.1.map_add_le ?_ ?_
  · rw [map_mul]
    exact mul_le_of_le_one_left' (valuation_constant_le_one P _)
  · rw [map_div₀, hw, div_one, map_div₀, le_div_iff₀ ((P.1.pos_iff).2 u0)]
    exact (mul_le_of_le_one_right' (valuation_uniformizer_lt_one P).le).trans (valuation_derivation_le_uniformizer d P hw.le)

theorem derivation_valuation_bounds {d : Derivation K L L} (hd : d ≠ 0) (P : Place2 K L) {κ a : L} (hRatioNe3 : κ / a ≠ 0)
    (m : a ∈ P.1.valuationSubring)
    (h₁ : ∀ f ∈ P.1.valuationSubring, P.1.valuationSubring.valuation (d f) ≤ P.1.valuationSubring.valuation κ)
    (h₂ : ∃ f ∈ P.1.valuationSubring, P.1.valuationSubring.valuation (d f) = P.1.valuationSubring.valuation κ) :
    (∀ v, P.1 v ≤ 1 → P.1 (d v) ≤ P.1 (κ / a)) ∧ (P.1 a < 1 → ∀ v, P.1 (d v / v) ≤ P.1 (κ / a)) ∧
      (¬ P.1 a < 1 → ∀ τ, P.ord2 τ = 1 → P.1 (d τ) = P.1 (κ / a)) := by
  have q := P.1.isEquiv_valuation_valuationSubring
  obtain ⟨f, hf, e⟩ := h₂
  have hValEq : P.1 κ = P.1 (d P.u) :=
    le_antisymm (((q _ _).2 e.ge).trans (valuation_derivation_le_uniformizer d P hf)) ((q _ _).2 (h₁ _ (valuation_uniformizer_lt_one P).le))
  have pa : 0 < P.1 a := (P.1.pos_iff).2 (div_ne_zero_iff.1 hRatioNe3).2
  have m' : P.1 a ≤ 1 := m
  rw [map_div₀, hValEq]
  refine ⟨fun v hWitness => ?_, fun c v => (logarithmic_bound d P v).trans ?_, fun c τ hτ => ?_⟩
  · rw [le_div_iff₀ pa]
    exact (mul_le_of_le_one_right' m').trans (valuation_derivation_le_uniformizer d P hWitness)
  · rw [map_div₀]
    refine div_le_div_of_nonneg_left zero_le pa ?_
    rw [P.uniformizer_spec.1, P.v_eq_sum_V (div_ne_zero_iff.1 hRatioNe3).2, exp_le_exp, neg_le_neg_iff]
    exact (P.order_pos_iff_valuation_lt_one (div_ne_zero_iff.1 hRatioNe3).2).2 c
  · rw [m'.antisymm (not_lt.1 c), div_one, (deriv_uniformizer_ne_zero_and_val_eq hd P hτ).2]

end

theorem split {F E : Type} (K : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [Field K]
    [IsAlgClosed K] [Algebra F K] [Algebra.IsAlgebraic F K] {P : Pair F} {m : ℕ} (σ : P.Split2 E m) :
    Nonempty (P.Split2 K m) := by
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let ψ : E →ₐ[F] K := IsAlgClosed.lift
  let : Algebra E K := ψ.toRingHom.toAlgebra
  have : IsScalarTower F E K := .of_algebraMap_eq fun a => (ψ.commutes a).symm
  have : Algebra.IsAlgebraic E K := .tower_top (K := F) E
  obtain ⟨C, p, -, e, hp, -, -, -, he, -⟩ := exists_refinement5 (E' := K) σ.C
  exact ⟨baseChangeSplit σ e hp he⟩

end LocalDerivationBounds
open LocalDerivationBounds

theorem product_compatibility_of_local_bounds (h : WithCombinedConsequences) : CurveHeightHypotheses.ModelExistence := by
  intro Φ m F K _ _ _ _ _ _ P w hw
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨hm, ⟨τ⟩⟩ : m = P.degree3 ∧ Nonempty (P.Split2 K m) := by
    obtain ⟨E, _, _, _, σ, -⟩ := hw
    exact ⟨(importedSplittingProperties F P E).1 m σ, split K σ⟩
  obtain ⟨C, p, x, y, hp, hx, inj, hy⟩ := τ
  have : hasGraphSizeBound K C.field := ⟨(copy_family_assembly.hKernelInput K C).1⟩
  obtain ⟨t, i, hi, hIndexMem, E, _, _, σ, a, b, ha, hb, rfl⟩ := h.specializationData2 Φ m F K P w C p x hw hp hx
  obtain ⟨d, hd⟩ := DerivationRatioComparison.derivation4 C
  have off : x.centre2 ∉ p ⁻¹' P.Δ := fun e => P.off (hx ▸ e)
  have on : ∀ j, (y j).centre2 ∈ p ⁻¹' P.Δ := fun j => hy.ge ⟨j, rfl⟩
  obtain ⟨S, hq, hS⟩ := h.exists_support Φ K ⟨C, t, i, hi⟩ x d hd (fun e => off (hIndexMem ▸ e))
  obtain ⟨π, πi, hπ⟩ := exists_refinement4 C
  obtain ⟨ι, h1, h2, h3⟩ := weighted_copy_family_properties.baseChange7 F K P.C C p hp
  obtain ⟨r₁, r₂⟩ := h.remainder_split Φ K ⟨C, t, i, hi⟩ x d S _ _ _ hq (hπ x) ha hb
  have q := fun Q : Place2 K C.field => Q.1.isEquiv_valuation_valuationSubring
  refine ⟨C.field, inferInstance, inferInstance, inferInstance, ι, π x, fun j => π (y j), d, S, E, inferInstance,
    inferInstance, σ, a, b, ⟨h1, h2, ?_, hm, ⟨?_, πi.comp inj⟩, fun f => ?_, fun f hf j => ?_⟩,
    hq ▸ (valuation_ring_comparison copy_family_assembly _ K ⟨C, t, i, hi⟩).1.2.1, ⟨fun Q v hWitness => ?_, fun j v => ?_⟩, fun τ hτ => ?_,
    r₁, r₂, rfl⟩
  · rw [genus_eq_of_has_riemann_roch_genus h.closure (curveFieldComparison K C).2.2.1, ((copy_family_assembly.curve_base_change_properties F K P.C).2 C p hp).1]
  · rintro ⟨j, e⟩
    exact off (πi e ▸ on j)
  · rw [← hx, ← (h3 _ f).1, ← hπ]
    exact Iff.rfl
  · exact (q _).lt_one_iff_lt_one.2 (((weighted_copy_family_properties.vanishing_of_vanishing_on_generators K C _ _ (hπ (y j))).1 _).1 ((h3 _ f).2.2 (hf _ (on j))))
  · obtain ⟨-, e, he⟩ := copy_family_assembly.hKernelInput K C
    obtain ⟨z, hz⟩ := e.surjective ⟨Q.1.valuationSubring, valuation_constant_le_one Q⟩
    obtain ⟨κ, α, m₁, s, h₁, h₂, -⟩ := hS z Q.1.valuationSubring (by rw [← (he z).1, hz])
    exact (h.finalBound3 K _ Φ d S _ _ _ s).2 ((q _ _ _).1 ((derivation_valuation_bounds hd Q s.1 m₁ h₁ h₂).1 v hWitness))
  · obtain ⟨κ, α, m₁, s, h₁, h₂, -, h₄⟩ := hS _ _ (hπ (y j))
    exact (h.finalBound3 K _ Φ d S _ _ _ s).2 ((q _ _ _).1 ((derivation_valuation_bounds hd _ s.1 m₁ h₁ h₂).2.1
      ((q _).lt_one_iff_lt_one.2 (h₄.2 (hIndexMem.ge (on j)))) v))
  · obtain ⟨κ, α, m₁, s, h₁, h₂, -, h₄⟩ := hS _ _ (hπ x)
    have e := (derivation_valuation_bounds hd _ s.1 m₁ h₁ h₂).2.2 (fun c => off (hIndexMem.le (h₄.1 ((q _).lt_one_iff_lt_one.1 c)))) τ hτ
    refine ⟨(deriv_uniformizer_ne_zero_and_val_eq hd _ hτ).1, ?_⟩
    rw [le_antisymm ((q _ _ _).1 e.le) ((q _ _ _).1 e.ge)]
    exact s.2

end ArithmeticCore.Pipeline.CurveHeightHypotheses
