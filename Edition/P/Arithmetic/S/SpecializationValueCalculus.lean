/- Reading edition
Proves algebraic rules for values of rational functions at a specialized point, unit
behaviour under specialization, and how weighted unit ratios force valuations equal to
one.
-/

import P.Arithmetic.H.HeightComparisonHypothesisLadder

noncomputable section
namespace ArithmeticCore.Pipeline.Localization5
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open SmoothCurveData SmoothCurveData.WeightedCopyFamily SmoothCurveData.MainAssembly

namespace FrameCrossProducts
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {q : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}
  {x y : X} {U : ValuationSubring L}

theorem hasValueAt_unique3 (h : HasValueAt q f a) (h' : HasValueAt q f b) : a = b := by
  obtain ⟨φ, e, -⟩ := (copy_family_assembly.placeResidueProperties X L q).1
  obtain ⟨_, rfl⟩ := (e _ _).1 h
  obtain ⟨_, rfl⟩ := (e _ _).1 h'
  rfl

theorem ex (h : f ∈ localRing2 (pointImage q)) : ∃ a, HasValueAt q f a := by
  obtain ⟨s, rfl⟩ := h
  exact ⟨_, s, rfl, rfl⟩

theorem mul (h : HasValueAt q f a) (h' : HasValueAt q g b) : HasValueAt q (f * g) (a * b) := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s * t, map_mul _ _ _, map_mul _ _ _⟩

theorem pow (h : HasValueAt q f a) (n : ℕ) : HasValueAt q (f ^ n) (a ^ n) := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact ⟨s ^ n, map_pow _ _ _, map_pow _ _ _⟩

theorem hasValueAt_one2 : HasValueAt q 1 1 := ⟨1, map_one _, map_one _⟩

theorem ne_zero_iff_isUnitAt3 (h : HasValueAt q f a) : a ≠ 0 ↔ IsUnitAt2 (pointImage q) f := by
  obtain ⟨φ, e, u⟩ := (copy_family_assembly.placeResidueProperties X L q).1
  obtain ⟨_, rfl⟩ := (e _ _).1 h
  exact u _

theorem inv2 (h : HasValueAt q f a) (h0 : a ≠ 0) : HasValueAt q f⁻¹ a⁻¹ := by
  have u := (ne_zero_iff_isUnitAt3 h).1 h0
  obtain ⟨b, hb⟩ := ex u.2.2
  have := mul h hb
  rw [mul_inv_cancel₀ u.1] at this
  rwa [← eq_inv_of_mul_eq_one_right (hasValueAt_unique3 this hasValueAt_one2)]

theorem le (h : x ⤳ y) : localRing2 y ≤ localRing2 x := (copy_family_assembly.localEquation X).2.1 y x h

theorem isUnitAt_of_specializes (h : x ⤳ y) (u : IsUnitAt2 y f) : IsUnitAt2 x f := ⟨u.1, le h u.2.1, le h u.2.2⟩

theorem mul_unit2 (h : IsUnitAt2 y f) (h' : IsUnitAt2 y g) : IsUnitAt2 y (f * g) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, by rw [mul_inv]; exact mul_mem h.2.2 h'.2.2⟩

theorem isUnit_of_valuation_eq_one3 (h : IsUnitAt2 y f) : IsUnitAt2 y f⁻¹ := ⟨inv_ne_zero h.1, h.2.2, by rw [inv_inv]; exact h.2.1⟩

theorem unit_ratio_of_specialization {c : X → X.functionField} (h : HasLocallyUnitRatios c) (s : x ⤳ y) : IsUnitAt2 x (c y / c x) :=
  (Filter.Eventually.filter_mono s (h y)).self_of_nhds

theorem weight_ne_zero {c : X → X.functionField} (h : HasLocallyUnitRatios c) (y : X) : c y ≠ 0 :=
  fun e => (h y).self_of_nhds.1 (by simp [e])

theorem valuation_eq_one_of_mem_inv_mem3 (h : a ≠ 0) (m : a ∈ U) (m' : a⁻¹ ∈ U) : U.valuation a = 1 := by
  have := (U.valuation_le_one_iff _).2 m'
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using h))] at this
  exact le_antisymm ((U.valuation_le_one_iff _).2 m) this

theorem mem_of_support_monomials_mem2 (h : ∃ z ∈ U, HasValueAt q f z) (v : HasValueAt q f a) : a ∈ U := by
  obtain ⟨z, m, e⟩ := h
  exact hasValueAt_unique3 e v ▸ m

theorem valuation_eq_one6 (n : ValuationCenteredAt q U y) (u : IsUnitAt2 y f) (v : HasValueAt q f a) : U.valuation a = 1 :=
  have h := (ne_zero_iff_isUnitAt3 v).2 (isUnitAt_of_specializes n.1 u)
  valuation_eq_one_of_mem_inv_mem3 h (mem_of_support_monomials_mem2 (n.2 _ u.2.1) v) (mem_of_support_monomials_mem2 (n.2 _ u.2.2) (inv2 v h))

theorem hom (O : X.Opens) (g : genericPoint X ∈ O) (h : pointImage q ∈ O) :
    ∃ ρ : Γ(X, O) →+* L, ∀ s, HasValueAt q (X.presheaf.germ O _ g s) (ρ s) := by
  obtain ⟨ρ, e⟩ := ((copy_family_assembly.residueLift4 X O L).1 q).1 h
  exact ⟨ρ, fun s => ((copy_family_assembly.placeResidueProperties X L q).2.1 O g s _ h).2 (((e s).1 _).2 rfl)⟩

theorem pointed_family_compatibility : MarkedDivisorTransitionLaws := pointed_family_equation_compatibility copy_family_assembly

variable {K : Type} [Field K] [Algebra K L] {Φ : WeilFamily2} {d : Derivation K L L} (S : DifferentialWeilData Φ d)

theorem centre2 (h : ContainsRationals U) : ∃ y, ValuationCenteredAt S.q U y :=
  copy_family_assembly.transformedCoefficientSizeTransfer Φ.X (Φ.π ≫ Φ.b) L S.q U fun n => by
    have := h ((n : ℚ)⁻¹)
    rwa [Rat.cast_inv_nat] at this

theorem exists_wittWeight_unit : ∃ f ∈ localRing2 (pointImage S.q), ∃ e, Φ.HasDifferentialCoefficient (Φ.chartRatio (pointImage S.q)) f e ∧ IsUnitAt2 (pointImage S.q) e := by
  obtain ⟨f, m, e, s, u⟩ := S.smooth
  have v := ((pointed_family_compatibility Φ.toPointedFamily2).2.2 _).2.2 S.off
  refine ⟨f, m, e * Φ.f (pointImage S.q), s.trans ?_, mul_unit2 u v⟩
  rw [PointedFamily2.chartRatio, mul_assoc, mul_div_cancel₀ _ v.1]

variable {S} {γ : Φ.X → L} {y : Φ.X}

theorem size (g : S.HasCompatibleLogValues γ) (n : ValuationCenteredAt S.q U y) : S.IsAdmissibleLogWidth U (γ y) := by
  obtain ⟨T, m, s⟩ := (g y n.1).2.2.2
  exact s U fun f h => n.2 f (m f h)

theorem valuation_derivation_eq (g : S.HasCompatibleLogValues γ) (n : pointImage S.q ⤳ y) {f e : Φ.K} (s : Φ.HasDifferentialCoefficient (Φ.chartRatio y) f e) (h : HasValueAt S.q f a)
    (h' : HasValueAt S.q e b) (U : ValuationSubring L) : U.valuation (d a) = U.valuation b * U.valuation (γ y) := by
  have := congrArg U.valuation ((g y n).2.2.1 f e a b s h h')
  rwa [map_pow, map_pow, pow_left_inj₀ zero_le zero_le Φ.pos.ne', map_mul] at this

end FrameCrossProducts
end ArithmeticCore.Pipeline.Localization5
