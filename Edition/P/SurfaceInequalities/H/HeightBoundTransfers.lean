/- Reading edition
Transfers various height bounds, stated through degrees, conductors or Szpiro-type
hypotheses, along a general comparison statement, and derives finiteness of curves with
spread gain.
-/

import P.SurfaceInequalities.S.SpreadGainModelsAndFiniteness
import P.SurfaceInequalities.L.LocalWeightDegreeDifferenceAssembly

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.BoundedTensorSublattice

open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential IsDedekindDomain SmoothCurveData IsLocalRing

theorem le (s : AmpleMassImpliesIndependentMass) {F : Type} [Field F] [NumberField F] {C : SmoothCurveData F} {h : ℝ} (H : SingularMassSumBound C h) :
    AmpleSingularMassSumBound C h := fun E _ _ _ C' p S n hp hS =>
  H E C' p S n hp fun l hl => s E C' _ _ (HodgeIndexProperty.degree_difference_of_relative_volume.valuation_subring_ne_top4 _) (hS l hl)

theorem model_integral_pos (s : AmpleMassImpliesIndependentMass) (h : VolumeUpperBound) : HeightBoundFromDegrees :=
  fun g d ε a b => (h g d ε a b).imp fun _ h F _ _ C S N c d e f => le s (h F C S N c d e f)

theorem szpiro_of_model_integral_bound (s : AmpleMassImpliesIndependentMass) (h : ExplicitDegreeBound) : AmpleSzpiroBound :=
  fun g d ε a b => (h g d ε a b).imp fun _ h F _ _ C S N c d e f => le s (h F C S N c d e f)

theorem squareThickening (s : AmpleMassImpliesIndependentMass) (h : RefinedSzpiroBound) : HeightBoundFromConductor :=
  fun g d ε a b => (h g d ε a b).imp fun _ h F _ _ C S N c d e f => le s (h F C S N c d e f)

theorem exists_simultaneous_scaled_bounds {F : Type} [Field F] {C : SmoothCurveData F} {O : ValuationSubring F} {m : ℕ} (hm : 0 < m)
    (h : HasSpreadGainModel C O m) : ∃ ν : ℕ, HasModelWithSingularMass C O (ν / m) ∧ HasAmpleSingularMass C O (ν * m) := by
  classical
  obtain ⟨ν, 𝒳, _, t, i, U, ω, c, hM, hA, h⟩ := h
  let p (n : ℕ) : Prop := ∃ (k : Type) (_ : Field k) (o : Spec (.of k) ⟶ Spec (.of O)) (T : Finset (Spec (.of k) ⟶ 𝒳)),
    (∀ p ∈ T, p ≫ t = o ∧ ¬(t.stalkMap (p (closedPoint k))).hom.FormallySmooth) ∧ T.card = n
  have hSmoothProp (y z) (hz : z ∈ U y) : DifferentialDivisibilityBound t (U y) (c y • ω) z (if (t.stalkMap z).hom.FormallySmooth then 1 else m) := by
    split_ifs with h'
    exacts [.inl rfl, ((h y).2.2 z hz).2 h']
  obtain ⟨k, _, o, T, hT, e⟩ : p (Nat.findGreatest p ν) :=
    Nat.findGreatest_spec ν.zero_le ⟨F, _, spec O.subtype, ∅, by simp, rfl⟩
  refine ⟨Nat.findGreatest p ν, ⟨ν, 𝒳, _, t, i, _, hM, fun z => by split_ifs <;> omega,
    fun y => ⟨_, _, (h y).1, (h y).2.1, hSmoothProp y⟩, fun k _ o T hT => ?_⟩, ν, 𝒳, _, t, i, _, U, ω, c, hM,
    fun y => ⟨(h y).1, (h y).2.1, hSmoothProp y y (h y).1, fun z hz => ((h y).2.2 z hz).1⟩, hA, k, _, o, T, hT, ?_⟩
  · have h1 : (T : Set (Spec (.of k) ⟶ 𝒳)).encard ≤ ν := (Set.encard_le_encard fun p hp => hT p hp).trans (hM.2.2.2.2 k o)
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at h1
    rw [Finset.sum_congr rfl fun p hp => by rw [if_neg (hT p hp).2], Finset.sum_const, nsmul_eq_mul, mul_one_div]
    gcongr
    exact Nat.le_findGreatest h1 ⟨k, _, o, T, hT, rfl⟩
  · rw [Finset.sum_congr rfl fun p hp => by rw [if_neg (hT p hp).2], Finset.sum_const, smul_eq_mul, e]

theorem finite_pairs (s : AmpleMassImpliesIndependentMass) (h : FinitenessOfScaledMultiplicityCurves) : FinitelyManyCurvesWithGain := fun F _ _ g m hg hm =>
  (h F g m hg hm).imp fun _ h => h.imp fun _ h C hC H => h C hC fun l hl =>
    (exists_simultaneous_scaled_bounds (Nat.pos_of_ne_zero fun e => by simp [e] at hm) (H l hl)).imp fun _ h =>
      ⟨h.1, s F C _ _ (HodgeIndexProperty.degree_difference_of_relative_volume.valuation_subring_ne_top4 _) h.2⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.BoundedTensorSublattice
