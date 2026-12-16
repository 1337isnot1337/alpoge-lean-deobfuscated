/- Reading edition
Constructs compatible local frames using a differential at smooth points outside the
marked locus and applies field maps in a descent argument.
-/

import P.Arithmetic.H.HeightComparisonHypothesisLadder
import P.Arithmetic.P.PointValuesUnitsAndUltraproducts

noncomputable section
namespace ArithmeticCore.Pipeline.Localization5
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open SmoothCurveData SmoothCurveData.WeightedCopyFamily SmoothCurveData.MainAssembly

namespace SmoothFrameDescent
open PointValuesAndUnits

theorem exists_frames_at_smooth_point {Φ : WeilFamily2} {y : Φ.X} (h : Φ.IsSmoothAt2 y) (h' : y ∉ Set.range Φ.z) : ∃ u f g : Φ.K,
    D (Base Φ.π) Φ.K f = g • Φ.θ ∧ f ∈ localRing2 y ∧ IsFrame2 y Φ.s u ∧ IsFrame2 y Φ.r (u * g ^ Φ.k) := by
  obtain ⟨f, m, e, s, hRel⟩ := h
  obtain ⟨u, u1, hUnitCond, j, hPresent⟩ := Φ.presentation y
  have hCompat := ((pointed_family_equation_compatibility copy_family_assembly Φ.toPointedFamily2).2.2 _).2.2 h'
  have un := is_unit_at_mul2 hRel hCompat
  have up : IsUnitAt2 y ((e * Φ.f y) ^ Φ.k) :=
    ⟨pow_ne_zero _ un.1, pow_mem un.2.1 _, inv_pow (e * Φ.f y) Φ.k ▸ pow_mem un.2.2 _⟩
  have eq : ∀ j, u * (e * Φ.c y) ^ Φ.k * Φ.r j = (e * Φ.f y) ^ Φ.k * (u * Φ.chartRatio y ^ Φ.k * Φ.r j) := fun j => by
    have := hCompat.1
    simp only [PointedFamily2.chartRatio, mul_pow, div_pow]
    field_simp
  exact ⟨u, f, _, s, m, u1, fun j => eq j ▸ mul_mem up.2.1 (hUnitCond j), j, eq j ▸ is_unit_at_mul2 up hPresent⟩

end SmoothFrameDescent

open PointValuesAndUnits in
theorem descent_of_smooth_frame_comparison (_ : HypWithTraceDescent) : WeilDataDescentUpToScaling := by
  intro K Ω _ _ _ _ Φ δ S L d μ hMu hd
  obtain ⟨hSpecEpi, fa⟩ := surjective_field_map_epi copy_family_assembly L Ω (algebraMap L Ω)
  obtain ⟨q, hq⟩ := fa _ S.q fun w v => ⟨⟨w, hMu v⟩, rfl⟩
  obtain ⟨un, hUnique⟩ := (copy_family_assembly.placeResidueProperties _ _ q).2.2 Ω (algebraMap L Ω)
  rw [hq] at un hUnique
  have up : ∀ {f z}, HasValueAt q f z → HasValueAt S.q f z := fun v => (hUnique _ _).2 ⟨_, v, rfl⟩
  obtain ⟨u, f, g, s, m, ⟨a1, i, a2⟩, hProp, j, hBj⟩ := SmoothFrameDescent.exists_frames_at_smooth_point (un ▸ S.smooth) (un ▸ S.off)
  choose a ha using fun i => ex (a1 i)
  choose b hb using fun i => ex (hProp i)
  obtain ⟨x, hx⟩ := ex m
  have a0 : (a i : Ω) ≠ 0 := by simpa using (ne_zero_iff_isUnitAt (ha i)).2 a2
  have hBNeZero : (b j : Ω) ≠ 0 := by simpa using (ne_zero_iff_isUnitAt (hb j)).2 hBj
  have cr := fun i j => S.cross u f g _ _ _ i j s (up hx) (up (ha i)) (up (hb j))
  have eA : ∀ i, S.A i = μ ^ Φ.k * (S.B j / b j) * ((d x ^ Φ.k * a i : L) : Ω) := fun i => by
    have := cr i j
    rw [hd, mul_pow] at this
    push_cast
    field_simp
    linear_combination this
  obtain ⟨i', hi⟩ := Function.ne_iff.1 S.hANe3
  rw [eA] at hi
  obtain ⟨⟨m0, n0⟩, x0⟩ := (mul_ne_zero_iff.1 hi).imp_left mul_ne_zero_iff.1
  have eB : ∀ j', S.B j' = S.B j / b j * b j' := fun j' => by
    have := cr i j'
    rw [eA, hd, mul_pow] at this
    push_cast at this x0
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero m0 (left_ne_zero_of_mul x0)) a0) ?_
    linear_combination -this
  refine ⟨⟨q, S.p, fun i => d x ^ Φ.k * a i, b, (cancel_epi (spec (algebraMap L Ω))).1 ?_, un ▸ S.smooth, un ▸ S.off,
    fun z => x0 (congrArg Subtype.val (congrFun z i')), fun z => hBNeZero (congrArg Subtype.val (congrFun z j)), ?_⟩, _, n0,
    eA, eB⟩
  · rw [← Category.assoc, hq, S.base, ← Category.assoc _ (spec _), ← Spec.map_comp]
    rfl
  · intro u f g f' a' b' i₁ j₁ s v1 v2 v3
    have := S.cross u f g _ _ _ i₁ j₁ s (up v1) (up v2) (up v3)
    rw [eA, eB j₁, hd, mul_pow] at this
    refine Subtype.ext (mul_left_cancel₀ (mul_ne_zero m0 n0) ?_)
    push_cast at this ⊢
    linear_combination this

end ArithmeticCore.Pipeline.Localization5
