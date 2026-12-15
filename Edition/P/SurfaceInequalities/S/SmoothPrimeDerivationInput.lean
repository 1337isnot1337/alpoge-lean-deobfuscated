/- Reading edition
Proves a cross-multiplication identity in an integral domain from four scaled product
relations sharing a nonzero factor, and uses it to establish the smooth-prime derivation
step from scheme inputs by contradiction.
-/

import P.SurfaceInequalities.S.SchemeLogChartInputs

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 SmoothCurveData KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

theorem mul_cross_eq_of_scaled_relations {R : Type} [CommRing R] [IsDomain R] {c scaleB2 scaleA2 x0 baseY2 scaledBX scaledBY scaledAX scaledAY : R}
    (hc : c ≠ 0) (h1 : c * scaledAX = scaleA2 * x0) (h2 : c * scaledAY = scaleA2 * baseY2) (h3 : c * scaledBX = scaleB2 * x0)
    (h4 : c * scaledBY = scaleB2 * baseY2) : scaledBX * scaledAY = scaledAX * scaledBY := by
  have h : c * c * (scaledBX * scaledAY - scaledAX * scaledBY) = 0 := by
    linear_combination (c * scaledAY) * h3 + (scaleB2 * x0) * h2 - (c * scaledBY) * h1 - (scaleA2 * x0) * h4
  rcases mul_eq_zero.mp h with h | h
  · exact absurd (mul_self_eq_zero.mp h) hc
  · exact sub_eq_zero.mp h

theorem smooth_prime_has_derivation_proof : SmoothPrimeReduction := by
  intro linearInput A B _ _ _ _ δ hδ hDeltaCond p _ hp
  by_contra imported_bound_spec
  push Not at imported_bound_spec
  let locP := Localization.AtPrime p
  let k := p.ResidueField
  have hres : ∀ b, algebraMap B k (δ b) = 0 := fun b => by
    rw [IsScalarTower.algebraMap_apply B locP k]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr
      ((IsLocalization.AtPrime.to_map_mem_maximal_iff locP p _).mpr (imported_bound_spec b))
  obtain ⟨d, d', u, f, hRank⟩ := linearInput.rank A B δ hδ k hres
  have : Algebra.FormallyEtale B locP :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := locP) p.primeCompl
  have hbc : IsBaseChange locP (KaehlerDifferential.map A A B locP) :=
    KaehlerDifferential.isBaseChange_of_formallyEtale A B locP
  have hsurj : Function.Surjective (Algebra.linearMap locP k) := IsLocalRing.residue_surjective
  obtain ⟨φ, hφ⟩ := Module.projective_lifting_property (Algebra.linearMap locP k)
    (hbc.lift d.liftKaehlerDifferential) hsurj
  obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property (Algebra.linearMap locP k)
    (hbc.lift d'.liftKaehlerDifferential) hsurj
  let X : Derivation A B locP := (φ.compDer (KaehlerDifferential.D A locP)).compAlgebraMap B
  let Y : Derivation A B locP := (ψ.compDer (KaehlerDifferential.D A locP)).compAlgebraMap B
  have hX : ∀ b, algebraMap locP k (X b) = d b := fun b => by
    have := congrArg (fun g => g (KaehlerDifferential.D A locP (algebraMap B locP b))) hφ
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at this
    rw [← KaehlerDifferential.map_D A A B locP, hbc.lift_eq] at this
    simpa [X] using this
  have hY : ∀ b, algebraMap locP k (Y b) = d' b := fun b => by
    have := congrArg (fun g => g (KaehlerDifferential.D A locP (algebraMap B locP b))) hψ
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply] at this
    rw [← KaehlerDifferential.map_D A A B locP, hbc.lift_eq] at this
    simpa [Y] using this
  obtain ⟨u0, hu0⟩ : ∃ u0, δ u0 ≠ 0 := by
    by_contra h
    push Not at h
    exact hDeltaCond (Derivation.ext h)
  have hinj : Function.Injective (algebraMap B locP) :=
    IsLocalization.injective locP p.primeCompl_le_nonZeroDivisors
  have hc : algebraMap B locP (δ u0) ≠ 0 := fun h => hu0 (hinj (by rw [h, map_zero]))
  have hCramerX := fun g => linearInput.cramer A B δ hδ locP X u0 g
  have hCramerY := fun g => linearInput.cramer A B δ hδ locP Y u0 g
  simp only [Algebra.smul_def] at hCramerX hCramerY
  have key := mul_cross_eq_of_scaled_relations hc (hCramerX f) (hCramerY f) (hCramerX u) (hCramerY u)
  apply hRank
  have := congrArg (algebraMap locP k) key
  simpa only [map_mul, hX, hY] using this

end ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme
