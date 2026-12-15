/- Reading edition
Proves the torsion field theta construction with an explicit degree function in g+M+d
derived from the torsion field degree bound.
-/

import P.AbelianHeights.T.TorsionFieldDiscriminantHeight
import P.Periods.T.TorsionFieldThetaExistence

namespace PeriodLatticeRealization

open FieldOfDefinitionBounds NumberField Module Real AbelianVarietyArithmetic diagonalEqualizer diagonalEqualizer.stepFiber Jacobian2 ArithmeticCore.AbelianHeights2

theorem torsion_field_theta_construction :
    ArithmeticCore.AbelianHeights2.FaltingsHeightBounds.TorsionFieldThetaConstruction fun g M d => torsionFieldDegreeBound (g + M + d) := by
  intro g M hM hMSpec d
  beta_reduce
  rintro K _ B S σ U t u hK rfl good x
  let A : AbelianVarietyGalois.AbelianVariety3 K := ⟨B.toOver, B.grp, B.proper, B.integral⟩
  obtain ⟨e, rfl⟩ : ∃ e : AlgNumbers →+* ℂ, e.comp (algebraMap K AlgNumbers) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K AlgNumbers := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : AlgNumbers →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := diagonalEqualizer.K.exists_rational_exponential_lift e
  obtain ⟨_, _, X, ρ, k⟩ := exists_ab_presentation (g := AbelianVarietyGalois.dim A) (model5 A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, hFactor1, hFactor2, hFactor3⟩ := exists_triangular_factorization (n := Fin (8 * AbelianVarietyGalois.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ := uniformization_of_period_retraction k z.sg z₂ z₃ hFactor2 hFactor1 hFactor3 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, le, fix⟩ := exists_uniform_residue_field_bound (A := A) (n := AbelianVarietyGalois.dim A + M + d) (S := S)
    (hK.trans (by omega)) (by omega) hM.ne' (by omega) hMSpec (fun w hw γ ⟨F, h⟩ n Q nd =>
      good w hw (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2) ⟨F.p, F.prime, F.e, F.above,
        fun z q => (congrArg (‖F.e <| γ.1 z - ·‖) (pow_one z)).ge.trans_lt (h z q)⟩ n Q
        fun c => nd ((Int.cast_natCast (R := 𝓞 K) n).symm ▸ c :)) z (by omega) one_ne_zero (by omega)
    fun γ a b => z₁ γ ⟨b, a⟩
  obtain ⟨v, hvSpec, -⟩ := y.exists_theta_constants_same_height hM.ne'
  refine ⟨L, ‹_›, y.i, y.Ω, v, N, P, le, y.siegelProof, hvSpec, deg, ⟨p₁, p₂, p₃⟩, fun w hw nd γ hγ ⟨p, _, ι, a, h⟩ => ?_⟩
  simpa using fix w hw (fun c => nd (Int.cast_natCast (R := 𝓞 K) _ ▸ c)) ⟨γ.toRingEquiv, fun z m => hγ ⟨z, m⟩⟩
    ⟨⟨p, ι, a⟩, fun z q => (congrArg (‖ι <| γ z - ·‖) (pow_one z)).trans_lt (h z q)⟩


end PeriodLatticeRealization
