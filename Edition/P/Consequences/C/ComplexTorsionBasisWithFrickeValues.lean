/- Reading edition
Constructs an upper half-plane parameter and a complex p-torsion basis realizing the
curve’s j-invariant and expressing Fricke values through torsion point coordinates.
-/

module
public import P.Consequences.F.FrickeValuesAndGaloisFrame
import P.Consequences.M.ModularCorollaryAssemblyChain
import P.Consequences.C.ComplexTorsionBasisViaWeierstrassP
import P.Consequences.F.FrickeAndJFormulasForPeriodPairs

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem exists_torsion_basis_fricke_values {F : Type} [Field F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (p : ℕ) [Fact p.Prime] : ∃ (τ : ℍ) (e : (Fin 2 → ZMod p) →+ (W.map σ).toAffine.Point),
      modularJ τ = σ (W.c₄ ^ 3 / W.Δ) ∧ Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
      ∀ k v, v ≠ 0 → frickeFunction k p v τ = frickeCoordinate k (σ W.c₄) (σ W.c₆) (σ W.b₂) ((e v).xRep 0) := by
  have hV : (W.map σ).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero σ).2 hΔ
  obtain ⟨Λ, e, ⟨hg₂, hg₃⟩, hMapAux4, he, hr, hx⟩ :=
    exists_torsion_basis_weierstrass exists_complex_weierstrass_periods uniformization_group_hom (W.map σ) hV p
  let τ : ℍ := ⟨Λ.ω₁ / Λ.ω₂, hMapAux4⟩
  have hd : σ W.Δ = (σ W.c₄ ^ 3 - σ W.c₆ ^ 2) / 1728 := by
    rw [eq_div_iff (by norm_num), mul_comm]
    simpa only [map_mul, map_sub, map_pow, map_ofNat] using congrArg σ W.c_relation
  refine ⟨τ, e, ?_, he, hr, fun k v hWitness => ?_⟩
  · rw [j_eq_period_formula j_invariant_core_facts.2.2.2.1 Λ τ rfl, hg₂, hg₃, WeierstrassCurve.map_c₄,
      WeierstrassCurve.map_c₆, map_div₀, map_pow, hd]
    ring
  · obtain ⟨h₀, h₁, h₂⟩ := fricke_functions_eq_period_formulas p Λ τ rfl v
    have hP : Λ.weierstrassP (torsionPeriodArgument p Λ v) = (e v).xRep 0 + σ W.b₂ / 12 := by
      rw [hx v hWitness, WeierstrassCurve.map_b₂]
      ring
    fin_cases k
    · change frickeFunction 0 p v τ = frickeCoordinate 0 _ _ _ _
      rw [h₀, hP, hg₂, hg₃]
      simp only [frickeCoordinate, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
      ring
    · change frickeFunction 1 p v τ = frickeCoordinate 1 _ _ _ _
      rw [h₁, hP, hg₂, hg₃]
      simp only [frickeCoordinate, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
      ring
    · change frickeFunction 2 p v τ = frickeCoordinate 2 _ _ _ _
      rw [h₂, hP, hg₂, hg₃]
      simp only [frickeCoordinate, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆]
      ring

end ArithmeticResults.DegreeTheory
