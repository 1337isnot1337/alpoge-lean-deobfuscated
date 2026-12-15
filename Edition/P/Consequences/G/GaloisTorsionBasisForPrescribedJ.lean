/- Reading edition
Constructs a curve with prescribed nonexceptional j-invariant and a compatible torsion
basis over a finite Galois extension, matching the given period parameter up to SL2(ℤ).
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
public import P.Consequences.T.TorsionInertiaAndLocalOrderBounds
import P.Consequences.M.ModularCorollaryAssemblyChain
import P.Consequences.J.JFunctionMatchesCurveInvariant

@[expose] public section

namespace ArithmeticResults.DegreeTheory


open StatementData UpperHalfPlane
open scoped MatrixGroups

private lemma compatible_basis_j_eq {F M : Type} [Field F] [Field M] [Algebra F M]
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} {κ : M →+* ℂ} {ζ : M}
    (P : CompatibleTorsionBasis F M W p κ ζ) :
    modularJ P.τ = κ (algebraMap F M (jInv2 W)) := by
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have hDeltaAux : (W.map (κ.comp (algebraMap F M))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  rw [jFunction_eq_jInvariant_of_ratio j_invariant_core_facts.2.2.2.1 _ hDeltaAux Λ hΛ P.τ hτ]
  simp [jInv2, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

theorem exists_galois_basis_of_prescribed_j {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) (p : ℕ)
    [Fact p.Prime] (hp : 1000 ≤ p) (τ : ℍ) (j : L) (hj : ι j = modularJ τ) (h0 : j ≠ 0)
    (h1728 : j ≠ 1728) :
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : Algebra L M) (_ : FiniteDimensional L M)
      (_ : IsGalois L M) (κ : M →+* ℂ) (ζ : M) (W : WeierstrassCurve L)
      (P : CompatibleTorsionBasis L M W p κ ζ) (γ : SL(2, ℤ)),
      κ.comp (algebraMap L M) = ι ∧ IsPrimitiveRoot ζ p ∧ W.Δ ≠ 0 ∧ jInv2 W = j ∧ P.τ = γ • τ := by
  have hjm : j - 1728 ≠ 0 := sub_ne_zero.2 h1728
  have hΔ : (WeierstrassCurve.ofJNe0Or1728 j).Δ ≠ 0 := by
    rw [WeierstrassCurve.ofJNe0Or1728_Δ]
    exact mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ hjm)
  have hJInv : jInv2 (WeierstrassCurve.ofJNe0Or1728 j) = j := by
    rw [jInv2, WeierstrassCurve.ofJNe0Or1728_c₄, WeierstrassCurve.ofJNe0Or1728_Δ]
    field_simp
  obtain ⟨M, hInt3, iN, iA, totalDepth, hGenMem2, κ, ζ, CanRouteEqualities, e, τ', hWNeZero, -, hζ, hκ, -, he, hM4, hcyc, -⟩ :=
    modular_relation_over_number_field L _ _ ι p hΔ hΔ hp
  let P : CompatibleTorsionBasis L M (CanRouteEqualities 0) p κ ζ :=
    { e := e 0
      embed_injective2 := (he 0).1
      torsionMemRange := (he 0).2
      τ := τ' 0
      lattice := hM4 0
      cyclotomic := fun σ A hA => hcyc σ 0 A hA }
  have hDiscNeZero : (CanRouteEqualities 0).Δ ≠ 0 := by rw [hWNeZero]; exact hΔ
  have hPowLeRight : modularJ τ = modularJ P.τ := by
    rw [compatible_basis_j_eq hDiscNeZero P, hWNeZero, hJInv, ← RingHom.comp_apply, hκ, hj]
  obtain ⟨γ, hγ⟩ := (j_invariant_core_facts.1.2 τ P.τ).1 hPowLeRight
  exact ⟨M, hInt3, iN, iA, totalDepth, hGenMem2, κ, ζ, CanRouteEqualities 0, P, γ, hκ, hζ, hDiscNeZero, by rw [hWNeZero]; exact hJInv, hγ.symm⟩

end ArithmeticResults.DegreeTheory
