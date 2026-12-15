/- Reading edition
Uses a uniform torsion degree bound to show p ≤ B(m) when the field degree times the
Galois preimage index of a line-preserving subgroup is at most m.
-/

module
public import P.Consequences.F.FiniteFixedFieldDegreeBound
public import P.Consequences.F.FiniteDefinitionOfTorsionRepresentation
public import P.Consequences.U.UniformOrderBoundOverIntermediateFields

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open ArithmeticResults StatementData NumberField Module Matrix
open scoped MatrixGroups Classical

theorem prime_le_bound_of_stable_line {B : ℕ → ℕ} (hB : stableCyclicTorsionBound B) {F : Type} [Field F]
    [NumberField F] {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hW : NoComplexMultiplication W) {p : ℕ} [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ GeometricPoints W} (he : IsTorsionBasis W p e)
    (H : Subgroup (GL (Fin 2) (ZMod p))) {v : Fin 2 → ZMod p} (hWitness : v ≠ 0)
    (hH : ∀ g ∈ H, ∃ c : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = c • v) {m : ℕ}
    (hm : finrank ℚ F * (H.comap (galoisRepresentation he)).index ≤ m) : p ≤ B m := by
  classical
  obtain ⟨E, hEfin, hE⟩ := exists_finite_field_fixing_ker he
  have hES : E.fixingSubgroup ≤ H.comap (galoisRepresentation he) := fun σ hσ => by
    have h1 : galoisRepresentation he σ = 1 := MonoidHom.mem_ker.mp (hE hσ)
    rw [Subgroup.mem_comap, h1]
    exact H.one_mem
  obtain ⟨F', hFieldFinite, hDegreeBound10, hFieldSpec10⟩ := exists_finite_field_degree_le_index E _ hES
  have hvAux6 : p • v = 0 := by
    ext i
    simp
  have hT : addOrderOf (e v) = p := by
    rw [addOrderOf_injective e he.1 v]
    exact addOrderOf_eq_prime hvAux6 hWitness
  have hstab : ∀ σ ∈ F'.fixingSubgroup, galoisAction W σ (e v) ∈ AddSubgroup.zmultiples (e v) := by
    intro σ hσ
    obtain ⟨c, hc⟩ := hH _ (hFieldSpec10 hσ)
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(c.val : ℤ), ?_⟩
    rw [galoisAction_eq_rep_mulVec he σ v, hc, natCast_zsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have key := order_le_bound_of_fixing_subgroup hB hΔ hW F' (e v) hstab
    (le_trans (Nat.mul_le_mul_left _ hDegreeBound10) hm)
  rwa [hT] at key

end ArithmeticResults.DegreeTheory
