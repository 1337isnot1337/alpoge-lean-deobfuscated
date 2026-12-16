/- Reading edition
Avoid a finite family of polynomially parametrized curves over ℚ by choosing two
natural coordinates in turn, excluding only finitely many values at each step.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

namespace ArithmeticCore.Deduction2.BinaryValues2

open Polynomial

namespace PolynomialCurveAvoidance

theorem exists_nat_cast_not_mem_finset (S : Finset ℚ) : ∃ n : ℕ, (n : ℚ) ∉ S := by
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset
    (S.preimage ((↑) : ℕ → ℚ) Nat.cast_injective.injOn)
  exact ⟨n, fun h => hn (Finset.mem_preimage.mpr h)⟩

end PolynomialCurveAvoidance

open PolynomialCurveAvoidance in
theorem exists_nat_pair_avoiding_curves : FiniteCurvesMissPoint := by
  intro L
  obtain ⟨x, hx⟩ := exists_nat_cast_not_mem_finset (L.image fun l => l.1.eval 0)
  obtain ⟨y, hy⟩ := exists_nat_cast_not_mem_finset
    (L.biUnion fun l => (l.1 - C (x : ℚ)).roots.toFinset.image fun r => l.2.eval r)
  refine ⟨x, y, fun l hl r h => hy ?_⟩
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  have hNeConst : l.1 ≠ C (x : ℚ) := fun hc =>
    hx (Finset.mem_image.mpr ⟨l, hl, by rw [hc, eval_C]⟩)
  refine Finset.mem_biUnion.mpr ⟨l, hl, Finset.mem_image.mpr ⟨r, ?_, h₂⟩⟩
  exact Multiset.mem_toFinset.mpr (mem_roots_sub_C'.mpr ⟨hNeConst, h₁⟩)

end ArithmeticCore.Deduction2.BinaryValues2
