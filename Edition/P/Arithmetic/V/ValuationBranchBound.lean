/- Reading edition
Proves that the secondary order reverses inequalities between nonzero
values with primary component zero. Together with the product and
power rules, this yields the valuation bound at a branch of the octic.
-/

import P.Arithmetic.E.ExceptionalQuadrupleFiniteness
import P.Arithmetic.P.PlaneOcticReductionStatements

noncomputable section

namespace ArithmeticCore.PlaneOctic2

open NumberField IsDedekindDomain Height Module ArithmeticCore.DiophantineExamples ArithmeticCore.DiophantineExamples.Field ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm

namespace branch_valuation_bound

open ArithmeticCore.ValuationComplexes

theorem logValuation_mul {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [secondaryOrder, ← WithZero.coe_mul, WithZero.coe_ne_zero, ↓reduceDIte,
    WithZero.unzero_coe, toAdd_mul]
  change -((ofLex (Multiplicative.toAdd a)).2 + (ofLex (Multiplicative.toAdd b)).2) = _
  ring

theorem logValuation_pow {x : Γ} (hx : x ≠ 0) (n : ℕ) : secondaryOrder (x ^ n) = n * secondaryOrder x := by
  induction n with
  | zero => simp [secondaryOrder]; rfl
  | succ n ih =>
    rw [pow_succ, logValuation_mul (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

theorem logValuation_antitone {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hDimXZero : size2 x = 0) (hDimYZero : size2 y = 0)
    (h : x ≤ y) : secondaryOrder y ≤ secondaryOrder x := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [size2, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hDimXZero hDimYZero
  simp only [secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff] at h
  rcases h with h | h
  · linarith
  · linarith [h.2]

theorem map_plane_octic_form2 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (u : Fin 4 → R) :
    f (planeOcticForm u) = planeOcticForm (f ∘ u) := by
  simp [planeOcticForm, octicAuxiliaryPolynomial, map_ofNat]

end branch_valuation_bound

theorem branch_valuation_bound : ComplexOcticFromQuadrilateralBound := by
  intro baseField baseFieldInst L _ _ N a hN hC hg hM hP
  obtain ⟨hsum, hNoZeroEntry, hoff⟩ := hP
  have ha : ∀ i, a i ≠ 0 := fun i h => hNoZeroEntry i (by simp [h]; omega)
  have key := baseField L (fun i => a i ^ N) hC hg hsum hNoZeroEntry hoff ?_ ?_
  · obtain ⟨j, hj⟩ := baseFieldInst _ _ key
    refine ⟨j, ?_⟩
    apply (algebraMap L (AlgebraicClosure L)).injective
    rw [map_zero, branch_valuation_bound.map_plane_octic_form2]
    exact hj
  · obtain ⟨i, j, h⟩ := hM
    exact ⟨i, j, by rw [← div_pow]; exact h.pow (by omega)⟩
  · intro v hv _ i
    obtain ⟨m, -, hm⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => v (a i ^ N))
    have hle : v (a i ^ N) ≤ v (a m ^ N) := hm ▸ Finset.le_sup (f := fun i => v (a i ^ N))
      (Finset.mem_univ i)
    have hValNeZero : ∀ k, v (a k) ≠ 0 := fun k => (Valuation.ne_zero_iff v).mpr (ha k)
    have h1 := branch_valuation_bound.logValuation_antitone (by rw [map_pow]; exact pow_ne_zero _ (hValNeZero i))
      (by rw [map_pow]; exact pow_ne_zero _ (hValNeZero m)) (hv.1 _) (hv.1 _) hle
    rw [map_pow, map_pow, branch_valuation_bound.logValuation_pow (hValNeZero i), branch_valuation_bound.logValuation_pow (hValNeZero m)] at h1
    have he : normalizedCoordOrder v (fun i => a i ^ N) i =
        N * (ValuationComplexes.secondaryOrder (v (a i)) - ValuationComplexes.secondaryOrder (v (a m))) := by
      show ValuationComplexes.secondaryOrder (v (a i ^ N)) - ValuationComplexes.secondaryOrder (Finset.univ.sup fun k => v (a k ^ N)) = _
      rw [hm, map_pow, map_pow, branch_valuation_bound.logValuation_pow (hValNeZero i), branch_valuation_bound.logValuation_pow (hValNeZero m)]
      ring
    have hN' : (7 : ℤ) ≤ N := by exact_mod_cast hN
    have hd : 0 ≤ ValuationComplexes.secondaryOrder (v (a i)) - ValuationComplexes.secondaryOrder (v (a m)) := by nlinarith
    show normalizedCoordOrder v (fun i => a i ^ N) i = 0 ∨ 7 ≤ normalizedCoordOrder v (fun i => a i ^ N) i
    rw [he]
    rcases hd.eq_or_lt with h | h
    · left; rw [← h, mul_zero]
    · right; nlinarith

end ArithmeticCore.PlaneOctic2
