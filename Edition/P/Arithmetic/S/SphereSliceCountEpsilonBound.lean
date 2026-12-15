/- Reading edition
Converts a polynomial-exponent count of lattice points on orthogonal slices into a B^ε
bound, using coordinate bounds from the squared norm and the primitive-part decomposition
of integer vectors in ℤ⁴.
-/

module
public import P.Arithmetic.S.SphereAdditiveEnergyReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.IntegralPointCounting2.SphereAdditiveEnergy
open ArithmeticCore.IntegralPointCounting2 ArithmeticCore.IntegralPointCounting2.HasFourVertexRepresentation

namespace PlaneSliceCountBound

theorem coord_sq_le_normSq (x : Fin 4 → ℤ) (i : Fin 4) : x i ^ 2 ≤ normSq4 x := by
  unfold normSq4 dotProduct
  rw [sq]
  exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
    (Finset.mem_univ i)

theorem abs_coord_le_sqrt_of_normSq_le {B : ℕ} {x : Fin 4 → ℤ} (h : normSq4 x ≤ B) (i : Fin 4) :
    |(x i : ℝ)| ≤ Real.sqrt B := by
  apply Real.abs_le_sqrt
  exact_mod_cast (coord_sq_le_normSq x i).trans h

theorem eq_content_smul_primitive2 (y : Fin 4 → ℤ) : y = content2 y • primitivePart y := by
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, primitivePart]
  exact (Int.mul_ediv_cancel' (Finset.gcd_dvd (Finset.mem_univ i))).symm

theorem ncard_le_of_finite_card_le {S : Set (Fin 4 → ℤ)} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ hS : S.Finite, (hS.toFinset.card : ℝ) ≤ c) : (S.ncard : ℝ) ≤ c := by
  by_cases hS : S.Finite
  · rw [Set.ncard_eq_toFinset_card S hS]
    exact h hS
  · rw [Set.Infinite.ncard hS]
    simpa using hc

theorem sqrt_rpow_inv_ceil_le_rpow {ε : ℝ} (hε : 0 < ε) {B : ℝ} (hB : 1 ≤ B) :
    Real.sqrt B ^ (1 / ((⌈1 / ε⌉₊ : ℕ) + 1 : ℝ)) ≤ B ^ ε := by
  have hn : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have hpos : (0 : ℝ) < (⌈1 / ε⌉₊ : ℕ) + 1 := by positivity
  have hExp : 1 / ((⌈1 / ε⌉₊ : ℕ) + 1 : ℝ) ≤ ε := by
    rw [div_le_iff₀ hpos]
    rw [div_le_iff₀ hε] at hn
    nlinarith
  have hsq : Real.sqrt B ≤ B := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  calc Real.sqrt B ^ (1 / ((⌈1 / ε⌉₊ : ℕ) + 1 : ℝ))
      ≤ B ^ (1 / ((⌈1 / ε⌉₊ : ℕ) + 1 : ℝ)) :=
        Real.rpow_le_rpow (Real.sqrt_nonneg _) hsq (by positivity)
    _ ≤ B ^ ε := Real.rpow_le_rpow_of_exponent_le hB hExp

end PlaneSliceCountBound

open PlaneSliceCountBound in
theorem plane_slice_count_bound_holds : PlaneSliceCountBound := by
  intro K hK ε hε B e z hB he heB hNotMem
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  refine ncard_le_of_finite_card_le (by positivity) fun hS => ?_
  rcases hS.toFinset.eq_empty_or_nonempty with h0 | ⟨y₀, hy₀⟩
  · rw [h0, Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨-, -, h₁, h₂, -, -, -⟩ := hS.mem_toFinset.mp hy₀
  have hEvalOne : e ⬝ᵥ z = 0 := by
    have : e ⬝ᵥ z = e ⬝ᵥ y₀ + e ⬝ᵥ (z - y₀) := by rw [← dotProduct_add, add_sub_cancel]
    rw [this, h₁, h₂, add_zero]
  have hX : (1 : ℝ) ≤ Real.sqrt B := Real.one_le_sqrt.mpr hB'
  have hT := hK ⌈1 / ε⌉₊ (Real.sqrt B) hX e z hS.toFinset he hEvalOne
    (fun i => ⟨abs_coord_le_sqrt_of_normSq_le heB i, abs_coord_le_sqrt_of_normSq_le hNotMem i⟩) (fun y hy => by
      obtain ⟨-, -, hy₁, -, hThirdAux2, hSpec2, -⟩ := hS.mem_toFinset.mp hy
      exact ⟨hy₁, hThirdAux2, content2 y, primitivePart y, eq_content_smul_primitive2 y, hSpec2⟩)
  exact hT.trans (mul_le_mul_of_nonneg_left (sqrt_rpow_inv_ceil_le_rpow hε hB') (Nat.cast_nonneg _))

end ArithmeticCore.IntegralPointCounting2.SphereAdditiveEnergy
