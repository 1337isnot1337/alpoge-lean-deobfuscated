/- Reading edition
Computes the coefficient of z⁻¹ in φ(f·δg) as an antisymmetric weighted sum of Laurent
coefficients of f and g, when zⁿf and zⁿg are integral.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.L.LaurentEmbeddingCoefficientCalculus

namespace ArithmeticCore.ValuedFunctionFields.LaurentTruncation.ResiduePairing

open LaurentTruncation.LaurentEmbedding

variable {k F : Type} [Field k] [Field F] [Algebra k F] (P : Place5 k F)

theorem residue_coeff_neg_one_formula (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (δ : Derivation k F F) (hDeltaZ : δ z = 1) (hDerivMem21 : ∀ w ∈ P.R, δ w ∈ P.R)
    (n : ℕ) {f g : F} (hf : z ^ n * f ∈ P.R) (hg : z ^ n * g ∈ P.R) :
    (φ (f * δ g)).coeff (-1) =
    ∑ t ∈ Finset.range n, ((t : k) + 1) * ((φ f).coeff (-((t : ℤ) + 1)) * (φ g).coeff ((t : ℤ) + 1) -
      (φ g).coeff (-((t : ℤ) + 1)) * (φ f).coeff ((t : ℤ) + 1)) := by
  have hzNe : z ≠ 0 := uniformizer_ne_zero7 φ hz
  have hzMem : z ∈ P.R := (hR z).2 fun i hi => by
    rw [hz]
    exact HahnSeries.coeff_single_of_ne (by omega)
  obtain ⟨w, hw, hExpand⟩ := exists_taylor_remainder P φ hz hR hg (2 * n + 1)
  have hgExpand : g = ∑ j ∈ Finset.range (2 * n + 1),
      (φ g).coeff ((j : ℤ) - n) • z ^ ((j : ℤ) - n) + z ^ (n + 1) * w := by
    have h1 : g = z ^ (-(n : ℤ)) * (z ^ n * g) := by
      rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hzNe, neg_add_cancel, zpow_zero, one_mul]
    conv_lhs => rw [h1]
    rw [hExpand, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [coeff_pow_mul φ hz, mul_smul_comm, ← zpow_natCast, ← zpow_add₀ hzNe,
        neg_add_eq_sub]
    · rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ hzNe, ← zpow_natCast]
      congr 2
      push_cast
      ring
  have hDerivPow : ∀ l : ℤ, δ (z ^ l) = (l : F) * z ^ (l - 1) := by
    intro l
    rw [Derivation.leibniz_zpow, hDeltaZ, smul_eq_mul, mul_one, zsmul_eq_mul]
  have hResidue : ∀ (a : k) (l : ℤ), (φ (f * (a • ((l : F) * z ^ (l - 1))))).coeff (-1) =
      a * l * (φ f).coeff (-l) := by
    intro a l
    have h2 : f * (a • ((l : F) * z ^ (l - 1))) = (a * l) • (f * z ^ (l - 1)) := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_intCast]
      ring
    rw [h2, coeff_smul2, coeff_mul_zpow φ hz]
    congr 2
    ring
  have hTailMem : f * δ (z ^ (n + 1) * w) ∈ P.R := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, hDeltaZ, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      nsmul_eq_mul, mul_one, Nat.add_sub_cancel]
    have h3 : f * (z ^ (n + 1) * δ w + w * ((↑(n + 1) : F) * z ^ n)) =
        z * (z ^ n * f) * δ w + (↑(n + 1) : F) * (z ^ n * f) * w := by ring
    rw [h3]
    exact add_mem (mul_mem (mul_mem hzMem hf) (hDerivMem21 w hw))
      (mul_mem (mul_mem (natCast_mem _ _) hf) hw)
  have hlhs : (φ (f * δ g)).coeff (-1) = ∑ j ∈ Finset.range (2 * n + 1),
      (φ g).coeff ((j : ℤ) - n) * (((j : ℤ) - n : ℤ) : k) * (φ f).coeff (-((j : ℤ) - n)) := by
    conv_lhs => rw [hgExpand]
    rw [map_add, map_sum, mul_add, Finset.mul_sum, map_add, HahnSeries.coeff_add, map_sum,
      HahnSeries.coeff_sum, (hR _).1 hTailMem (-1) (by norm_num), add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Derivation.map_smul, hDerivPow, hResidue]
  rw [hlhs, show 2 * n + 1 = n + (n + 1) by ring, Finset.sum_range_add, Finset.sum_range_succ',
    ← Finset.sum_range_reflect, ← add_assoc, ← Finset.sum_add_distrib]
  have hIdxZero : (((n + 0 : ℕ) : ℤ) - n : ℤ) = 0 := by push_cast; ring
  rw [hIdxZero, Int.cast_zero, mul_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun t ht => ?_
  have htLt : t < n := Finset.mem_range.1 ht
  have e1 : (((n - 1 - t : ℕ) : ℤ) - n : ℤ) = -((t : ℤ) + 1) := by omega
  have e2 : (((n + (t + 1) : ℕ) : ℤ) - n : ℤ) = (t : ℤ) + 1 := by push_cast; ring
  rw [e1, e2, neg_neg]
  push_cast
  ring

end ArithmeticCore.ValuedFunctionFields.LaurentTruncation.ResiduePairing
