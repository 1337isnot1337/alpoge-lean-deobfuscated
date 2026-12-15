/- Reading edition
Defines truncation operators removing principal Laurent coefficients at a place and proves
the diagonal trace of a commutator of truncated multiplications equals a weighted residue
pairing of the two functions.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap
import P.Arithmetic.L.LaurentEmbeddingCoefficientCalculus

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

namespace LaurentTruncation.CommutatorTrace

open LaurentTruncation.LaurentEmbedding

variable {k F : Type} [Field k] [Field F] [Algebra k F] (P : Place5 k F)

noncomputable def laurentCoeffLinearMap (φ : F →ₐ[k] LaurentSeries k) (i : ℤ) : F →ₗ[k] k where
  toFun x := (φ x).coeff i
  map_add' x y := by rw [map_add, HahnSeries.coeff_add]
  map_smul' c x := by
    rw [coeff_smul2, RingHom.id_apply, smul_eq_mul]

noncomputable def subtractPrincipalPart (φ : F →ₐ[k] LaurentSeries k) (z : F) (n : ℕ) : F →ₗ[k] F :=
  LinearMap.id - ∑ j ∈ Finset.range n, (laurentCoeffLinearMap φ (-((j : ℤ) + 1))).smulRight (z ^ (-((j : ℤ) + 1)))

private theorem truncate_apply (φ : F →ₐ[k] LaurentSeries k) (z : F) (n : ℕ)
    (x : F) : subtractPrincipalPart φ z n x =
      x - ∑ j ∈ Finset.range n, (φ x).coeff (-((j : ℤ) + 1)) • z ^ (-((j : ℤ) + 1)) := by
  simp [subtractPrincipalPart, laurentCoeffLinearMap, LinearMap.sum_apply]

private theorem coeff_truncate2 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (n : ℕ) (x : F) (i : ℤ) :
    (φ (subtractPrincipalPart φ z n x)).coeff i = (φ x).coeff i -
      ∑ j ∈ Finset.range n, if i = -((j : ℤ) + 1) then (φ x).coeff (-((j : ℤ) + 1)) else 0 := by
  rw [truncate_apply, map_sub, HahnSeries.coeff_sub, map_sum, HahnSeries.coeff_sum]
  simp only [coeff_smul2, coeff_zpow_uniformizer2 φ hz, mul_ite, mul_one, mul_zero]

private theorem coeff_truncate_of_nonneg (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (n : ℕ) (x : F) {i : ℤ} (hi : 0 ≤ i) :
    (φ (subtractPrincipalPart φ z n x)).coeff i = (φ x).coeff i := by
  rw [coeff_truncate2 φ hz, Finset.sum_eq_zero (fun j _ => ite_eq_right_iff.2 (fun _ => by omega)), sub_zero]

theorem truncate_mem_valuationRing (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (n : ℕ) {x : F} (hx : ∀ i < -(n : ℤ), (φ x).coeff i = 0) : subtractPrincipalPart φ z n x ∈ P.R := by
  rw [hR]
  intro i hi
  rw [coeff_truncate2 φ hz]
  by_cases hiLt9 : i < -(n : ℤ)
  · rw [hx i hiLt9, Finset.sum_eq_zero (fun j hj => ite_eq_right_iff.2 (fun _ => by simp at hj; omega)), sub_zero]
  · have hmem : (-i - 1).toNat ∈ Finset.range n := Finset.mem_range.2 (by omega)
    rw [Finset.sum_eq_single_of_mem _ hmem (fun b _ hb => ite_eq_right_iff.2 (fun _ => by omega)), ite_eq_left_iff.2 (fun h => absurd (by omega) h)]
    have : -(((-i - 1).toNat : ℤ) + 1) = i := by omega
    rw [this, sub_self]

theorem truncate_eq_self_of_mem (φ : F →ₐ[k] LaurentSeries k) (z : F)
    (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (n : ℕ) {x : F} (hx : x ∈ P.R) : subtractPrincipalPart φ z n x = x := by
  rw [truncate_apply, Finset.sum_eq_zero (fun j _ => by rw [(hR x).1 hx _ (by omega), zero_smul]),
    sub_zero]

private theorem coeff_mul_truncate (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (n : ℕ) (a y : F) (i : ℤ) :
    (φ (a * subtractPrincipalPart φ z n y)).coeff i = (φ (a * y)).coeff i -
      ∑ j ∈ Finset.range n, (φ y).coeff (-((j : ℤ) + 1)) * (φ a).coeff (i + ((j : ℤ) + 1)) := by
  rw [truncate_apply, mul_sub, Finset.mul_sum, map_sub, HahnSeries.coeff_sub, map_sum,
    HahnSeries.coeff_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, coeff_smul2, coeff_mul_zpow φ hz, sub_neg_eq_add]

private theorem double_sum_reindex (H : ℕ → k) (n : ℕ) :
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (n - i), H (i + j + 1) =
      ∑ t ∈ Finset.range n, ((t : k) + 1) * H (t + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ∀ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i), H (i + j + 1) =
        ∑ j ∈ Finset.range (n - i), H (i + j + 1) + H (n + 1) := by
      intro i hi
      have hi' : i ≤ n := by simp at hi; omega
      rw [show n + 1 - i = (n - i) + 1 by omega, Finset.sum_range_succ,
        show i + (n - i) + 1 = n + 1 by omega]
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib,
      Finset.sum_range_succ (fun i => ∑ j ∈ Finset.range (n - i), H (i + j + 1)), Nat.sub_self,
      Finset.sum_range_zero, add_zero, ih, Finset.sum_const, Finset.card_range,
      Finset.sum_range_succ, nsmul_eq_mul]
    push_cast
    ring

private theorem double_sum_reindex_of_vanishing (H : ℕ → k) (n : ℕ) (hH : ∀ t, n < t → H t = 0) :
    ∑ i ∈ Finset.range (2 * n), ∑ j ∈ Finset.range n, H (i + j + 1) =
      ∑ t ∈ Finset.range n, ((t : k) + 1) * H (t + 1) := by
  rw [two_mul, Finset.sum_range_add, ← double_sum_reindex H n]
  rw [Finset.sum_eq_zero (s := Finset.range n) (f := fun x => ∑ j ∈ Finset.range n, H (n + x + j + 1))
    (fun x _ => Finset.sum_eq_zero fun j _ => hH _ (by omega)), add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  conv_lhs => rw [show n = (n - i) + i by omega]
  rw [Finset.sum_range_add]
  have h0 : ∑ x ∈ Finset.range i, H (i + (n - i + x) + 1) = 0 :=
    Finset.sum_eq_zero fun j _ => hH _ (by omega)
  rw [h0, add_zero]

theorem trace_commutator_eq_residue_pairing (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (n : ℕ) {f g : F} (hf : z ^ n * f ∈ P.R) (hg : z ^ n * g ∈ P.R) :
    ∑ i ∈ Finset.range (2 * n), (φ ((subtractPrincipalPart φ z n ∘ₗ LinearMap.mulLeft k f ∘ₗ
      subtractPrincipalPart φ z n ∘ₗ LinearMap.mulLeft k g - subtractPrincipalPart φ z n ∘ₗ LinearMap.mulLeft k g ∘ₗ
      subtractPrincipalPart φ z n ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i =
    ∑ t ∈ Finset.range n, ((t : k) + 1) * ((φ f).coeff (-((t : ℤ) + 1)) * (φ g).coeff ((t : ℤ) + 1) -
      (φ g).coeff (-((t : ℤ) + 1)) * (φ f).coeff ((t : ℤ) + 1)) := by
  have hCoeffZero : ∀ {h : F}, z ^ n * h ∈ P.R → ∀ m : ℤ, m < -(n : ℤ) → (φ h).coeff m = 0 := by
    intro h hh m hm
    have := (hR _).1 hh (m + n) (by omega)
    rwa [coeff_pow_mul φ hz, add_sub_cancel_right] at this
  set H : ℕ → k := fun t => (φ f).coeff (-(t : ℤ)) * (φ g).coeff (t : ℤ) -
    (φ g).coeff (-(t : ℤ)) * (φ f).coeff (t : ℤ) with hHDef
  have hH : ∀ t, n < t → H t = 0 := by
    intro t ht
    simp only [hHDef, hCoeffZero hf (-(t : ℤ)) (by omega), hCoeffZero hg (-(t : ℤ)) (by omega), zero_mul, sub_zero]
  have hCoeffIter : ∀ i : ℕ, (φ ((subtractPrincipalPart φ z n ∘ₗ LinearMap.mulLeft k f ∘ₗ
      subtractPrincipalPart φ z n ∘ₗ LinearMap.mulLeft k g - subtractPrincipalPart φ z n ∘ₗ LinearMap.mulLeft k g ∘ₗ
      subtractPrincipalPart φ z n ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i =
      ∑ j ∈ Finset.range n, H (i + j + 1) := by
    intro i
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, map_sub,
      HahnSeries.coeff_sub]
    rw [coeff_truncate_of_nonneg φ hz _ _ (by omega), coeff_truncate_of_nonneg φ hz _ _ (by omega),
      coeff_mul_truncate φ hz, coeff_mul_truncate φ hz,
      show f * (g * z ^ i) = g * (f * z ^ i) by ring, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hHDef, ← zpow_natCast, coeff_mul_zpow φ hz]
    push_cast
    rw [show -((j : ℤ) + 1) - i = -((i : ℤ) + j + 1) by ring,
      show (i : ℤ) + ((j : ℤ) + 1) = (i : ℤ) + j + 1 by ring]
  rw [Finset.sum_congr rfl fun i _ => hCoeffIter i, double_sum_reindex_of_vanishing H n hH]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [hHDef]
  push_cast
  ring

end LaurentTruncation.CommutatorTrace

end ArithmeticCore.ValuedFunctionFields
