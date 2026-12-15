/- Reading edition
Constructs a polynomial basis with monic pole orders distinct modulo k by showing that
representatives covering all attainable pole orders generate the algebra.
-/

import P.GeometricBounds.D.DistinctPoleResiduesAndCoefficients

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : WeightedPlaneAndMonicCoefficients k d}

private theorem poly_span_of_pole_order_cover (hA : HasGapCount A γ) (hφ : IsMonicPole k φ.1) {n : Fin k → ℕ}
    (hb : ∀ a, IsMonicPole (n a) (b a).1) (hn : ∀ (j : ℕ) (z : A), IsMonicPole j z.1 → ∃ a e, e * k + n a = j) (m : ℕ)
    (y : A) (hy : PoleOrderLe (m - 1) y.1) : ∃ q : Fin k → ℂ[X], y = ∑ a, aeval φ (q a) * b a := by
  classical
  induction m generalizing y with
  | zero => exact ⟨0, by simpa using hA.projector_eq_zero_of_radius_lt y.2 (by simpa using hy)⟩
  | succ m ih =>
    replace hy : PoleOrderLe m y.1 := hy.mono (by omega)
    by_cases hc : y.1.coeff (-m) = 0
    · exact ih y (hy.lower_of_coeff_eq_zero hc)
    obtain ⟨a, e, he⟩ := hn m ((y.1.coeff (-m))⁻¹ • y) (by
      rw [coe_smul4]
      exact ⟨by rw [HahnSeries.coeff_smul, smul_eq_mul, inv_mul_cancel₀ hc], hy.smul _⟩)
    have hz : IsMonicPole m (φ ^ e * b a).1 := he ▸ (hφ.pow e).mul (hb a)
    obtain ⟨q, hq⟩ := ih (y - y.1.coeff (-m) • (φ ^ e * b a)) (by
      rw [Subalgebra.coe_sub, coe_smul4]
      exact hz.reduce_leading_term hy)
    refine ⟨q + Pi.single a (C (y.1.coeff (-m)) * X ^ e), ?_⟩
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, ← hq]
    rw [Finset.sum_eq_single a (fun a' _ h => by simp [h]) (by simp)]
    simp [Algebra.smul_def, mul_assoc]

theorem exists_distinct_pole_poly_basis (hA : HasGapCount A γ) (hk : 0 < k) (hφ : IsMonicPole k φ.1) (hf : IsMonicPole (k + 1) f.1) :
    ∃ (n : Fin k → ℕ) (b : Fin k → A), IsDistinctPoleFamily n (fun a => (b a).1) ∧ IsPolyBasis φ b := by
  classical
  have hex : ∀ a : Fin k, ∃ n : ℕ, n % k = a ∧ ∃ y : A, IsMonicPole n y.1 := fun a =>
    ⟨a * (k + 1), by rw [Nat.mul_succ, Nat.mul_add_mod', Nat.mod_eq_of_lt a.2], f ^ (a : ℕ), hf.pow a⟩
  choose b hb using fun a => (Nat.find_spec (hex a)).2
  have hn : ∀ a, Nat.find (hex a) % k = a := fun a => (Nat.find_spec (hex a)).1
  have hg : IsDistinctPoleFamily (fun a => Nat.find (hex a)) fun a => (b a).1 :=
    ⟨hb, fun a a' h => Fin.ext ((hn a).symm.trans (Eq.trans h (hn a')))⟩
  refine ⟨_, b, hg, fun y => existsUnique_of_exists_of_unique ?_ fun q q' hq hq' => ?_⟩
  · obtain ⟨m, hm⟩ := exists_nat2 y.1
    refine poly_span_of_pole_order_cover hA hφ hb (fun j z hz => ?_) (m + 1) y (hm.mono (by omega))
    let a : Fin k := ⟨j % k, Nat.mod_lt j hk⟩
    obtain ⟨e, he⟩ := (Nat.modEq_iff_dvd' (Nat.find_min' (hex a) ⟨rfl, z, hz⟩)).1 (hn a)
    have hle : Nat.find (hex a) ≤ j := Nat.find_min' (hex a) ⟨rfl, z, hz⟩
    exact ⟨a, e, by rw [mul_comm, ← he, Nat.sub_add_cancel hle]⟩
  · refine sub_eq_zero.1 (hg.projector_eq_zero_of_radius_lt hφ ?_)
    have h := congrArg Subtype.val (hq.symm.trans hq')
    simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, coe_aeval2] at h
    simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, h, sub_self]

end ArithmeticCore.MilnorWood2.LaurentBasics
