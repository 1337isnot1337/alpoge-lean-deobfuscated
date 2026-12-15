/- Reading edition
Decomposes ring elements uniquely into a linear combination of nongap generators below 2g
and polynomial multiples of k consecutive generators starting at 2g.
-/

import P.GeometricBounds.D.DistinctPoleResiduesAndCoefficients

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.LaurentBasics
open Genus2

abbrev ActiveKeysBounded (g : ℕ) (G : Finset ℕ) : Type := {j : Fin (2 * g) // j.1 ∉ G}

variable {R : Type} [CommRing R] {g k : ℕ} {C : SaturatedFiltration R g} {φ : R⸨X⸩}

theorem card_activeKeys_eq_genus (hC : C.IsStandard) : Fintype.card (ActiveKeysBounded g C.order_nonpos_and_gap_encard_eq) = g := by
  have : (Finset.univ.filter fun j : Fin (2 * g) => j.1 ∈ C.order_nonpos_and_gap_encard_eq).card = C.order_nonpos_and_gap_encard_eq.card :=
    Finset.card_bij (fun j _ => j.1) (fun _ hj => (Finset.mem_filter.1 hj).2) (fun _ _ _ _ => Fin.ext)
      fun i hi => ⟨⟨i, (hC.range i hi).2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype, this, hC.card]
  omega

theorem f_mem_ring5 (C : SaturatedFiltration R g) (j : ℕ) : C.f j ∈ C.ring := by
  exact Algebra.subset_adjoin ⟨j, rfl⟩

theorem isMonicPole_f (hL : StandardFiltrationSpan) (hC : C.IsStandard) {j : ℕ} (hj : 2 * g ≤ j) : IsMonicPole j (C.f j) := by
  have hj' : j ∉ C.order_nonpos_and_gap_encard_eq := fun h => by have := (hC.range j h).2; omega
  refine ⟨(hC.coeffSingle j hj' j hj').trans (ite_eq_left rfl), fun n hn => (hL g R C hC).2.2.1 j n hn (by omega)⟩

theorem exists_low_and_polynomial_expansion (hL : StandardFiltrationSpan) (hC : C.IsStandard) (hk : 0 < k) (hφ : φ ∈ C.ring) (hm : IsMonicPole k φ)
    {y : R⸨X⸩} (hy : y ∈ C.ring) : ∃ (r : ActiveKeysBounded g C.order_nonpos_and_gap_encard_eq → R) (q : Fin k → R[X]),
      y = ∑ j, r j • C.f j.1 + ∑ a, aeval φ (q a) * C.f (2 * g + a) := by
  obtain ⟨m, hm'⟩ : ∃ m : ℕ, PoleOrderLe ((2 * g + m : ℕ) - 1) y :=
    let ⟨m, h⟩ := exists_nat2 y
    ⟨m + 1, h.mono (by omega)⟩
  induction m generalizing y with
  | zero =>
    refine ⟨fun j => y.coeff (-(j.1 : ℤ)), 0, ?_⟩
    have h := (hL g R C hC).2.1 y hy (2 * g) (hm'.mono (by omega))
    rw [Finset.sum_range_succ, hm' _ (by omega), zero_smul, add_zero, Finset.sum_range,
      ← Fintype.sum_subtype_add_sum_subtype (fun j : Fin (2 * g) => j.1 ∈ C.order_nonpos_and_gap_encard_eq),
      Finset.sum_eq_zero (fun j _ => by rw [hC.zero _ j.2, smul_zero]), zero_add] at h
    simpa using h
  | succ m ih =>
    let a₀ : Fin k := ⟨m % k, Nat.mod_lt m hk⟩
    have hz : IsMonicPole (2 * g + m) (φ ^ (m / k) * C.f (2 * g + a₀)) := by
      have := (hm.pow (m / k)).mul (isMonicPole_f hL hC (Nat.le_add_right (2 * g) a₀))
      rwa [add_left_comm, Nat.div_add_mod'] at this
    have hz' : φ ^ (m / k) * C.f (2 * g + a₀) ∈ C.ring := mul_mem (pow_mem hφ _) (f_mem_ring5 C _)
    obtain ⟨r, q, h⟩ := ih (sub_mem hy (smul_mem4 _ hz')) (hz.reduce_leading_term (hm'.mono (by omega)))
    refine ⟨r, q + Pi.single a₀ (monomial (m / k) (y.coeff (-(2 * g + m : ℕ)))), ?_⟩
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    rw [← add_assoc, ← h, Fintype.sum_eq_single a₀ fun a ha => by rw [Pi.single_eq_of_ne ha, map_zero, zero_mul],
      Pi.single_eq_same, aeval_monomial, mul_assoc, algebraMap_mul_eq_smul2, sub_add_cancel]

theorem low_and_polynomial_eq_zero (hL : StandardFiltrationSpan) (hC : C.IsStandard) (hm : IsMonicPole k φ) {r : ActiveKeysBounded g C.order_nonpos_and_gap_encard_eq → R}
    {q : Fin k → R[X]} (h : ∑ j, r j • C.f j.1 + ∑ a, aeval φ (q a) * C.f (2 * g + a) = 0) : r = 0 ∧ q = 0 := by
  have hPoleOrderLe : PoleOrderLe ((2 * g : ℕ) - 1) (∑ j, r j • C.f j.1) := PoleOrderLe.finset_sum15 fun j _ => PoleOrderLe.smul _ fun n hn =>
    (hL g R C hC).2.2.1 _ n (by have := j.1.2; omega) (by omega)
  have hq : q = 0 := by
    ext a e
    refine (distinct_poles_of_consecutive_orders fun a => isMonicPole_f hL hC (Nat.le_add_right _ _)).coeff_eq_zero_of_lt_poleOrder
      (m := (2 * g : ℕ) - 1) hm ?_ (by omega)
    rw [eq_neg_of_add_eq_zero_right h, ← zero_sub]
    exact PoleOrderLe.zero22.sub2 hPoleOrderLe
  refine ⟨funext fun i => ?_, hq⟩
  have := congrArg (·.coeff (-(i.1 : ℤ))) h
  simp only [hq, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero, HahnSeries.coeff_sum,
    HahnSeries.coeff_smul, HahnSeries.coeff_zero] at this
  rwa [Fintype.sum_eq_single i fun j hj => ?_, hC.coeffSingle _ i.2 _ i.2, ite_eq_left rfl, smul_eq_mul, mul_one] at this
  rw [hC.coeffSingle _ j.2 _ i.2, ite_eq_right fun e => hj (Subtype.ext (Fin.ext e)).symm, smul_zero]

end ArithmeticCore.MilnorWood2.LaurentBasics
