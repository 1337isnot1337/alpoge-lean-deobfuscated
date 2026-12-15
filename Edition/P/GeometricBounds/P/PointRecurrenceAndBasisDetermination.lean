/- Reading edition
Characterizes points by normalization, gap vanishing, a recurrence and finitely many
product identities, then recovers initial coordinates from evaluations on a transformed
basis.
-/

import P.GeometricBounds.M.MarkedHeightReductionDependencies
import P.GeometricBounds.S.StandardFiltrationGeneratorExpansions

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2
open Genus2 Genus2.LaurentFiltrations.Expansion2.BasisReduction.ScaledBasis

variable {R : Type} [CommRing R] {g : ℕ}

private theorem exists_coeff_neg_eq_zero_of_ge (y : R⸨X⸩) : ∃ N : ℕ, ∀ l, N ≤ l → y.coeff (-(l : ℤ)) = 0 := by
  obtain ⟨N, hN⟩ := (finite_nonzero_nonpos_coeffs y).bddAbove
  refine ⟨N + 1, fun l hl => ?_⟩
  by_contra h
  have := hN h
  omega

private theorem value_eq_sum_range (p : ℕ → R) {y : R⸨X⸩} {N : ℕ} (h : ∀ l, N ≤ l → y.coeff (-(l : ℤ)) = 0) :
    nonpositiveCoeffPairing p y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) * p l := by
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h'
  exact hl (by simp [h l (not_lt.mp h')])

private def valueLinearMap (p : ℕ → R) : R⸨X⸩ →ₗ[R] R where
  toFun := nonpositiveCoeffPairing p
  map_add' y z := by
    obtain ⟨M, hM⟩ := exists_coeff_neg_eq_zero_of_ge y
    obtain ⟨N, hN⟩ := exists_coeff_neg_eq_zero_of_ge z
    rw [value_eq_sum_range p (N := M + N) fun l hl => by
        rw [HahnSeries.coeff_add, hM l (by omega), hN l (by omega), add_zero],
      value_eq_sum_range p (N := M + N) fun l hl => hM l (by omega),
      value_eq_sum_range p (N := M + N) fun l hl => hN l (by omega), ← Finset.sum_add_distrib]
    simp [add_mul]
  map_smul' r y := by
    obtain ⟨N, hN⟩ := exists_coeff_neg_eq_zero_of_ge y
    rw [value_eq_sum_range p (N := N) fun l hl => by rw [HahnSeries.coeff_smul, hN l hl, smul_zero],
      value_eq_sum_range p hN, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    simp [mul_assoc]

private theorem value_add6 (p : ℕ → R) (y z : R⸨X⸩) : nonpositiveCoeffPairing p (y + z) = nonpositiveCoeffPairing p y + nonpositiveCoeffPairing p z :=
  (valueLinearMap p).map_add y z

private theorem value_sum_smul (p : ℕ → R) (s : Finset ℕ) (c : ℕ → R) (y : ℕ → R⸨X⸩) :
    nonpositiveCoeffPairing p (∑ l ∈ s, c l • y l) = ∑ l ∈ s, c l * nonpositiveCoeffPairing p (y l) := by
  show valueLinearMap p _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => (valueLinearMap p).map_smul (c l) (y l)

private theorem value_monic_pole (p : ℕ → R) {j : ℕ} {y : R⸨X⸩} (hy : IsMonicPole j y) :
    nonpositiveCoeffPairing p y = ∑ l ∈ Finset.range j, y.coeff (-(l : ℤ)) * p l + p j := by
  rw [value_eq_sum_range p (N := j + 1) fun l hl => hy.2 _ (by omega), Finset.sum_range_succ, hy.1, one_mul]

private theorem value_f_eq {C : SaturatedFiltration R g} (hC : C.IsStandard) {p : ℕ → R} (hp : ∀ j ∈ C.order_nonpos_and_gap_encard_eq, p j = 0) (a : ℕ) :
    nonpositiveCoeffPairing p (C.f a) = p a := by
  by_cases ha : a ∈ C.order_nonpos_and_gap_encard_eq
  · rw [hC.zero a ha, hp a ha]
    simp [nonpositiveCoeffPairing]
  · refine (finsum_eq_single _ a fun l hl => ?_).trans ?_
    · by_cases hlg : l ∈ C.order_nonpos_and_gap_encard_eq
      · rw [hp l hlg, mul_zero]
      · rw [hC.coeffSingle a ha l hlg]
        simp [hl]
    · rw [hC.coeffSingle a ha a ha]
      simp

private theorem eq_sum_range_coeff_smul_f2 {C : SaturatedFiltration R g} (hC : C.IsStandard) {y : R⸨X⸩} (hy : y ∈ C.ring) {N : ℕ}
    (h : ∀ l, N ≤ l → y.coeff (-(l : ℤ)) = 0) : y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) • C.f l := by
  refine ((mem_ring_iff_eq_finsum_coeff_smul C hC y).mp hy).trans (finsum_eq_sum_of_support_subset _ fun l hl => ?_)
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra h'
  exact hl (by simp [h l (not_lt.mp h')])

private theorem basis_mem_ring (C : SaturatedFiltration R g) (a : ℕ) : C.f a ∈ C.ring := Algebra.subset_adjoin ⟨a, rfl⟩

private theorem value_mul_two_genus_of_basis {C : SaturatedFiltration R g} (hC : C.IsStandard) {p : ℕ → R}
    (hs : ∀ k, nonpositiveCoeffPairing p (C.f (2 * g) * C.f k) = p (2 * g) * nonpositiveCoeffPairing p (C.f k)) {y : R⸨X⸩} (hy : y ∈ C.ring) :
    nonpositiveCoeffPairing p (C.f (2 * g) * y) = p (2 * g) * nonpositiveCoeffPairing p y := by
  obtain ⟨N, hN⟩ := exists_coeff_neg_eq_zero_of_ge y
  have hy' := eq_sum_range_coeff_smul_f2 hC hy hN
  calc nonpositiveCoeffPairing p (C.f (2 * g) * y)
      = nonpositiveCoeffPairing p (∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) • (C.f (2 * g) * C.f l)) := by
        conv_lhs => rw [hy']
        simp only [Finset.mul_sum, ← HahnSeries.C_mul_eq_smul]
        exact congrArg _ (Finset.sum_congr rfl fun l _ => by ring)
    _ = p (2 * g) * nonpositiveCoeffPairing p y := by
        conv_rhs => rw [hy']
        rw [value_sum_smul, value_sum_smul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [hs]; ring

private theorem monic_pole_two_genus_mul_basis {C : SaturatedFiltration R g} (hC : C.IsStandard) {j : ℕ} (hj : 4 * g ≤ j) :
    IsMonicPole j (C.f (2 * g) * C.f (j - 2 * g)) := by
  have := is_monic_pole_mul2 (is_monic_pole_f_of_two_mul_genus_le C hC le_rfl) (is_monic_pole_f_of_two_mul_genus_le C hC (j := j - 2 * g) (by omega))
  rwa [show 2 * g + (j - 2 * g) = j by omega] at this

private theorem is_point_iff_recurrence_and_products (hg : 0 < g) {C : SaturatedFiltration R g} (hC : C.IsStandard) (p : ℕ → R) :
    IsPoint2 C p ↔ p 0 = 1 ∧ (∀ j ∈ C.order_nonpos_and_gap_encard_eq, p j = 0) ∧ (∀ j > 4 * g + 1, p j = p (2 * g) * p (j - 2 * g) -
      ∑ l ∈ Finset.range j, (C.f (2 * g) * C.f (j - 2 * g)).coeff (-(l : ℤ)) * p l) ∧
    ∀ a ≤ 4 * g + 1, ∀ b ≤ 4 * g + 1, p a * p b = nonpositiveCoeffPairing p (C.f a * C.f b) := by
  constructor
  · rintro ⟨h0, hZeroOn2, hmul⟩
    refine ⟨h0, hZeroOn2, fun j hj => ?_, fun a _ b _ => hmul a b⟩
    rw [hmul, value_monic_pole p (monic_pole_two_genus_mul_basis hC (by omega))]
    ring
  · rintro ⟨h0, hZeroOn2, hrec, hmul⟩
    refine ⟨h0, hZeroOn2, ?_⟩
    have hs : ∀ k, nonpositiveCoeffPairing p (C.f (2 * g) * C.f k) = p (2 * g) * nonpositiveCoeffPairing p (C.f k) := fun k => by
      rw [value_f_eq hC hZeroOn2 k]
      by_cases hk : k ≤ 4 * g + 1
      · exact (hmul _ (by omega) _ hk).symm
      · have hm := monic_pole_two_genus_mul_basis hC (j := 2 * g + k) (by omega)
        have hr := hrec (2 * g + k) (by omega)
        rw [show 2 * g + k - 2 * g = k by omega] at hm hr
        rw [value_monic_pole p hm, hr]
        ring
    have key : ∀ n a b, a + b < n → nonpositiveCoeffPairing p (C.f a * C.f b) = p a * p b := by
      intro n
      induction n with
      | zero => intro a b h; omega
      | succ n ih =>
        have hMulComp : ∀ a b, a + b < n + 1 → 4 * g + 1 < a → nonpositiveCoeffPairing p (C.f a * C.f b) = p a * p b := by
          intro a b hab ha
          obtain ⟨r, hr⟩ : ∃ r, r = C.f a - C.f (2 * g) * C.f (a - 2 * g) := ⟨_, rfl⟩
          have hAuxA := is_monic_pole_f_of_two_mul_genus_le C hC (j := a) (by omega)
          have hOrderA := monic_pole_two_genus_mul_basis hC (j := a) (by omega)
          have hrN : ∀ l, a ≤ l → r.coeff (-(l : ℤ)) = 0 := by
            intro l hl
            rcases hl.lt_or_eq with hl | rfl
            · rw [hr, HahnSeries.coeff_sub, hAuxA.2 _ (by omega), hOrderA.2 _ (by omega), sub_zero]
            · rw [hr, HahnSeries.coeff_sub, hAuxA.1, hOrderA.1, sub_self]
          have hrmem : r ∈ C.ring := hr ▸ sub_mem (basis_mem_ring C a) (mul_mem (basis_mem_ring C _) (basis_mem_ring C _))
          have hExpand : C.f a = C.f (2 * g) * C.f (a - 2 * g) +
              ∑ l ∈ Finset.range a, r.coeff (-(l : ℤ)) • C.f l := by
            rw [← eq_sum_range_coeff_smul_f2 hC hrmem hrN, hr]
            ring
          have hpa : p a = p (2 * g) * p (a - 2 * g) + ∑ l ∈ Finset.range a, r.coeff (-(l : ℤ)) * p l := by
            rw [← value_f_eq hC hZeroOn2 a, hExpand, value_add6, hs, value_sum_smul, value_f_eq hC hZeroOn2]
            exact congrArg _ (Finset.sum_congr rfl fun l _ => by rw [value_f_eq hC hZeroOn2])
          have hProdExpand : C.f a * C.f b = C.f (2 * g) * (C.f (a - 2 * g) * C.f b) +
              ∑ l ∈ Finset.range a, r.coeff (-(l : ℤ)) • (C.f l * C.f b) := by
            rw [hExpand, add_mul, Finset.sum_mul, mul_assoc]
            simp only [← HahnSeries.C_mul_eq_smul, mul_assoc]
          rw [hProdExpand, value_add6, value_mul_two_genus_of_basis hC hs (mul_mem (basis_mem_ring C _) (basis_mem_ring C _)),
            ih _ _ (by omega), value_sum_smul, hpa, add_mul, Finset.sum_mul]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun l hl => by
              rw [ih _ _ (by simp at hl; omega)]
              ring
        intro a b hab
        by_cases ha : 4 * g + 1 < a
        · exact hMulComp a b hab ha
        by_cases hb : 4 * g + 1 < b
        · rw [mul_comm, hMulComp b a (by omega) hb, mul_comm]
        · exact (hmul a (by omega) b (by omega)).symm
    exact fun a b => (key (a + b + 1) a b (by omega)).symm

private theorem laurent_alg_equiv_map_smul (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (r : R) (x : R⸨X⸩) : Φ (r • x) = r • Φ x := by
  have hC : (HahnSeries.C r : R⸨X⸩) = algebraMap R R⸨X⸩ r := by simp [HahnSeries.algebraMap_apply']
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul, hC, AlgEquiv.commutes]

private theorem eq_of_value_eq {C C₀ : SaturatedFiltration R g} (hC : C.IsStandard) (hC₀ : C₀.IsStandard) {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C₀.EquivariantBasisChanges C μ Φ) {p p' : ℕ → R} (hZeroOn2 : ∀ j ∈ C.order_nonpos_and_gap_encard_eq, p j = 0 ∧ p' j = 0)
    (hValEq14 : ∀ l ≤ 4 * g + 1, nonpositiveCoeffPairing p (Φ (C₀.f l)) = nonpositiveCoeffPairing p' (Φ (C₀.f l))) {j : ℕ} (hj : j ≤ 4 * g + 1) :
    p j = p' j := by
  by_cases hjMem16 : j ∈ C.order_nonpos_and_gap_encard_eq
  · rw [(hZeroOn2 j hjMem16).1, (hZeroOn2 j hjMem16).2]
  have hFMem : C.f j ∈ C₀.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) := hiso.2 ▸ basis_mem_ring C j
  obtain ⟨y, hy, hPhiY⟩ := Subalgebra.mem_map.mp hFMem
  replace hPhiY : Φ y = C.f j := hPhiY
  have hbound : ∀ l, 4 * g + 1 < l → (C.f j).coeff (-(l : ℤ)) = 0 := fun l hl => by
    have hl' : l ∉ C.order_nonpos_and_gap_encard_eq := fun h => by have := (hC.range l h).2; omega
    rw [hC.coeffSingle j hjMem16 l hl']
    simp only [show l ≠ j by omega, ↓reduceIte]
  have hCoeffZero : ∀ l, 4 * g + 2 ≤ l → y.coeff (-(l : ℤ)) = 0 := by
    intro l hl
    by_contra hNonzero
    have hy0 : y ≠ 0 := fun h => hNonzero (by rw [h, HahnSeries.coeff_zero])
    have hOrderLe : y.order ≤ -(l : ℤ) := HahnSeries.order_le_of_coeff_ne_zero hNonzero
    have hch := hiso.1 y.order y fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
    have hne' : (C.f j).coeff y.order ≠ 0 := by
      rw [← hPhiY, hch.2]
      exact (Units.mul_right_eq_zero _).not.mpr (HahnSeries.coeff_order_eq_zero.not.mpr hy0)
    have hm : (((-y.order).toNat : ℕ) : ℤ) = -y.order := Int.toNat_of_nonneg (by omega)
    apply hne'
    have := hbound (-y.order).toNat (by omega)
    rwa [hm, neg_neg] at this
  have hfExpansion : C.f j = ∑ l ∈ Finset.range (4 * g + 2), y.coeff (-(l : ℤ)) • Φ (C₀.f l) := by
    calc C.f j = Φ y := hPhiY.symm
      _ = Φ (∑ l ∈ Finset.range (4 * g + 2), y.coeff (-(l : ℤ)) • C₀.f l) :=
          congrArg Φ (eq_sum_range_coeff_smul_f2 hC₀ hy hCoeffZero)
      _ = _ := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun l _ => laurent_alg_equiv_map_smul Φ _ _
  rw [← value_f_eq hC (fun i hi => (hZeroOn2 i hi).1) j, ← value_f_eq hC (fun i hi => (hZeroOn2 i hi).2) j, hfExpansion,
    value_sum_smul, value_sum_smul]
  exact Finset.sum_congr rfl fun l hl => by rw [hValEq14 l (by simp at hl; omega)]

theorem uniform_bound_theorem : PointRecurrenceReduction := fun _ _ _ _ _ _ hg hC =>
  ⟨is_point_iff_recurrence_and_products hg hC _, fun _ _ _ _ hC₀ hiso hZeroOn2 hValEq14 _ hj => eq_of_value_eq hC hC₀ hiso hZeroOn2 hValEq14 hj⟩

end ArithmeticCore.MilnorWood2.StepBounds.Scheme2
