/- Reading edition
Identifies points of standard Laurent filtrations with algebra characters, derives a
recurrence determining their coordinates and proves unique transport under equivariant
basis changes.
-/

import P.GeometricBounds.M.MarkedHeightReductionDependencies
import P.GeometricBounds.S.StandardFiltrationRing
import P.GeometricBounds.L.LaurentFiltrationBaseChangeAndDescent

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2
open Genus2

variable {R : Type} [CommRing R] {g : ℕ}

private theorem neg_coeff_eventually_zero (y : R⸨X⸩) : ∃ N : ℕ, ∀ l ≥ N, y.coeff (-(l : ℤ)) = 0 :=
  ⟨(-y.order).toNat + 1, fun _ _ => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

private theorem value_eq_sum_range2 (p : ℕ → R) (y : R⸨X⸩) {N : ℕ} (hN : ∀ l ≥ N, y.coeff (-(l : ℤ)) = 0) :
    nonpositiveCoeffPairing p y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) * p l := by
  unfold nonpositiveCoeffPairing
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra h
  exact hl (by simp [hN l (by omega)])

private theorem value_zero (p : ℕ → R) : nonpositiveCoeffPairing p 0 = 0 := by
  simp [nonpositiveCoeffPairing]

private theorem value_add6 (p : ℕ → R) (y z : R⸨X⸩) : nonpositiveCoeffPairing p (y + z) = nonpositiveCoeffPairing p y + nonpositiveCoeffPairing p z := by
  obtain ⟨M, hM⟩ := neg_coeff_eventually_zero y
  obtain ⟨N, hN⟩ := neg_coeff_eventually_zero z
  rw [value_eq_sum_range2 p y (N := M + N) fun l hl => hM l (by omega),
    value_eq_sum_range2 p z (N := M + N) fun l hl => hN l (by omega),
    value_eq_sum_range2 p (y + z) (N := M + N) fun l hl => by
      rw [HahnSeries.coeff_add, hM l (by omega), hN l (by omega), add_zero],
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by rw [HahnSeries.coeff_add, add_mul]

private theorem value_smul2 (p : ℕ → R) (a : R) (y : R⸨X⸩) : nonpositiveCoeffPairing p (a • y) = a * nonpositiveCoeffPairing p y := by
  obtain ⟨N, hN⟩ := neg_coeff_eventually_zero y
  rw [value_eq_sum_range2 p y hN, value_eq_sum_range2 p (a • y) (N := N) fun l hl => by
      rw [HahnSeries.coeff_smul, hN l hl, smul_zero], Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]

private def valueLinearMap (p : ℕ → R) : R⸨X⸩ →ₗ[R] R where
  toFun := nonpositiveCoeffPairing p
  map_add' := value_add6 p
  map_smul' := value_smul2 p

private theorem value_basis_eq_coordinate {C : SaturatedFiltration R g} (hC : C.IsStandard) {p : ℕ → R} (hp : ∀ j ∈ C.order_nonpos_and_gap_encard_eq, p j = 0) (j : ℕ) :
    nonpositiveCoeffPairing p (C.f j) = p j := by
  by_cases hj : j ∈ C.order_nonpos_and_gap_encard_eq
  · rw [hC.zero j hj, hp j hj, value_zero]
  · unfold nonpositiveCoeffPairing
    rw [finsum_eq_single _ j fun l hl => ?_]
    · rw [hC.coeffSingle j hj j hj]
      simp
    · by_cases hlg : l ∈ C.order_nonpos_and_gap_encard_eq
      · rw [hp l hlg, mul_zero]
      · rw [hC.coeffSingle j hj l hlg]
        simp [hl]

private theorem value_mul_of_mem_span {C : SaturatedFiltration R g} (hC : C.IsStandard) {p : ℕ → R} (hp : IsPoint2 C p)
    {y z : R⸨X⸩} (hy : y ∈ Submodule.span R (Set.range C.f)) (hz : z ∈ Submodule.span R (Set.range C.f)) :
    nonpositiveCoeffPairing p (y * z) = nonpositiveCoeffPairing p y * nonpositiveCoeffPairing p z := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      rw [← hp.2.2 a b, value_basis_eq_coordinate hC hp.2.1, value_basis_eq_coordinate hC hp.2.1]
    | zero => rw [mul_zero, value_zero, mul_zero]
    | add u v _ _ hu hWitness => rw [mul_add, value_add6, value_add6, hu, hWitness, mul_add]
    | smul c u _ hu =>
      rw [← HahnSeries.C_mul_eq_smul, mul_left_comm, HahnSeries.C_mul_eq_smul, value_smul2,
        HahnSeries.C_mul_eq_smul, value_smul2, hu, mul_left_comm]
  | zero => rw [zero_mul, value_zero, zero_mul]
  | add u v _ _ hu hWitness => rw [add_mul, value_add6, value_add6, hu, hWitness, add_mul]
  | smul c u _ hu =>
    rw [← HahnSeries.C_mul_eq_smul, mul_assoc, HahnSeries.C_mul_eq_smul, value_smul2, HahnSeries.C_mul_eq_smul,
      value_smul2, hu, mul_assoc]

private theorem algebraMap_eq_C4 (r : R) : algebraMap R R⸨X⸩ r = HahnSeries.C r := by
  rw [HahnSeries.algebraMap_apply']
  simp

private theorem value_algebraMap3 {C : SaturatedFiltration R g} (hC : C.IsStandard) {p : ℕ → R} (hp : IsPoint2 C p) (r : R) :
    nonpositiveCoeffPairing p (algebraMap R R⸨X⸩ r) = r := by
  rw [algebraMap_eq_C4, ← mul_one (HahnSeries.C r), HahnSeries.C_mul_eq_smul, value_smul2, ← hC.one, value_basis_eq_coordinate hC hp.2.1, hp.1, mul_one]

private def pointEvalAlgHom (C : SaturatedFiltration R g) (hC : C.IsStandard) (p : ℕ → R) (hp : IsPoint2 C p) : C.ring →ₐ[R] R where
  toFun y := nonpositiveCoeffPairing p y.1
  map_one' := by
    show nonpositiveCoeffPairing p (1 : R⸨X⸩) = 1
    rw [← hC.one, value_basis_eq_coordinate hC hp.2.1, hp.1]
  map_mul' y z := value_mul_of_mem_span hC hp ((StandardFiltrationRing.mem_ring_iff_mem_span hC _).1 y.2)
    ((StandardFiltrationRing.mem_ring_iff_mem_span hC _).1 z.2)
  map_zero' := value_zero p
  map_add' y z := value_add6 p y.1 z.1
  commutes' r := value_algebraMap3 hC hp r

private theorem exists_point_of_algebra_character {C : SaturatedFiltration R g} (hC : C.IsStandard) (χ : C.ring →ₐ[R] R) :
    ∃ p, IsPoint2 C p ∧ ∀ y, χ y = nonpositiveCoeffPairing p y.1 := by
  let e : ℕ → C.ring := fun j => ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let p : ℕ → R := fun j => χ (e j)
  have key : ∀ y : C.ring, χ y = nonpositiveCoeffPairing p y.1 := by
    intro y
    obtain ⟨N, hN⟩ := neg_coeff_eventually_zero y.1
    have hy : y = ∑ l ∈ Finset.range N, y.1.coeff (-(l : ℤ)) • e l := by
      apply Subtype.ext
      refine ((StandardFiltrationRing.mem_ring_iff_eq_finsum_coeff_smul hC y.1).1 y.2).trans ?_
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range N) fun l hl => ?_]
      · simp only [e, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Algebra.smul_def, algebraMap_eq_C4, HahnSeries.C_mul_eq_smul]
      · rw [Finset.mem_coe, Finset.mem_range]
        by_contra h
        exact hl (by simp [hN l (by omega)])
    rw [value_eq_sum_range2 p y.1 hN]
    calc χ y = χ (∑ l ∈ Finset.range N, y.1.coeff (-(l : ℤ)) • e l) := congrArg χ hy
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, p]
  refine ⟨p, ⟨?_, fun j hj => ?_, fun a b => ?_⟩, key⟩
  · show χ (e 0) = 1
    rw [show e 0 = 1 from Subtype.ext hC.one, map_one]
  · show χ (e j) = 0
    rw [show e j = 0 from Subtype.ext (hC.zero j hj), map_zero]
  · show χ (e a) * χ (e b) = _
    rw [← map_mul, key]
    rfl

private theorem point_coordinate_recurrence {C : SaturatedFiltration R g} (hC : C.IsStandard) {p : ℕ → R} (hp : IsPoint2 C p) {j : ℕ}
    (hj : 4 * g + 1 < j) : p j = p (2 * g + 1) * p (j - (2 * g + 1)) -
      ∑ l ∈ Finset.range j, (C.f (2 * g + 1) * C.f (j - (2 * g + 1))).coeff (-(l : ℤ)) * p l := by
  have hm : IsMonicPole j (C.f (2 * g + 1) * C.f (j - (2 * g + 1))) := by
    have h := StandardFiltrationRing.is_monic_pole_mul5 (StandardFiltrationRing.is_monic_pole_f_of_two_mul_genus_le2 hC (j := 2 * g + 1) (by omega))
      (StandardFiltrationRing.is_monic_pole_f_of_two_mul_genus_le2 hC (j := j - (2 * g + 1)) (by omega))
    rwa [show 2 * g + 1 + (j - (2 * g + 1)) = j by omega] at h
  rw [hp.2.2, value_eq_sum_range2 p _ (N := j + 1) fun l hl => hm.2 _ (by omega), Finset.sum_range_succ, hm.1, one_mul]
  ring

private theorem point_ext_of_initial_coordinates {C : SaturatedFiltration R g} (hC : C.IsStandard) {p p' : ℕ → R} (hp : IsPoint2 C p)
    (hp' : IsPoint2 C p') (h : ∀ j ∈ Set.Icc 1 (4 * g + 1), p' j = p j) : p' = p := by
  funext j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.lt_or_ge (4 * g + 1) j with hj | hj
    · rw [point_coordinate_recurrence hC hp hj, point_coordinate_recurrence hC hp' hj, ih _ (by omega), ih _ (by omega)]
      exact congrArg _ (Finset.sum_congr rfl fun l hl => by rw [ih l (Finset.mem_range.1 hl)])
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [hp.1, hp'.1]
      · exact h j ⟨hj0, hj⟩

private theorem coeff_mem_subring {C : SaturatedFiltration R g} (hC : C.IsStandard) {p : ℕ → R} (hp : IsPoint2 C p) (S : Subring R)
    (hc : ∀ j w, C.c j w ∈ S) (h : ∀ j ∈ Set.Icc 1 (4 * g + 1), p j ∈ S) (j : ℕ) : p j ∈ S := by
  have hf : ∀ i n, (C.f i).coeff n ∈ S := fun i n => by
    simpa [SaturatedFiltration.c] using hc i (n + i)
  have hCoeffMem : ∀ a b n, (C.f a * C.f b).coeff n ∈ S := fun a b n => by
    rw [HahnSeries.coeff_mul]
    exact S.sum_mem fun _ _ => S.mul_mem (hf _ _) (hf _ _)
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.lt_or_ge (4 * g + 1) j with hj | hj
    · rw [point_coordinate_recurrence hC hp hj]
      exact S.sub_mem (S.mul_mem (ih _ (by omega)) (ih _ (by omega)))
        (S.sum_mem fun l hl => S.mul_mem (hCoeffMem _ _ _) (ih l (Finset.mem_range.1 hl)))
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [hp.1]
        exact S.one_mem
      · exact h j ⟨hj0, hj⟩

private theorem value_map5 {R' : Type} [CommRing R'] (ρ : R →+* R') (p : ℕ → R) (y : R⸨X⸩) :
    nonpositiveCoeffPairing (ρ ∘ p) (y.map ρ) = ρ (nonpositiveCoeffPairing p y) := by
  obtain ⟨N, hN⟩ := neg_coeff_eventually_zero y
  rw [value_eq_sum_range2 p y hN, value_eq_sum_range2 (ρ ∘ p) (y.map ρ) (N := N) fun l hl => by
      rw [HahnSeries.map_coeff, hN l hl, map_zero], map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [HahnSeries.map_coeff, map_mul, Function.comp_apply]

private theorem isPoint_map6 {C : SaturatedFiltration R g} {p : ℕ → R} (hp : IsPoint2 C p) {R' : Type} [CommRing R']
    (ρ : R →+* R') : IsPoint2 (C.map ρ) (ρ ∘ p) := by
  refine ⟨by rw [Function.comp_apply, hp.1, map_one], fun j hj => ?_, fun a b => ?_⟩
  · rw [Function.comp_apply, hp.2.1 j hj, map_zero]
  · rw [Function.comp_apply, Function.comp_apply, ← map_mul, hp.2.2, ← value_map5]
    congr 1
    exact map_mul (BaseChange.mapRingHom3 ρ) (C.f a) (C.f b)

private theorem value_transport_of_basis_agreement {C C' : SaturatedFiltration R g} (hC : C.IsStandard) (hC' : C'.IsStandard)
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = C'.ring) {p p' : ℕ → R} (hp : IsPoint2 C p)
    (hp' : IsPoint2 C' p') (h : ∀ j, p j = nonpositiveCoeffPairing p' (Φ (C.f j))) : ∀ y ∈ C.ring, nonpositiveCoeffPairing p y = nonpositiveCoeffPairing p' (Φ y) := by
  have hmem : ∀ x ∈ C.ring, Φ x ∈ C'.ring := fun x hx => hΦ ▸ Subalgebra.mem_map.2 ⟨x, hx, rfl⟩
  have hSpanMem : ∀ {D : SaturatedFiltration R g}, D.IsStandard → ∀ x ∈ D.ring, x ∈ Submodule.span R (Set.range D.f) :=
    fun hD x hx => (StandardFiltrationRing.mem_ring_iff_mem_span hD x).1 hx
  intro y hy
  have hy' : y ∈ Algebra.adjoin R (Set.range C.f) := hy
  clear hy
  induction hy' using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [value_basis_eq_coordinate hC hp.2.1, h]
  | algebraMap r => rw [AlgEquiv.commutes, value_algebraMap3 hC hp, value_algebraMap3 hC' hp']
  | add x z _ _ hx hz => rw [map_add, value_add6, value_add6, hx, hz]
  | mul x z hx' hz' hx hz =>
    rw [map_mul, value_mul_of_mem_span hC hp (hSpanMem hC x hx') (hSpanMem hC z hz'),
      value_mul_of_mem_span hC' hp' (hSpanMem hC' _ (hmem x hx')) (hSpanMem hC' _ (hmem z hz')), hx, hz]

private theorem exists_unique_transported_point {C C' : SaturatedFiltration R g} (hC : C.IsStandard) (hC' : C'.IsStandard) {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.EquivariantBasisChanges C' μ Φ) {p : ℕ → R} (hp : IsPoint2 C p) :
    (∃! p', IsPoint2 C' p' ∧ ∀ j, p j = nonpositiveCoeffPairing p' (Φ (C.f j))) ∧
      ∀ p', IsPoint2 C' p' → (∀ j, p j = nonpositiveCoeffPairing p' (Φ (C.f j))) → ∀ y ∈ C.ring, nonpositiveCoeffPairing p y = nonpositiveCoeffPairing p' (Φ y) := by
  have hΦ := hiso.2
  have hmem : ∀ x ∈ C.ring, Φ x ∈ C'.ring := fun x hx => hΦ ▸ Subalgebra.mem_map.2 ⟨x, hx, rfl⟩
  let E : C.ring ≃ₐ[R] C'.ring := (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ hΦ)
  have hE : ∀ x (hx : x ∈ C.ring), E.symm ⟨Φ x, hmem x hx⟩ = ⟨x, hx⟩ := fun x hx => by
    rw [AlgEquiv.symm_apply_eq]
    rfl
  obtain ⟨p', hp', hWitness⟩ := exists_point_of_algebra_character hC' ((pointEvalAlgHom C hC p hp).comp (E.symm : C'.ring →ₐ[R] C.ring))
  have key : ∀ x ∈ C.ring, nonpositiveCoeffPairing p x = nonpositiveCoeffPairing p' (Φ x) := fun x hx => by
    rw [← hWitness ⟨Φ x, hmem x hx⟩, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hE x hx]
    rfl
  refine ⟨⟨p', ⟨hp', fun j => ?_⟩, fun p'' ⟨hp'', h''⟩ => ?_⟩,
    fun p'' hp'' h'' => value_transport_of_basis_agreement hC hC' hΦ hp hp'' h''⟩
  · rw [← key _ (Algebra.subset_adjoin ⟨j, rfl⟩), value_basis_eq_coordinate hC hp.2.1]
  · have hEq := value_transport_of_basis_agreement hC hC' hΦ hp hp'' h''
    funext j
    have hj : C'.f j ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) := hΦ ▸ Algebra.subset_adjoin ⟨j, rfl⟩
    obtain ⟨y, hy, hyEq⟩ := Subalgebra.mem_map.1 hj
    rw [AlgEquiv.coe_toAlgHom] at hyEq
    rw [← value_basis_eq_coordinate hC' hp''.2.1, ← value_basis_eq_coordinate hC' hp'.2.1, ← hyEq, ← hEq y hy, key y hy]

theorem point_evaluation_properties2 : FieldArithmeticReduction := by
  intro _ R _ g C hC
  exact ⟨exists_point_of_algebra_character hC, fun p hp => ⟨⟨pointEvalAlgHom C hC p hp, fun _ => rfl⟩, value_basis_eq_coordinate hC hp.2.1,
    fun _ hp' h => point_ext_of_initial_coordinates hC hp hp' h, fun S hc h => coeff_mem_subring hC hp S hc h,
    fun _ _ ρ => ⟨isPoint_map6 hp ρ, fun y => value_map5 ρ p y⟩,
    fun _ _ _ hC' hiso => exists_unique_transported_point hC hC' hiso hp⟩⟩

end ArithmeticCore.MilnorWood2.StepBounds.Scheme2
