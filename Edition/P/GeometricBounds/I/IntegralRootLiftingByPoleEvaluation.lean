/- Reading edition
Combines linear evaluation over a fraction field, truncation of Laurent basis expansions
and multiplication of monic poles to establish integral root lifting.
-/

import P.GeometricBounds.M.MarkedHeightReductionDependencies

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2
open Genus2

section value
variable {R : Type} [CommRing R]

private lemma finite_support_nonpositive_coeff (z : R⸨X⸩) :
    (Function.support fun l : ℕ => z.coeff (-(l : ℤ))).Finite := by
  refine (Set.finite_Iic (-z.order).toNat).subset fun l hl => ?_
  by_contra h
  simp only [Set.mem_Iic, not_le] at h
  exact hl (HahnSeries.coeff_eq_zero_of_lt_order (by have := Int.self_le_toNat (-z.order); omega))

private lemma finite_support_value_summand (p : ℕ → R) (z : R⸨X⸩) :
    (Function.support fun l : ℕ => z.coeff (-(l : ℤ)) * p l).Finite :=
  (finite_support_nonpositive_coeff z).subset (Function.support_mul_subset_left _ _)

private lemma value_add7 (p : ℕ → R) (u v : R⸨X⸩) : nonpositiveCoeffPairing p (u + v) = nonpositiveCoeffPairing p u + nonpositiveCoeffPairing p v := by
  unfold nonpositiveCoeffPairing
  simp only [HahnSeries.coeff_add, add_mul]
  exact finsum_add_distrib (finite_support_value_summand p u) (finite_support_value_summand p v)

private lemma value_smul3 (p : ℕ → R) (r : R) (u : R⸨X⸩) : nonpositiveCoeffPairing p (r • u) = r * nonpositiveCoeffPairing p u := by
  unfold nonpositiveCoeffPairing
  rw [mul_finsum' _ _ (finite_support_value_summand p u)]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]

private lemma map_eval2 {S : Type} [CommRing S] (φ : R →+* S) (p : ℕ → R) (z : R⸨X⸩) :
    φ (nonpositiveCoeffPairing p z) = nonpositiveCoeffPairing (φ ∘ p) (z.map φ) := by
  unfold nonpositiveCoeffPairing
  rw [show φ (∑ᶠ l : ℕ, z.coeff (-(l : ℤ)) * p l) = φ.toAddMonoidHom (∑ᶠ l : ℕ, z.coeff (-(l : ℤ)) * p l) from rfl,
    AddMonoidHom.map_finsum _ (finite_support_value_summand p z)]
  simp

end value

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {g : ℕ}

private def valueBaseChangeLinearMap (p : ℕ → K) : O⸨X⸩ →ₗ[O] K where
  toFun z := nonpositiveCoeffPairing p (z.map (algebraMap O K))
  map_add' u v := by
    rw [← value_add7]; congr 1; ext n; simp
  map_smul' c u := by
    rw [RingHom.id_apply, Algebra.smul_def, ← value_smul3]; congr 1; ext n; simp [Algebra.smul_def]

private lemma pole_space_evaluation_apply (p : ℕ → K) (z : O⸨X⸩) :
    valueBaseChangeLinearMap p z = nonpositiveCoeffPairing p (z.map (algebraMap O K)) := rfl

private lemma map_mul_to_fraction_field (u v : O⸨X⸩) :
    (u * v).map (algebraMap O K) = u.map (algebraMap O K) * v.map (algebraMap O K) :=
  HahnSeries.map_mul (algebraMap O K).toNonUnitalRingHom

private lemma ring_subset_basis_span (D : SaturatedFiltration O g) (hD : D.IsStandard) :
    (D.ring : Set O⸨X⸩) ⊆ Submodule.span O (Set.range D.f) := by
  have hmul : ∀ x y : O⸨X⸩, x ∈ Submodule.span O (Set.range D.f) → y ∈ Submodule.span O (Set.range D.f) →
      x * y ∈ Submodule.span O (Set.range D.f) := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨j, rfl⟩ := hy; exact hD.mul i j
      | zero => simp
      | add u v _ _ hu hWitness => rw [mul_add]; exact Submodule.add_mem _ hu hWitness
      | smul r u _ hu =>
        rw [← HahnSeries.C_mul_eq_smul, mul_left_comm, HahnSeries.C_mul_eq_smul]
        exact Submodule.smul_mem _ _ hu
    | zero => simp
    | add u v _ _ hu hWitness => rw [add_mul]; exact Submodule.add_mem _ hu hWitness
    | smul r u _ hu =>
      rw [← HahnSeries.C_mul_eq_smul, mul_assoc, HahnSeries.C_mul_eq_smul]
      exact Submodule.smul_mem _ _ hu
  have hOneMem : (1 : O⸨X⸩) ∈ Submodule.span O (Set.range D.f) :=
    hD.one ▸ Submodule.subset_span ⟨0, rfl⟩
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap r =>
    have h := Submodule.smul_mem _ r hOneMem
    rw [← HahnSeries.C_mul_eq_smul, mul_one] at h
    have e : algebraMap O O⸨X⸩ r = HahnSeries.C r := by rw [HahnSeries.algebraMap_apply']; simp
    rw [SetLike.mem_coe, e]
    exact h
  | add u v _ _ hu hWitness => exact Submodule.add_mem _ hu hWitness
  | mul u v _ _ hu hWitness => exact hmul u v hu hWitness

private lemma coeff_basis_sum_of_not_gap (D : SaturatedFiltration O g) (hD : D.IsStandard) (c : ℕ →₀ O) {i : ℕ} (hi : i ∉ D.order_nonpos_and_gap_encard_eq) :
    (c.sum fun l r => r • D.f l).coeff (-(i : ℤ)) = c i := by
  rw [Finsupp.sum, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [hD.coeffSingle i hi i hi]; simp
  · intro l _ hli
    by_cases hl : l ∈ D.order_nonpos_and_gap_encard_eq
    · simp [hD.zero l hl]
    · rw [hD.coeffSingle l hl i hi]; simp [Ne.symm hli]
  · intro h; simp [Finsupp.notMem_support_iff.mp h]

private lemma mem_initial_span_of_coeff_vanish (D : SaturatedFiltration O g) (hD : D.IsStandard) {z : O⸨X⸩} (hz : z ∈ Submodule.span O (Set.range D.f))
    {j : ℕ} (hj : 2 * g ≤ j) (h : ∀ i, j ≤ i → z.coeff (-(i : ℤ)) = 0) :
    z ∈ Submodule.span O (D.f '' Set.Iio j) := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
  refine Submodule.sum_mem _ fun l _ => ?_
  by_cases hl : l < j
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, hl, rfl⟩)
  · have hg : l ∉ D.order_nonpos_and_gap_encard_eq := fun hg => by have := (hD.range l hg).2; omega
    have := h l (not_lt.mp hl)
    rw [coeff_basis_sum_of_not_gap D hD c hg] at this
    simp [this]

private lemma order_leading_coeff_of_monic_pole2 [Nontrivial O] {k : ℕ} {y : O⸨X⸩} (hy : IsMonicPole k y) :
    y.order = -(k : ℤ) ∧ y.leadingCoeff = 1 := by
  have hCoeffNe : y.coeff (-(k : ℤ)) ≠ 0 := by rw [hy.1]; exact one_ne_zero
  have hle := HahnSeries.order_le_of_coeff_ne_zero hCoeffNe
  have hOrderGe : -(k : ℤ) ≤ y.order := by
    by_contra h'
    exact (HahnSeries.coeff_order_eq_zero.not.mpr (HahnSeries.ne_zero_of_coeff_ne_zero hCoeffNe))
      (hy.2 _ (not_le.mp h'))
  have ho : y.order = -(k : ℤ) := le_antisymm hle hOrderGe
  exact ⟨ho, by rw [HahnSeries.leadingCoeff_eq, ho, hy.1]⟩

private lemma monic_pole_mul [Nontrivial O] {k m : ℕ} {y w : O⸨X⸩} (hy : IsMonicPole k y) (hw : IsMonicPole m w) :
    IsMonicPole (k + m) (y * w) := by
  obtain ⟨hyo, hLeading⟩ := order_leading_coeff_of_monic_pole2 hy
  obtain ⟨hwo, hwl⟩ := order_leading_coeff_of_monic_pole2 hw
  have h1 : y.leadingCoeff * w.leadingCoeff ≠ 0 := by rw [hLeading, hwl, one_mul]; exact one_ne_zero
  have ho := HahnSeries.order_mul_of_ne_zero h1
  refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho, hyo, hwo]; push_cast at hn ⊢; omega)⟩
  have := HahnSeries.coeff_mul_order_add_order y w
  rw [hyo, hwo, hLeading, hwl, one_mul] at this
  push_cast
  rwa [neg_add]

private lemma basis_monic_pole_of_two_genus_le (D : SaturatedFiltration O g) (hD : D.IsStandard) {k : ℕ} (hk : 2 * g ≤ k) : IsMonicPole k (D.f k) := by
  have hg : ∀ i, 2 * g ≤ i → i ∉ D.order_nonpos_and_gap_encard_eq := fun i hi hg => by have := (hD.range i hg).2; omega
  refine ⟨by rw [hD.coeffSingle k (hg k hk) k (hg k hk)]; simp, fun n hn => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  rw [hD.coeffSingle k (hg k hk) i (hg i (by omega))]
  simp only [ite_eq_right_iff]
  omega

theorem integral_root_lifting : IntegralRootLiftingReduction := by
  intro _ _ O K _ _ _ _ _ _ g a D p y hD hP ha hy hyOrder signBit
  classical
  set φ := algebraMap O K
  have hinj : Function.Injective φ := IsFractionRing.injective O K
  have hf : ∀ l, valueBaseChangeLinearMap p (D.f l) = p l := by
    intro l
    have h1 : (D.map φ).f 0 = 1 := by
      show (D.f 0).map φ = 1
      rw [hD.one]; ext n; simp [HahnSeries.coeff_one, apply_ite φ]
    have := hP.2.2 l 0
    rw [hP.1, mul_one, h1, mul_one] at this
    rw [pole_space_evaluation_apply, this]; rfl
  have hff : ∀ l k, valueBaseChangeLinearMap p (D.f l * D.f k) = p l * p k := by
    intro l k
    rw [pole_space_evaluation_apply, map_mul_to_fraction_field, hP.2.2 l k]; rfl
  have hEvalMulGen : ∀ k, ∀ z ∈ Submodule.span O (Set.range D.f), valueBaseChangeLinearMap p (z * D.f k) = valueBaseChangeLinearMap p z * p k := by
    intro k z hz
    induction hz using Submodule.span_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; rw [hff, hf]
    | zero => simp
    | add u v _ _ hu hWitness => rw [add_mul, map_add, map_add, hu, hWitness, add_mul]
    | smul r u _ hu =>
      have e : r • u * D.f k = r • (u * D.f k) := by
        rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_assoc]
      rw [e, map_smul, map_smul, hu, smul_mul_assoc]
  have hSpanMem : ∀ s : Set ℕ, ∀ z ∈ Submodule.span O (D.f '' s),
      valueBaseChangeLinearMap p z ∈ Submodule.span O (p '' s) := by
    intro s z hz
    have := Submodule.mem_map_of_mem (f := valueBaseChangeLinearMap p) hz
    rw [Submodule.map_span, Set.image_image] at this
    simpa only [hf] using this
  obtain ⟨o, ho⟩ := signBit
  have hRel := ring_subset_basis_span D hD hy
  have hy' : valueBaseChangeLinearMap p y = φ o := ho.symm
  set m := a + 2 * g
  set N := Submodule.span O (p '' Set.Iio m)
  have hpMem : ∀ j, p j ∈ N := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hj : j < m
      · exact Submodule.subset_span ⟨j, hj, rfl⟩
      have hk : 2 * g ≤ j - a := by omega
      have hmono := monic_pole_mul hyOrder (basis_monic_pole_of_two_genus_le D hD hk)
      rw [show a + (j - a) = j by omega] at hmono
      have hStep := basis_monic_pole_of_two_genus_le D hD (show 2 * g ≤ j by omega)
      set z := D.f j - y * D.f (j - a)
      have hz : z ∈ Submodule.span O (Set.range D.f) :=
        Submodule.sub_mem _ (Submodule.subset_span ⟨j, rfl⟩)
          (ring_subset_basis_span D hD (Subalgebra.mul_mem _ hy (Algebra.subset_adjoin ⟨j - a, rfl⟩)))
      have hz' : z ∈ Submodule.span O (D.f '' Set.Iio j) := by
        refine mem_initial_span_of_coeff_vanish D hD hz (by omega) fun i hi => ?_
        rcases hi.lt_or_eq with hi | rfl
        · rw [HahnSeries.coeff_sub, hStep.2 _ (by omega), hmono.2 _ (by omega), sub_zero]
        · rw [HahnSeries.coeff_sub, hStep.1, hmono.1, sub_self]
      have hle : Submodule.span O (p '' Set.Iio j) ≤ N :=
        Submodule.span_le.mpr (by rintro _ ⟨l, hl, rfl⟩; exact ih l hl)
      have e : p j = valueBaseChangeLinearMap p z + o • p (j - a) := by
        rw [map_sub, hf, mul_comm y, ← mul_comm, hEvalMulGen _ y hRel, hy', Algebra.smul_def]
        ring
      rw [e]
      exact Submodule.add_mem _ (hle (hSpanMem _ z hz')) (Submodule.smul_mem _ _ (ih _ (by omega)))
  have hrange : Submodule.span O (Set.range p) ≤ N :=
    Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact hpMem l)
  have hSmulMem : ∀ j, ∀ x ∈ N, p j • x ∈ N := by
    intro j x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, _, rfl⟩ := hx
      rw [smul_eq_mul, ← hff]
      have h := hSpanMem Set.univ _ (show D.f j * D.f l ∈ Submodule.span O (D.f '' Set.univ) by
        rw [Set.image_univ]; exact ring_subset_basis_span D hD (Subalgebra.mul_mem _
          (Algebra.subset_adjoin ⟨j, rfl⟩) (Algebra.subset_adjoin ⟨l, rfl⟩)))
      rw [Set.image_univ] at h
      exact hrange h
    | zero => simp
    | add u v _ _ hu hWitness => rw [smul_add]; exact Submodule.add_mem _ hu hWitness
    | smul r u _ hu => rw [smul_comm]; exact Submodule.smul_mem _ _ hu
  have hint : ∀ j, IsIntegral O (p j) := by
    intro j
    refine isIntegral_of_smul_mem_submodule N ?_ (Submodule.fg_span ((Set.finite_Iio m).image p)) (p j) (hSmulMem j)
    intro hbot
    have h0 : p 0 ∈ N := hpMem 0
    rw [hbot, Submodule.mem_bot, hP.1] at h0
    exact one_ne_zero h0
  choose p₀ hp₀ using fun j => IsIntegrallyClosed.isIntegral_iff.mp (hint j)
  have hp : φ ∘ p₀ = p := funext hp₀
  refine ⟨p₀, ⟨hinj ?_, fun j hj => hinj ?_, fun a' b' => hinj ?_⟩, hp⟩
  · rw [hp₀, hP.1, map_one]
  · rw [hp₀, hP.2.1 j hj, map_zero]
  · rw [map_mul, hp₀, hp₀, map_eval2, hp, hP.2.2 a' b', map_mul_to_fraction_field]; rfl

end ArithmeticCore.MilnorWood2.StepBounds.Scheme2
