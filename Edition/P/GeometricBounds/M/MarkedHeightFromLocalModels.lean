/- Reading edition
Builds normalized models with coefficients bounded by powers of a parameter, obtains
smooth form disk embeddings at archimedean and nonarchimedean places, and derives marked
heights from system heights.
-/

import P.GeometricBounds.A.AuxiliaryReductionStatements

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.Scheme2
open LaurentFiltrations Cone

private theorem coordinates_map3 {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : SaturatedFiltration R g) (ρ : R →+* R')
    {N : ℕ} (co : Fin N → ℕ × ℤ) : (C.map ρ).coordValue3 co = ρ ∘ C.coordValue3 co := rfl

private theorem is_form_map5 (hBasis31 : BasisReduction) {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} {C : SaturatedFiltration R g}
    {S : Finset ℕ} (hC : C.IsForm2 S) (ρ : R →+* R') : (C.map ρ).IsForm2 S := by
  obtain ⟨-, -, -, -, -, hRProp, -⟩ := hBasis31 R g C hC.1
  obtain ⟨hWitness, -, hn, -⟩ := hRProp R' ρ
  refine ⟨hWitness, fun j w hw => ?_, hn hC.2.2.1, hC.2.2.2⟩
  change ρ (C.c j w) = 0
  rw [hC.2.1 j w hw, map_zero]

private theorem exists_normalized_model_with_bounds {g : ℕ} (hBasis31 : BasisReduction) {S₀ : Finset ℕ} {Q : System} {co : Fin Q.N → ℕ × ℤ}
    {cell : Fin Q.r → Finset ℕ} (hd : MarkedSystemPresentation g S₀ Q co cell) {F E : Type} [Field F] [Field E] [CharZero E]
    [Algebra F E] {C : SaturatedFiltration F g} (hC : C.IsForm2 S₀) (v : AbsoluteValue E ℝ) (a : E)
    (ha : Q.RationalPairAbove (algebraMap F E ∘ C.coordValue3 co) v a) :
    a ≠ 0 ∧ ∃ (D : SaturatedFiltration E g) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩), D.IsStandard ∧ D.MatchedGenerated ∧ (C.map (algebraMap F E)).EquivariantBasisChanges D 1 Ψ ∧
      ∀ p ∈ scalingBox g, v (D.c p.1 p.2) ≤ v a ^ p.2.toNat := by
  obtain ⟨ha0, z, hz, hzEq⟩ := ha
  refine ⟨ha0, ?_⟩
  have hCE := is_form_map5 hBasis31 hC (algebraMap F E)
  rw [← coordinates_map3] at hz
  obtain ⟨b, D, hDSpec2, hDz⟩ := (hd.forms2 E (C.map (algebraMap F E)) hCE z).1 hz
  obtain ⟨⟨-, hFirstProp, -, Φ', hiso, -⟩, hValid17, -⟩ := hDSpec2
  refine ⟨D, Φ', hFirstProp, hValid17, hiso, fun p hp => ?_⟩
  have hp' := hp
  simp only [scalingBox, Finset.mem_product, Finset.mem_Icc] at hp'
  have hpc : p ∈ coordinateBox g := by
    simp only [coordinateBox, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
    omega
  have hpr : p ∈ Set.range co := by rw [hd.box.1]; exact Finset.mem_coe.mpr hpc
  obtain ⟨q, hq⟩ := hpr
  have hqMem : q ∈ Q.additional_joint_input_proof := (hd.box.2.2 q).2 (hq ▸ hp)
  have hwt : Q.wt q = p.2 := by rw [hd.box.2.1 q, hq]
  have hle := hzEq q hqMem
  rw [← hDz, hwt] at hle
  have hD : D.coordValue3 co q = D.c p.1 p.2 := by simp only [SaturatedFiltration.coordValue3, hq]
  rw [hD] at hle
  rw [← map_pow]
  have hPow13 : a ^ p.2 = a ^ p.2.toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  rwa [hPow13] at hle

private theorem smooth_form_disk_embeddings (hCells4 : CellDecomposition) {F E : Type} [Field F] [Field E] [CharZero E] [Algebra F E] {g : ℕ}
    (hg : 0 < g) {A : Subalgebra F F⸨X⸩} {C : SaturatedFiltration F g} {Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩} (hC : C.IsStandard) (hΦ : IsLeadingScaledAuto 1 Φ)
    (hA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring) {D : SaturatedFiltration E g} {Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩} (hD : D.IsStandard)
    (hValid17 : D.MatchedGenerated) (hCD : (C.map (algebraMap F E)).EquivariantBasisChanges D 1 Ψ) (v : AbsoluteValue E ℝ) {a : E} (ha : a ≠ 0)
    (hCoeffLe25 : ∀ p ∈ scalingBox g, v (D.c p.1 p.2) ≤ v a ^ p.2.toNat) :
    ((∀ n : ℕ, v n = n) → ∃ ι : A →ₐ[F] E⸨X⸩, IsSmoothFormDisk g v ι (a * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹) ∧
      (IsNonarchimedean v → ∃ ι : A →ₐ[F] E⸨X⸩, IsSmoothFormDisk g v ι ((small g : E) ^ 2 * a⁻¹)) := by
  obtain ⟨-, -, -, -, hDProp, -⟩ := hCells4.order_zero_constant_coeff.hReduce E g D hD
  obtain ⟨D', Θ, hDScale, hDs, -, -, -, hThetaSpec, -⟩ := hDProp (Units.mk0 a ha)⁻¹
  have hCoeffScale : ∀ (j w : ℕ), D.c j w = a ^ w * D'.c j w := by
    intro j w
    rw [hDs.2 j w, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ha), one_mul]
  have hva : 0 < v a := v.pos ha
  have hValCLe : ∀ p ∈ scalingBox g, v (D'.c p.1 p.2) ≤ 1 := by
    intro p hp
    have h := hCoeffLe25 p hp
    rcases p with ⟨j, w⟩
    have hw : 1 ≤ w := (Finset.mem_Icc.1 (Finset.mem_product.1 hp).2).1
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ w)
    simp only [Int.toNat_natCast] at h ⊢
    rw [hCoeffScale, map_mul, map_pow] at h
    have hPow13 : 0 < v a ^ n := pow_pos hva _
    nlinarith
  have hch := hCells4.order_zero_constant_coeff.hRelationData E v g D' hg hDScale (hThetaSpec hValid17) hValCLe
  have hSmallNeZero2 : (small g : E) ≠ 0 := Nat.cast_ne_zero.2 (by unfold small; exact (Nat.factorial_pos _).ne')
  refine ⟨fun hWitness => ?_, fun hWitness => ?_⟩
  · have hK : (2 : E) ^ 2 ^ (4 * g + 4) ^ 2 ≠ 0 := pow_ne_zero _ two_ne_zero
    have hAbsTwo : v (2 : E) = 2 := by simpa using hWitness 2
    have hTwoPow : v ((2 : E) ^ 2 ^ (4 * g + 4) ^ 2) = (2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2 := by rw [map_pow, hAbsTwo]
    refine hCells4.hCellInput2 F E g A C Φ D Ψ _ v hC hΦ hA hD hCD (inv_ne_zero (mul_ne_zero ha hK)) ?_
    intro j hj w
    have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
    have hb := (hch j hj' w).1 fun n hn => by rw [hWitness]; exact_mod_cast hn
    have heq : ((a * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹) ^ w * (a ^ w * D'.c j w) =
        (((2 : E) ^ 2 ^ (4 * g + 4) ^ 2) ^ w)⁻¹ * D'.c j w := by
      rw [inv_pow, mul_pow, mul_inv, ← mul_assoc, mul_comm ((a ^ w)⁻¹), mul_assoc _ ((a ^ w)⁻¹),
        inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]
    rw [hCoeffScale, heq, map_mul, map_inv₀, map_pow, hTwoPow, inv_mul_le_iff₀ (by positivity), mul_one]
    exact hb
  · refine hCells4.hCellInput2 F E g A C Φ D Ψ _ v hC hΦ hA hD hCD (mul_ne_zero (pow_ne_zero 2 hSmallNeZero2) (inv_ne_zero ha)) ?_
    intro j hj w
    have hj' : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hj.1, by have := hj.2; omega⟩
    have hb := (hch j hj' w).2 hWitness
    have heq : ((small g : E) ^ 2 * a⁻¹) ^ w * (a ^ w * D'.c j w) = (small g : E) ^ (2 * w) * D'.c j w := by
      rw [mul_pow, inv_pow, ← pow_mul, mul_assoc, ← mul_assoc ((a ^ w)⁻¹), inv_mul_cancel₀ (pow_ne_zero _ ha), one_mul]
    rw [hCoeffScale, heq, map_mul, map_pow, mul_comm]
    exact hb

private theorem infinite_place_nat_cast9 {E : Type} [Field E] (v : InfinitePlace E) (n : ℕ) : v n = n := by
  rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]

private theorem finite_support_and_sum_log_finite_places_nat {E : Type} [Field E] [NumberField E] {n : ℕ} (hn : n ≠ 0) :
    (Function.support fun w : FinitePlace E => Real.log (w n)).Finite ∧
      ∑ᶠ w : FinitePlace E, Real.log (w n) = -(finrank ℚ E * Real.log n) := by
  have hx : (n : E) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hfin : (Function.mulSupport fun w : FinitePlace E => w n).Finite := FinitePlace.hasFiniteMulSupport hx
  have hsub : (Function.support fun w : FinitePlace E => Real.log (w n)) ⊆ hfin.toFinset := by
    intro w hw
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport, Function.mem_support] at hw ⊢
    intro h
    apply hw
    rw [h, Real.log_one]
  refine ⟨hfin.toFinset.finite_toSet.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, ← Real.log_prod fun w _ => (FinitePlace.pos_iff.mpr hx).ne',
    ← finprod_eq_prod_of_mulSupport_subset _ (by simp), FinitePlace.prod_eq_inv_abs_norm hx]
  have hq : (n : E) = algebraMap ℚ E (n : ℚ) := by simp
  rw [hq, Algebra.norm_algebraMap]
  push_cast
  rw [Real.log_inv, abs_pow, Real.log_pow, Nat.abs_cast]

private theorem log_pow_add_two_log_small_le (g : ℕ) :
    Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) + 2 * Real.log (small g) ≤ 2 ^ (4 * g + 4) ^ 2 + 2 * small g := by
  have h2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have hp : (0 : ℝ) ≤ 2 ^ (4 * g + 4) ^ 2 := by positivity
  have h1 : Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) ≤ 2 ^ (4 * g + 4) ^ 2 := by
    rw [Real.log_pow]
    push_cast
    nlinarith
  have h3 : Real.log (small g) ≤ small g := Real.log_le_self (Nat.cast_nonneg _)
  linarith

theorem point_bound_of_auxiliary_and_good_reduction : PointBoundOfAuxiliaryAndGoodReduction := by
  intro hCells4 _ grid_corner_spec hGood g r ε B hg hCond F _ _ hr A S hA hAux
  obtain ⟨C, Φ, hStd, hCe, hnLarge, hCProp, hΦ, hAC, hHeight⟩ := hCells4.hModelReduction F g A hg hA
  obtain ⟨Q, co, cell, hdesc, hQ⟩ := hCond C.order_nonpos_and_gap_encard_eq ⟨hStd.card, hStd.range⟩
  have hCSpec : C.IsForm2 C.order_nonpos_and_gap_encard_eq := ⟨hStd, hCe, hnLarge, rfl⟩
  have hQProp : Q.IsPoint2 (C.coordValue3 co) := ((grid_corner_spec g C.order_nonpos_and_gap_encard_eq Q co cell hg hdesc F).1 C hCSpec).1.2 hCProp
  have hoff : Q.HasGoodReductionOutside (C.coordValue3 co) (S : Set (FinitePlace F)) :=
    hGood g C.order_nonpos_and_gap_encard_eq Q co cell hg hdesc F C S hCSpec fun w hw => hHeight w (hAux w hw)
  obtain ⟨E, _, _, _, a, b, ha, hb, hfin, hsum⟩ := hQ F hr (C.coordValue3 co) S hQProp S.finite_toSet hoff
  have hinf : ∀ v : InfinitePlace E,
      ∃ ι : A →ₐ[F] E⸨X⸩, IsSmoothFormDisk g v.1 ι (a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹ := by
    intro v
    obtain ⟨ha0, D, Ψ, hD, hValid17, hCD, hCoeffLe25⟩ := exists_normalized_model_with_bounds hCells4.order_zero_constant_coeff.hReduce hdesc hCSpec v.1 (a v) (ha v)
    exact (smooth_form_disk_embeddings hCells4 hg hStd hΦ hAC hD hValid17 hCD v.1 ha0 hCoeffLe25).1 (infinite_place_nat_cast9 v)
  have hLocalEmb : ∀ v : FinitePlace E, ∃ ι : A →ₐ[F] E⸨X⸩, IsSmoothFormDisk g v.1 ι ((small g : E) ^ 2 * (b v)⁻¹) := by
    intro v
    obtain ⟨ha0, D, Ψ, hD, hValid17, hCD, hCoeffLe25⟩ := exists_normalized_model_with_bounds hCells4.order_zero_constant_coeff.hReduce hdesc hCSpec v.1 (b v) (hb v)
    exact (smooth_form_disk_embeddings hCells4 hg hStd hΦ hAC hD hValid17 hCD v.1 ha0 hCoeffLe25).2 fun x y => FinitePlace.add_le v x y
  have hSmallNeZero2 : small g ≠ 0 := (Nat.factorial_pos _).ne'
  have hSmallNeZero : (small g : E) ≠ 0 := Nat.cast_ne_zero.2 hSmallNeZero2
  obtain ⟨hsupp, hSuppSpec⟩ := finite_support_and_sum_log_finite_places_nat (E := E) hSmallNeZero2
  have ha0 : ∀ v : InfinitePlace E, 0 < v (a v) := fun v => (AbsoluteValue.pos_iff _).2 (ha v).1
  have hbPos : ∀ v : FinitePlace E, 0 < v (b v) := fun v => (FinitePlace.pos_iff).2 (hb v).1
  have hSmallPos : ∀ v : FinitePlace E, 0 < v (small g : E) := fun v => (FinitePlace.pos_iff).2 hSmallNeZero
  set c : ℝ := Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) + 2 * Real.log (small g) with hc
  have hLogInf : ∀ v : InfinitePlace E, Real.log (v ((a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹)) =
      -(Real.log (v (a v)) + Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2)) := by
    intro v
    have hAbsTwo : v (2 : E) = 2 := by simpa using infinite_place_nat_cast9 v 2
    rw [map_inv₀, map_mul, map_pow, hAbsTwo, Real.log_inv, Real.log_mul (ha0 v).ne' (by positivity)]
  have hLogFin : ∀ v : FinitePlace E, Real.log (v ((small g : E) ^ 2 * (b v)⁻¹)) =
      2 * Real.log (v (small g : E)) - Real.log (v (b v)) := by
    intro v
    rw [map_mul, map_pow, map_inv₀, Real.log_mul (pow_pos (hSmallPos v) 2).ne' (inv_pos.2 (hbPos v)).ne', Real.log_pow,
      Real.log_inv]
    push_cast
    ring
  have hSuppFinite : (Function.support fun v : FinitePlace E => Real.log (v (b v))).Finite := by
    refine hfin.subset fun v hWitness => ?_
    simp only [Function.mem_support, Set.mem_ofPred_eq] at hWitness ⊢
    intro h
    exact hWitness (by rw [h, Real.log_one])
  have hMultSum : ∑ v : InfinitePlace E, (v.mult : ℝ) = finrank ℚ E := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hSumInf : ∑ v : InfinitePlace E, v.mult * Real.log (v ((a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹)) =
      -(∑ v : InfinitePlace E, v.mult * Real.log (v (a v))) -
        finrank ℚ E * Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) := by
    simp_rw [hLogInf, mul_neg, mul_add, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hMultSum]
    ring
  have hSumFin : ∑ᶠ v : FinitePlace E, Real.log (v ((small g : E) ^ 2 * (b v)⁻¹)) =
      -(2 * (finrank ℚ E * Real.log (small g))) - ∑ᶠ v : FinitePlace E, Real.log (v (b v)) := by
    simp_rw [hLogFin]
    rw [finsum_sub_distrib (hsupp.subset fun v hWitness => right_ne_zero_of_mul hWitness) hSuppFinite, ← mul_finsum,
      hSuppSpec]
    ring
  have hrank : (finrank ℚ E : ℝ) = finrank F E * finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F E]
    push_cast
    ring
  have hc0 : 0 ≤ c := by
    have h1 : 0 ≤ Real.log ((2 : ℝ) ^ 2 ^ (4 * g + 4) ^ 2) := Real.log_nonneg (one_le_pow₀ (by norm_num))
    have h2 : 0 ≤ Real.log (small g) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hSmallNeZero2)
    positivity
  have hmul : (finrank ℚ F : ℝ) * c ≤ r * (2 ^ (4 * g + 4) ^ 2 + 2 * small g) :=
    mul_le_mul (by exact_mod_cast hr) (log_pow_add_two_log_small_le g) hc0 (Nat.cast_nonneg _)
  have hmul' := mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg (α := ℝ) (finrank F E))
  refine ⟨E, inferInstance, inferInstance, inferInstance, fun v => (a v * 2 ^ 2 ^ (4 * g + 4) ^ 2)⁻¹,
    fun v => (small g : E) ^ 2 * (b v)⁻¹, hinf, hLocalEmb, ?_, ?_⟩
  · refine (hfin.union (FinitePlace.hasFiniteMulSupport hSmallNeZero)).subset fun v hWitness => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_union, Function.mem_mulSupport] at hWitness ⊢
    by_contra h
    rw [not_or, not_not, not_not] at h
    apply hWitness
    rw [map_mul, map_pow, map_inv₀, h.1, h.2]
    norm_num
  · rw [hSumInf, hSumFin]
    have hsum' := hsum
    nlinarith [hsum', hmul', hrank]

end ArithmeticCore.MilnorWood2.Genus2.Scheme2
