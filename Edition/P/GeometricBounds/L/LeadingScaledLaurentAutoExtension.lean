/- Reading edition
Builds a finite-support linear operator on Laurent series, verifies its multiplicativity
and leading-term order formulas, and extends a filtration-compatible embedding of a curve
algebra to a leading-scaled Laurent series automorphism.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.LaurentAutomorphismExtension
open Genus2 Genus2.LaurentFiltrations Function

variable {K : Type} [Field K]

private lemma finite_support_neg_coeffs (y : K⸨X⸩) : (support fun k : ℕ => y.coeff (-(k : ℤ))).Finite := by
  refine (Finset.range ((-y.order).toNat + 1)).finite_toSet.subset ?_
  intro k hk
  have h := HahnSeries.order_le_of_coeff_ne_zero hk
  simp only [Finset.coe_range, Set.mem_Iio]
  omega

private lemma order_and_leadingCoeff_eq {y : K⸨X⸩} {m : ℤ} {a : K} (ha : a ≠ 0) (h1 : y.coeff m = a)
    (h2 : ∀ n < m, y.coeff n = 0) : y.order = m ∧ y.leadingCoeff = a := by
  have hm : y.coeff m ≠ 0 := h1 ▸ ha
  have hy : y ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hm
  have hle := HahnSeries.order_le_of_coeff_ne_zero hm
  have hmLeOrder : m ≤ y.order := by
    by_contra hlt
    exact (HahnSeries.coeff_order_eq_zero.not.mpr hy) (h2 _ (lt_of_not_ge hlt))
  have hOrder21 : y.order = m := le_antisymm hle hmLeOrder
  exact ⟨hOrder21, by rw [HahnSeries.leadingCoeff_eq, hOrder21, h1]⟩

private lemma support_finite_coeff_smul (y : K⸨X⸩) (u : ℕ → K⸨X⸩) :
    (support fun k : ℕ => y.coeff (-(k : ℤ)) • u k).Finite :=
  (finite_support_neg_coeffs y).subset (support_smul_subset_left (fun k : ℕ => y.coeff (-(k : ℤ))) u)

private def principalPartMap (u : ℕ → K⸨X⸩) : K⸨X⸩ →ₗ[K] K⸨X⸩ where
  toFun y := ∑ᶠ k : ℕ, y.coeff (-(k : ℤ)) • u k
  map_add' y z := by
    simp only [HahnSeries.coeff_add, add_smul]
    exact finsum_add_distrib (support_finite_coeff_smul y u) (support_finite_coeff_smul z u)
  map_smul' c y := by
    simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_smul, RingHom.id_apply]
    exact (smul_finsum' c (support_finite_coeff_smul y u)).symm

private lemma principalPartMap_apply (u : ℕ → K⸨X⸩) (y : K⸨X⸩) :
    principalPartMap u y = ∑ᶠ k : ℕ, y.coeff (-(k : ℤ)) • u k := rfl

private lemma finsum_smul_eq_sum_of_support_subset {a : ℕ → K} {S : Finset ℕ} (hS : support a ⊆ S) (w : ℕ → K⸨X⸩) :
    ∑ᶠ k, a k • w k = ∑ k ∈ S, a k • w k :=
  finsum_eq_sum_of_support_subset _ ((support_smul_subset_left a w).trans hS)

private lemma linearMap_mul_finsum_eq {u w : ℕ → K⸨X⸩} (hmul : ∀ l m, principalPartMap u (w l * w m) = u l * u m)
    {a b : ℕ → K} {S T : Finset ℕ} (ha : support a ⊆ S) (hb : support b ⊆ T) :
    principalPartMap u ((∑ᶠ l, a l • w l) * ∑ᶠ m, b m • w m) = (∑ᶠ l, a l • u l) * ∑ᶠ m, b m • u m := by
  rw [finsum_smul_eq_sum_of_support_subset ha, finsum_smul_eq_sum_of_support_subset hb, finsum_smul_eq_sum_of_support_subset ha, finsum_smul_eq_sum_of_support_subset hb,
    Finset.sum_mul_sum, Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have e : ∀ (c d : K) (p q : K⸨X⸩), c • p * (d • q) = (c * d) • (p * q) := fun c d p q => by
    rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul]
    ring
  rw [e, e, map_smul, hmul]

private lemma order_and_leadingCoeff_of_sum {a : ℕ → K} {w : ℕ → K⸨X⸩} {ν : K} (hν : ν ≠ 0) {S order_nonpos_and_gap_encard_eq : Finset ℕ} {m : ℕ}
    (hm : a m ≠ 0) (hMem195 : m ∈ S) (hNotMem87 : m ∉ order_nonpos_and_gap_encard_eq) (hmax : ∀ k ∈ S, a k ≠ 0 → k ∉ order_nonpos_and_gap_encard_eq → k ≤ m)
    (hw0 : ∀ k ∈ order_nonpos_and_gap_encard_eq, w k = 0)
    (hw : ∀ k ∉ order_nonpos_and_gap_encard_eq, (w k).coeff (-(k : ℤ)) = ν ^ (-(k : ℤ)) ∧ ∀ n < -(k : ℤ), (w k).coeff n = 0) :
    (∑ k ∈ S, a k • w k).order = -(m : ℤ) ∧
      (∑ k ∈ S, a k • w k).leadingCoeff = ν ^ (-(m : ℤ)) * a m := by
  refine order_and_leadingCoeff_eq (mul_ne_zero (zpow_ne_zero _ hν) hm) ?_ ?_
  · rw [HahnSeries.coeff_sum, Finset.sum_eq_single m]
    · rw [HahnSeries.coeff_smul, (hw m hNotMem87).1, smul_eq_mul, mul_comm]
    · intro k hk hkProp
      by_cases hak : a k = 0
      · simp [hak]
      by_cases hNotMem86 : k ∈ order_nonpos_and_gap_encard_eq
      · simp [hw0 k hNotMem86]
      have hlt : k < m := lt_of_le_of_ne (hmax k hk hak hNotMem86) hkProp
      rw [HahnSeries.coeff_smul, (hw k hNotMem86).2 _ (by omega), smul_zero]
    · exact fun h => absurd hMem195 h
  · intro n hn
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    by_cases hak : a k = 0
    · simp [hak]
    by_cases hNotMem86 : k ∈ order_nonpos_and_gap_encard_eq
    · simp [hw0 k hNotMem86]
    have hle := hmax k hk hak hNotMem86
    rw [HahnSeries.coeff_smul, (hw k hNotMem86).2 _ (by omega), smul_zero]

theorem exists_leadingScaledAuto_extending (cells : CellDecomposition) {F E : Type} [Field F] [Field E] [Algebra F E] {g : ℕ}
    {A : Subalgebra F F⸨X⸩} (C : SaturatedFiltration F g) (hC : C.IsStandard) (hCe : C.IsAdmissibleZeta) (hA : C.ring = A)
    (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) (hι : IsSmoothFormDisk g v ι μ) :
    ∃ (μ' : Eˣ) (Φ : E⸨X⸩ ≃ₐ[E] E⸨X⸩), (μ' : E) = μ ∧ IsLeadingScaledAuto μ' Φ ∧
      ∀ f : A, ι f = Φ (f.1.map (algebraMap F E)) := by
  subst hA
  obtain ⟨hμ, hOrder21, -⟩ := hι
  have hmem : ∀ k, C.f k ∈ C.ring := fun k => Algebra.subset_adjoin ⟨k, rfl⟩
  set u : ℕ → E⸨X⸩ := fun k => ι ⟨C.f k, hmem k⟩ with hu
  have basis := cells.order_zero_constant_coeff.hReduce
  obtain ⟨hBasis8, -, -, hSpan22, -⟩ := (basis F g C hC).2.2.2.2.2.1 E (algebraMap F E)
  set mappedC := C.map (algebraMap F E) with hCE
  have hSmulComm : ∀ (c : F) (a : C.ring), ι (c • a) = algebraMap F E c • ι a := fun c a => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]
  have hMapEq : ∀ y (hy : y ∈ C.ring), principalPartMap u (y.map (algebraMap F E)) = ι ⟨y, hy⟩ := fun y hy => by
    have hb := ((basis F g C hC).1 y).1 hy
    have hS := finite_support_neg_coeffs y
    have hy' : (⟨y, hy⟩ : C.ring) = ∑ k ∈ hS.toFinset, y.coeff (-(k : ℤ)) • ⟨C.f k, hmem k⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      simp only [SetLike.val_smul]
      conv_lhs => rw [hb]
      rw [finsum_eq_sum_of_support_subset _ (s := hS.toFinset) (fun k hk => by
        simp only [Set.Finite.coe_toFinset, mem_support] at hk ⊢
        intro h0
        exact hk (by rw [h0, zero_smul]))]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.smul_def, HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]
    rw [principalPartMap_apply, hy', map_sum, finsum_smul_eq_sum_of_support_subset (S := hS.toFinset)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [hSmulComm]
      rfl
    · intro k hk
      simp only [mem_support, HahnSeries.map_coeff, ne_eq, map_eq_zero] at hk
      simpa using hk
  have hMapMul : ∀ p q : F⸨X⸩,
      (p * q).map (algebraMap F E) = p.map (algebraMap F E) * q.map (algebraMap F E) :=
    fun p q => HahnSeries.map_mul ((algebraMap F E : F →+* E) : F →ₙ+* E)
  have hMapOne : (1 : F⸨X⸩).map (algebraMap F E) = 1 := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  have hgen : ∀ l m, principalPartMap u (mappedC.f l * mappedC.f m) = u l * u m := fun l m => by
    rw [hCE]
    change principalPartMap u ((C.f l).map _ * (C.f m).map _) = _
    rw [← hMapMul, hMapEq _ (C.ring.mul_mem (hmem l) (hmem m)), ← map_mul]
    rfl
  have hFrameOne : principalPartMap u 1 = 1 := by
    conv_lhs => rw [← hMapOne]
    rw [hMapEq _ C.ring.one_mem]
    exact map_one ι
  have hmul : ∀ x y : mappedC.ring, principalPartMap u (x.1 * y.1) = principalPartMap u x.1 * principalPartMap u y.1 := by
    intro x y
    have hx := ((basis E g mappedC hBasis8).1 x.1).1 x.2
    have hy := ((basis E g mappedC hBasis8).1 y.1).1 y.2
    conv_lhs => rw [hx, hy]
    exact linearMap_mul_finsum_eq hgen (by rw [Set.Finite.coe_toFinset (finite_support_neg_coeffs x.1)])
      (by rw [Set.Finite.coe_toFinset (finite_support_neg_coeffs y.1)])
  let evenEmbedding : mappedC.ring →ₐ[E] E⸨X⸩ :=
    { toFun := fun f => principalPartMap u f.1
      map_one' := hFrameOne
      map_mul' := hmul
      map_zero' := map_zero (principalPartMap u)
      map_add' := fun x y => map_add (principalPartMap u) x.1 y.1
      commutes' := fun r => by
        change principalPartMap u (algebraMap E E⸨X⸩ r) = algebraMap E E⸨X⸩ r
        have hr : algebraMap E E⸨X⸩ r = r • (1 : E⸨X⸩) := by
          rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
            RingHom.id_apply, HahnSeries.ofPowerSeries_C, ← HahnSeries.C_mul_eq_smul, mul_one]
        rw [hr, map_smul, hFrameOne] }
  have hEmbedEq : ∀ f : mappedC.ring, evenEmbedding f = principalPartMap u f.1 := fun f => rfl
  have hCoeffZero : ∀ k ∈ C.order_nonpos_and_gap_encard_eq, mappedC.f k = 0 := fun k hk => by
    rw [hCE]
    change (C.f k).map _ = 0
    rw [hC.zero k hk]
    ext n
    simp
  have hOrderLead : ∀ k ∉ C.order_nonpos_and_gap_encard_eq, (C.f k).order = -(k : ℤ) ∧ (C.f k).leadingCoeff = 1 := fun k hk =>
    order_and_leadingCoeff_eq one_ne_zero (by simpa using hC.coeffSingle k hk k hk) fun n hn => by
      have := hCe k (n + k) (by omega)
      simpa [SaturatedFiltration.c] using this
  have hCoeffEq31 : ∀ k ∉ C.order_nonpos_and_gap_encard_eq, (mappedC.f k).coeff (-(k : ℤ)) = (1 : E) ^ (-(k : ℤ)) ∧
      ∀ n < -(k : ℤ), (mappedC.f k).coeff n = 0 := fun k hk => by
    rw [hCE]
    refine ⟨?_, fun n hn => ?_⟩
    · change ((C.f k).map _).coeff _ = _
      have h := HahnSeries.leadingCoeff_eq (x := C.f k)
      rw [(hOrderLead k hk).1, (hOrderLead k hk).2] at h
      rw [HahnSeries.map_coeff, ← h]
      simp
    · change ((C.f k).map _).coeff _ = _
      rw [HahnSeries.map_coeff, HahnSeries.coeff_eq_zero_of_lt_order (by rw [(hOrderLead k hk).1]; exact hn), map_zero]
  have hu0 : ∀ k ∈ C.order_nonpos_and_gap_encard_eq, u k = 0 := fun k hk => by
    have h0 : (⟨C.f k, hmem k⟩ : C.ring) = 0 := Subtype.ext (hC.zero k hk)
    simp only [u, h0, map_zero]
  have hwu : ∀ k ∉ C.order_nonpos_and_gap_encard_eq, (u k).coeff (-(k : ℤ)) = μ ^ (-(k : ℤ)) ∧ ∀ n < -(k : ℤ), (u k).coeff n = 0 :=
    fun k hk => by
      obtain ⟨ho, hl⟩ := hOrder21 ⟨C.f k, hmem k⟩
      simp only [(hOrderLead k hk).1, (hOrderLead k hk).2, map_one, mul_one] at ho hl
      refine ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [ho]; exact hn)⟩
      change (ι ⟨C.f k, hmem k⟩).coeff _ = _
      have h := HahnSeries.leadingCoeff_eq (x := ι ⟨C.f k, hmem k⟩)
      rw [ho] at h
      rw [← h, hl]
  have hEmbedOrder : ∀ f : mappedC.ring, (evenEmbedding f).order = f.1.order ∧
      (evenEmbedding f).leadingCoeff = ((Units.mk0 μ hμ : Eˣ) : E) ^ f.1.order * f.1.leadingCoeff := by
    intro f
    rw [hEmbedEq, Units.val_mk0]
    by_cases hZero57 : f.1 = 0
    · rw [hZero57, map_zero]
      simp
    set S := (finite_support_neg_coeffs f.1).toFinset
    have hSuppSub : support (fun k : ℕ => f.1.coeff (-(k : ℤ))) ⊆ S := by rw [Set.Finite.coe_toFinset]
    have hfE : f.1 = ∑ k ∈ S, f.1.coeff (-(k : ℤ)) • mappedC.f k := by
      rw [← finsum_smul_eq_sum_of_support_subset hSuppSub]
      exact ((basis E g mappedC hBasis8).1 f.1).1 f.2
    have hFrameSum : principalPartMap u f.1 = ∑ k ∈ S, f.1.coeff (-(k : ℤ)) • u k := by
      rw [principalPartMap_apply, finsum_smul_eq_sum_of_support_subset hSuppSub]
    set T := S.filter fun k => k ∉ C.order_nonpos_and_gap_encard_eq
    have hT : T.Nonempty := by
      by_contra hT
      apply hZero57
      rw [hfE]
      refine Finset.sum_eq_zero fun k hk => ?_
      by_cases hNotMem86 : k ∈ C.order_nonpos_and_gap_encard_eq
      · rw [hCoeffZero k hNotMem86, smul_zero]
      · exact absurd ⟨k, Finset.mem_filter.mpr ⟨hk, hNotMem86⟩⟩ hT
    have hMaxMem := Finset.mem_filter.mp (T.max'_mem hT)
    have hm : f.1.coeff (-((T.max' hT : ℕ) : ℤ)) ≠ 0 := by
      have h := hMaxMem.1
      rwa [Set.Finite.mem_toFinset] at h
    have hmax : ∀ k ∈ S, f.1.coeff (-(k : ℤ)) ≠ 0 → k ∉ C.order_nonpos_and_gap_encard_eq → k ≤ T.max' hT := fun k hk _ hNotMem86 =>
      T.le_max' k (Finset.mem_filter.mpr ⟨hk, hNotMem86⟩)
    obtain ⟨h1, h2⟩ := order_and_leadingCoeff_of_sum one_ne_zero hm hMaxMem.1 hMaxMem.2 hmax hCoeffZero hCoeffEq31
    obtain ⟨h3, h4⟩ := order_and_leadingCoeff_of_sum hμ hm hMaxMem.1 hMaxMem.2 hmax hu0 hwu
    rw [← hfE] at h1 h2
    rw [hFrameSum, h3, h4, h1, h2]
    simp
  obtain ⟨Φ, hΦ, hPhiProp⟩ := (cells.hNormalFormData E g mappedC (Units.mk0 μ hμ) hBasis8).2.2 evenEmbedding hEmbedOrder
  refine ⟨Units.mk0 μ hμ, Φ, rfl, hΦ, fun f => ?_⟩
  have h := hPhiProp ⟨f.1.map (algebraMap F E), hSpan22 _ f.2⟩
  rw [hEmbedEq] at h
  rw [← h, hMapEq _ f.2]

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.LaurentAutomorphismExtension
