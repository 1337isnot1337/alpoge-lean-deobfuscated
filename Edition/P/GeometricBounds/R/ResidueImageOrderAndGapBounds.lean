/- Reading edition
Uses linear independence of Laurent series with distinct orders and bounded pole
expansions to control orders and gaps in the residue image.
-/

import P.GeometricBounds.R.ResidueReductionOfLaurentFiltrations

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.ResidueImageBounds

open ArithmeticCore.MilnorWood2.Genus2 ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.ResidueSubalgebra

theorem coeff_eq_zero_of_distinct_orders {k : Type} [Field k] {ι : Type} [Fintype ι] (z : ι → k⸨X⸩)
    (hz : ∀ i, z i ≠ 0) (hinj : Function.Injective fun i => (z i).order) (c : ι → k)
    (hc : ∑ i, c i • z i = 0) (i : ι) : c i = 0 := by
  classical
  by_contra hi
  obtain ⟨i₀, hi₀, hMinOrder⟩ := (Finset.univ.filter fun j => c j ≠ 0).exists_min_image (fun j => (z j).order)
    ⟨i, by simpa using hi⟩
  have h := congrArg (fun x : k⸨X⸩ => x.coeff (z i₀).order) hc
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero] at h
  rw [Finset.sum_eq_single i₀] at h
  · exact mul_ne_zero (by simpa using hi₀) (mt HahnSeries.coeff_order_eq_zero.mp (hz i₀)) h
  · intro j _ hj
    by_cases hcj : c j = 0
    · simp [hcj]
    · have hle := hMinOrder j (by simpa using hcj)
      have hlt : (z i₀).order < (z j).order := lt_of_le_of_ne hle (fun h => hj (hinj h.symm))
      rw [HahnSeries.coeff_eq_zero_of_lt_order hlt, mul_zero]
  · simp

variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K]

omit [IsDomain O] [IsDiscreteValuationRing O] [Algebra O K] [IsFractionRing O K] in
theorem mem_span_nongap_f_of_pole_order_le (hS : FiltrationProperties) {g : ℕ} (C : SaturatedFiltration K g) (hC : C.IsStandard) {y : K⸨X⸩} (hy : y ∈ C.ring)
    (N : ℕ) (hCoeffZero41 : ∀ n < -(N : ℤ), y.coeff n = 0) :
    y ∈ Submodule.span K (Set.range fun l : (Finset.range (N + 1)).filter (· ∉ C.order_nonpos_and_gap_encard_eq) => C.f l) := by
  classical
  have hy' := ((hS.hReduce K g C hC).1 y).1 hy
  rw [hy', finsum_eq_sum_of_support_subset (s := Finset.range (N + 1))]
  · refine Submodule.sum_mem _ fun l hl => ?_
    by_cases hg : l ∈ C.order_nonpos_and_gap_encard_eq
    · rw [hC.zero l hg, smul_zero]; exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l, ?_⟩, rfl⟩)
      exact Finset.mem_filter.mpr ⟨hl, hg⟩
  · intro l hl
    simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hl ⊢
    by_contra hLevelParam
    exact hl (by rw [hCoeffZero41 _ (by omega), zero_smul])

theorem reduction_family_card_bound (hS : FiltrationProperties) {g : ℕ} (C : SaturatedFiltration K g) (hg : 0 < g) (hC : C.IsStandard)
    (hy : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, IsMonicPole j y ∧ SupportedIn (algebraMap O K).range y)
    (N : ℕ) (hN : 2 * g ≤ N + 1) {ι : Type} [Fintype ι] (z : ι → (ResidueField O)⸨X⸩)
    (hz : ∀ i, z i ∈ reductionSubalgebra (O := O) C.ring ∧ z i ≠ 0 ∧ ∀ n < -(N : ℤ), (z i).coeff n = 0)
    (hinj : Function.Injective fun i => (z i).order) : Fintype.card ι + g ≤ N + 1 := by
  classical
  have hlift := fun i => residue_reduction_of_mem C hg hy (hz i).1 N hN (hz i).2.2
  choose y hyA hyz hCoeffZero41 using hlift
  set F := (Finset.range (N + 1)).filter (· ∉ C.order_nonpos_and_gap_encard_eq) with hF
  set W := Submodule.span K (Set.range fun l : F => C.f l) with hW
  have hCardAddGenus : F.card + g = N + 1 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range (N + 1)) (fun l => l ∈ C.order_nonpos_and_gap_encard_eq)
    have h2 : (Finset.range (N + 1)).filter (fun l => l ∈ C.order_nonpos_and_gap_encard_eq) = C.order_nonpos_and_gap_encard_eq := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
      intro hl
      have := (hC.range l hl).2
      omega
    rw [h2, hC.card, Finset.card_range] at h1
    have hF' : F.card = ((Finset.range (N + 1)).filter (fun l => ¬ l ∈ C.order_nonpos_and_gap_encard_eq)).card := rfl
    omega
  have hmem : ∀ i, (y i).map (algebraMap O K) ∈ W := fun i =>
    mem_span_nongap_f_of_pole_order_le hS C hC (hyA i) N (fun n hn => by simp [hCoeffZero41 i n hn])
  have hrank : Module.finrank K W ≤ F.card := by
    have := finrank_range_le_card (R := K) (fun l : F => C.f l)
    simpa [Set.finrank] using this
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range _)
  by_contra hlt
  let v : ι → W := fun i => ⟨(y i).map (algebraMap O K), hmem i⟩
  have hnot : ¬ LinearIndependent K v := fun h => by
    have := h.fintype_card_le_finrank
    omega
  obtain ⟨c, hc, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have hc0 : ∑ j, c j • (y j).map (algebraMap O K) = 0 := by
    have := congrArg Subtype.val hc
    simpa [v] using this
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors O) Finset.univ c
  choose a ha using fun j => hb j (Finset.mem_univ j)
  have hMapBNeZero : algebraMap O K (b : O) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr (nonZeroDivisors.ne_zero b.2)
  have hai : a i ≠ 0 := by
    intro h0
    have := ha i
    rw [h0, map_zero, Algebra.smul_def] at this
    exact mul_ne_zero hMapBNeZero hi this.symm
  obtain ⟨i₁, hi₁, hMinOrder⟩ := (Finset.univ.filter fun j => a j ≠ 0).exists_min_image
    (fun j => IsDiscreteValuationRing.addVal O (a j)) ⟨i, by simpa using hai⟩
  have haNeZero : a i₁ ≠ 0 := by simpa using hi₁
  have hdvd : ∀ j, a i₁ ∣ a j := by
    intro j
    by_cases hj : a j = 0
    · rw [hj]; exact dvd_zero _
    · exact IsDiscreteValuationRing.addVal_le_iff_dvd.mp (hMinOrder j (by simpa using hj))
  choose e he using hdvd
  have he1 : e i₁ = 1 := by
    have := he i₁
    exact (mul_left_cancel₀ haNeZero (this.symm.trans (mul_one _).symm))
  have hrel : ∀ n, ∑ j, e j * (y j).coeff n = 0 := by
    intro n
    have h := congrArg (fun x : K⸨X⸩ => x.coeff n) hc0
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.map_coeff,
      HahnSeries.coeff_zero] at h
    have key : algebraMap O K (a i₁) * algebraMap O K (∑ j, e j * (y j).coeff n) = 0 := by
      rw [map_sum, Finset.mul_sum]
      have hj : ∀ j, algebraMap O K (a i₁) * algebraMap O K (e j * (y j).coeff n) =
          algebraMap O K (b : O) * (c j * algebraMap O K ((y j).coeff n)) := by
        intro j
        rw [← map_mul, ← mul_assoc, ← he j, map_mul, ha j, Algebra.smul_def, mul_assoc]
      simp_rw [hj, ← Finset.mul_sum, h, mul_zero]
    have := (mul_eq_zero.mp key).resolve_left
      ((map_ne_zero_iff _ (IsFractionRing.injective O K)).mpr haNeZero)
    exact (map_eq_zero_iff _ (IsFractionRing.injective O K)).mp this
  have hSumZero : ∑ j, residue O (e j) • z j = 0 := by
    ext n
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero, ← hyz,
      HahnSeries.map_coeff]
    rw [← map_zero (residue O), ← hrel n, map_sum]
    simp
  have := coeff_eq_zero_of_distinct_orders z (fun j => (hz j).2.1) hinj _ hSumZero i₁
  rw [he1, map_one] at this
  exact one_ne_zero this

theorem residue_image_order_and_gap_bounds (hS : FiltrationProperties) {g : ℕ} (C : SaturatedFiltration K g) (hg : 0 < g) (hC : C.IsStandard)
    (hy : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, IsMonicPole j y ∧ SupportedIn (algebraMap O K).range y)
    (hf : ∀ h < 2 * g, ∃ a ≠ (0 : K), SupportedIn (algebraMap O K).range (a • C.f h)) :
    (∀ f ∈ reductionSubalgebra (O := O) C.ring, f.order ≤ 0) ∧
      {k : ℕ | ∀ f ∈ reductionSubalgebra (O := O) C.ring, f.order ≠ -k}.encard = g := by
  classical
  set A := reductionSubalgebra (O := O) C.ring with hA
  have hU : ∀ {ι : Type} [Fintype ι] (z : ι → (ResidueField O)⸨X⸩),
      (∀ i, z i ∈ A ∧ z i ≠ 0 ∧ ∀ n < -((2 * g - 1 : ℕ) : ℤ), (z i).coeff n = 0) →
      Function.Injective (fun i => (z i).order) → Fintype.card ι + g ≤ 2 * g - 1 + 1 :=
    fun z hz hinj => reduction_family_card_bound hS C hg hC hy (2 * g - 1) (by omega) z hz hinj
  have hOrderGe : ∀ f : (ResidueField O)⸨X⸩, -((2 * g - 1 : ℕ) : ℤ) ≤ f.order →
      ∀ n < -((2 * g - 1 : ℕ) : ℤ), f.coeff n = 0 :=
    fun f hm n hn => HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le hn hm)
  have hOrderNonpos : ∀ f ∈ A, f.order ≤ 0 := by
    intro f hfA
    by_contra hp
    push Not at hp
    have hfNeZero : f ≠ 0 := by rintro rfl; simp at hp
    have hPowOrder : ∀ m : ℕ, f ^ (m + 1) ≠ 0 ∧ (f ^ (m + 1)).order = ((m + 1 : ℕ) : ℤ) * f.order := by
      intro m
      induction m with
      | zero => simp [hfNeZero]
      | succ m ih =>
        refine ⟨pow_ne_zero _ hfNeZero, ?_⟩
        rw [pow_succ, HahnSeries.order_mul ih.1 hfNeZero, ih.2]
        push_cast
        ring
    have := hU (ι := Fin (g + 1)) (fun m => f ^ (m.1 + 1))
      (fun m => ⟨A.pow_mem hfA _, (hPowOrder m).1, hOrderGe _ (by
        rw [(hPowOrder m).2]
        have : (0 : ℤ) ≤ ((m.1 + 1 : ℕ) : ℤ) * f.order := mul_nonneg (by positivity) hp.le
        omega)⟩)
      (fun m m' h => by
        simp only [(hPowOrder _).2] at h
        have := mul_right_cancel₀ hp.ne' h
        exact Fin.ext (by exact_mod_cast Nat.succ_injective (by exact_mod_cast this)))
    simp at this
    omega
  refine ⟨hOrderNonpos, ?_⟩
  have hmonic : ∀ k, 2 * g ≤ k → ∃ f ∈ A, f ≠ 0 ∧ f.order = -(k : ℤ) := by
    intro k hk
    obtain ⟨u, huMem, hu1, hu0⟩ := exists_integral_monic_pole_of_two_genus_le C hg hy k hk
    have hc : (u.map (residue O)).coeff (-(k : ℤ)) = 1 := by simp [HahnSeries.map_coeff, hu1]
    have hMapNeZero : u.map (residue O) ≠ 0 := fun h => by simp [h] at hc
    refine ⟨_, ⟨u, huMem, rfl⟩, hMapNeZero, le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [hc]; exact one_ne_zero)) ?_⟩
    by_contra hlt
    push Not at hlt
    apply mt HahnSeries.coeff_order_eq_zero.mp hMapNeZero
    simp [HahnSeries.map_coeff, hu0 _ hlt]
  have hG : {k : ℕ | ∀ f ∈ A, f.order ≠ -k} =
      (↑((Finset.range (2 * g)).filter (fun k : ℕ => ¬ ∃ f ∈ A, f ≠ 0 ∧ f.order = -(k : ℤ))) : Set ℕ) := by
    ext k
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_range]
    constructor
    · intro h
      refine ⟨?_, fun ⟨f, hfA, _, hfo⟩ => h f hfA hfo⟩
      by_contra hk
      push Not at hk
      obtain ⟨f, hfA, -, hfo⟩ := hmonic k hk
      exact h f hfA hfo
    · rintro ⟨-, h⟩ f hfA hfo
      by_cases hfNeZero : f = 0
      · subst hfNeZero
        simp only [HahnSeries.order_zero, zero_eq_neg, Nat.cast_eq_zero] at hfo
        subst hfo
        exact h ⟨1, A.one_mem, one_ne_zero, by simp⟩
      · exact h ⟨f, hfA, hfNeZero, hfo⟩
  rw [hG, Set.encard_coe_eq_coe_finsetCard]
  norm_cast
  set stabilizerUnits := (Finset.range (2 * g)).filter (fun k : ℕ => ∃ f ∈ A, f ≠ 0 ∧ f.order = -(k : ℤ)) with hNG
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * g))
    (fun k : ℕ => ∃ f ∈ A, f ≠ 0 ∧ f.order = -(k : ℤ))
  rw [Finset.card_range] at hsum
  have hle : stabilizerUnits.card + g ≤ 2 * g := by
    have hch : ∀ k : stabilizerUnits, ∃ f ∈ A, f ≠ 0 ∧ f.order = -(k : ℤ) := fun k => (Finset.mem_filter.mp k.2).2
    choose zFamily2 hzMem23 hzNe16 hzEq using hch
    have := hU zFamily2 (fun k => ⟨hzMem23 k, hzNe16 k, hOrderGe _ (by
        rw [hzEq k]
        have := Finset.mem_range.mp (Finset.mem_filter.mp k.2).1
        omega)⟩)
      (fun k k' h => by
        simp only [hzEq] at h
        exact Subtype.ext (by omega))
    simp only [Fintype.card_coe] at this
    omega
  have hGenusLeCard : g ≤ stabilizerUnits.card := by
    obtain ⟨s, hs, hsA, hsCard⟩ := ResidueBasis2.exists_residue_family_card_genus C hC hf
    have hbound : ∀ z ∈ s, -((2 * g - 1 : ℕ) : ℤ) ≤ z.order ∧ z.order ≤ 0 := by
      intro z hz
      refine ⟨?_, hOrderNonpos z (hsA z hz).1⟩
      by_contra hlt
      push Not at hlt
      exact mt HahnSeries.coeff_order_eq_zero.mp (hsA z hz).2.1 ((hsA z hz).2.2 _ hlt)
    rw [← hs]
    refine Finset.card_le_card_of_injOn (fun z => (-z.order).toNat) ?_ ?_
    · intro z hz
      have := hbound z hz
      simp only [hNG, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
      refine ⟨by omega, z, (hsA z hz).1, (hsA z hz).2.1, by omega⟩
    · intro z hz z' hz' h
      have := hbound z hz
      have := hbound z' hz'
      exact hsCard hz hz' (by simp only at h; omega)
  simp only [hNG, ne_eq] at hle hGenusLeCard hsum ⊢
  omega

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.ResidueImageBounds
