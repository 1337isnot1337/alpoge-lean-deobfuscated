/- Reading edition
Shows that a Laurent subalgebra admitting a standard integral filtration over a valuation
ring has good reduction by characterizing integral elements via coefficients and applying
smoothness of normal filtrations.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework

noncomputable section

open NumberField
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights
open Genus2

private lemma mem_span_of_mem_ring {R : Type} [CommRing R] {g : ℕ} (C : SaturatedFiltration R g) (hLeadOne4 : C.f 0 = 1)
    (hmul : ∀ i j, C.f i * C.f j ∈ Submodule.span R (Set.range C.f)) {y : R⸨X⸩} (hy : y ∈ C.ring) :
    y ∈ Submodule.span R (Set.range C.f) := by
  have hleft : ∀ i, ∀ z ∈ Submodule.span R (Set.range C.f), C.f i * z ∈ Submodule.span R (Set.range C.f) := by
    intro i z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      exact hmul i j
    | zero => simp
    | add z z' _ _ hz hz' =>
      rw [mul_add]
      exact Submodule.add_mem _ hz hz'
    | smul r z _ hz =>
      rw [smul_eq_algebraMap_mul, mul_left_comm, ← smul_eq_algebraMap_mul]
      exact Submodule.smul_mem _ _ hz
  have hclosed : ∀ x ∈ Submodule.span R (Set.range C.f), ∀ z ∈ Submodule.span R (Set.range C.f),
      x * z ∈ Submodule.span R (Set.range C.f) := by
    intro x hx z hz
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hleft i z hz
    | zero => simp
    | add x x' _ _ hx hx' =>
      rw [add_mul]
      exact Submodule.add_mem _ hx hx'
    | smul r x _ hx =>
      rw [smul_eq_algebraMap_mul, mul_assoc, ← smul_eq_algebraMap_mul]
      exact Submodule.smul_mem _ _ hx
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact Submodule.subset_span hx
  | algebraMap r =>
    rw [← mul_one (algebraMap R R⸨X⸩ r), ← smul_eq_algebraMap_mul, ← hLeadOne4]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  | add x z _ _ hx hz => exact Submodule.add_mem _ hx hz
  | mul x z _ _ hx hz => exact hclosed x hx z hz

private lemma order_eq_of_coeff {K : Type} [Field K] {y : K⸨X⸩} {n : ℤ} (hlt : ∀ m < n, y.coeff m = 0)
    (hn : y.coeff n ≠ 0) : y.order = n := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact hn rfl
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) (not_lt.mp fun h => ?_)
  exact HahnSeries.coeff_order_eq_zero.not.mpr hy (hlt _ h)

variable {F : Type} [Field F] (O : Subring F)

private lemma algebraMap_subring_eq_single_zero (r : O) : algebraMap O F⸨X⸩ r = HahnSeries.single 0 (r : F) := by
  rw [HahnSeries.algebraMap_apply']
  ext n
  simp [PowerSeries.algebraMap_apply, HahnSeries.coeff_single]
  rfl

local instance : @IsScalarTower O F F⸨X⸩ _ (Algebra.toSMul : SMul F F⸨X⸩) (Algebra.toSMul : SMul O F⸨X⸩) :=
  IsScalarTower.of_algebraMap_eq (R := O) (S := F) (A := F⸨X⸩) fun r => by rw [algebraMap_subring_eq_single_zero, algebraMap_eq_single_zero]; rfl

private def laurentInclusion : O⸨X⸩ →ₐ[O] F⸨X⸩ where
  toFun x := x.map O.subtype
  map_one' := by
    ext n
    by_cases hn : n = 0 <;> simp [HahnSeries.coeff_one, hn]
  map_mul' _ _ := HahnSeries.map_mul (f := (O.subtype : O →+* F).toNonUnitalRingHom)
  map_zero' := by
    ext n
    simp
  map_add' _ _ := by
    ext n
    simp
  commutes' r := by
    rw [algebraMap_subring_eq_single_zero, algebraMap_eq_single_zero]
    ext n
    by_cases hn : n = 0 <;> simp [hn]

private lemma laurentInclusion_injective : Function.Injective (laurentInclusion O) := fun x y h => by
  ext n
  exact congrArg (fun z : F⸨X⸩ => z.coeff n) h

private lemma map_subring_smul (r : O) (x : O⸨X⸩) : laurentInclusion O (r • x) = (r : F) • laurentInclusion O x := by
  ext n
  change ((r • x).coeff n : F) = (r : F) • ((x.coeff n : O) : F)
  simp

private lemma map_mem_span_of_mem_span3 {f : ℕ → O⸨X⸩} {x : O⸨X⸩} (hx : x ∈ Submodule.span O (Set.range f)) :
    laurentInclusion O x ∈ Submodule.span F (Set.range fun j => laurentInclusion O (f j)) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    exact Submodule.subset_span ⟨j, rfl⟩
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add]
    exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    rw [map_subring_smul]
    exact Submodule.smul_mem _ _ hy

variable {O} {g : ℕ} (D : SaturatedFiltration O g)

private lemma mem_span_of_mem_mapped_ring (hD : D.IsStandard) {y : F⸨X⸩} (hy : y ∈ (D.map O.subtype).ring) :
    y ∈ Submodule.span F (Set.range (D.map O.subtype).f) := by
  refine mem_span_of_mem_ring _ ?_ (fun i j => ?_) hy
  · change laurentInclusion O (D.f 0) = 1
    rw [hD.one, map_one]
  · have h := map_mem_span_of_mem_span3 O (hD.mul i j)
    rw [map_mul] at h
    exact h

private lemma mem_mapped_ring_of_mem_map {y : F⸨X⸩} (hy : y ∈ D.ring.map (laurentInclusion O)) : y ∈ (D.map O.subtype).ring := by
  obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.mp hy
  clear hy
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Algebra.subset_adjoin ⟨j, rfl⟩
  | algebraMap r =>
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply O F F⸨X⸩]
    exact Subalgebra.algebraMap_mem _ _
  | add x z _ _ hx hz =>
    rw [map_add]
    exact add_mem hx hz
  | mul x z _ _ hx hz =>
    rw [map_mul]
    exact mul_mem hx hz

private lemma mem_map_ring_iff_coeff_mem (hD : D.IsStandard) {y : F⸨X⸩} (hy : y ∈ (D.map O.subtype).ring) :
    y ∈ D.ring.map (laurentInclusion O) ↔ ∀ n, y.coeff n ∈ O := by
  constructor
  · rintro h n
    obtain ⟨z, -, rfl⟩ := Subalgebra.mem_map.mp h
    exact (z.coeff n).2
  · intro hint
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (mem_span_of_mem_mapped_ring D hD hy)
    have hc : ∀ j ∉ D.order_nonpos_and_gap_encard_eq, (c.sum fun i a => a • (D.map O.subtype).f i).coeff (-(j : ℤ)) = c j := by
      intro j hj
      rw [Finsupp.sum, HahnSeries.coeff_sum, Finset.sum_eq_single j]
      · change c j • ((D.f j).coeff (-(j : ℤ)) : F) = c j
        simp [hD.coeffSingle j hj j hj]
      · intro i _ hij
        change c i • ((D.f i).coeff (-(j : ℤ)) : F) = 0
        by_cases hi : i ∈ D.order_nonpos_and_gap_encard_eq
        · rw [hD.zero i hi]
          simp
        · simp [hD.coeffSingle i hi j hj, Ne.symm hij]
      · intro hj'
        simp [Finsupp.notMem_support_iff.mp hj']
    rw [Finsupp.sum]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    by_cases hi : i ∈ D.order_nonpos_and_gap_encard_eq
    · change c i • laurentInclusion O (D.f i) ∈ _
      rw [hD.zero i hi, map_zero, smul_zero]
      exact zero_mem _
    · have hci : c i ∈ O := hc i hi ▸ hint _
      refine Subalgebra.mem_map.mpr ⟨(⟨c i, hci⟩ : O) • D.f i,
        smul_mem_laurent_subalgebra _ _ (Algebra.subset_adjoin ⟨i, rfl⟩), ?_⟩
      rw [map_subring_smul]
      rfl

private lemma good_reduction_of_smooth_filtration (A : Subalgebra F F⸨X⸩) (w : AbsoluteValue F ℝ) (μ : Fˣ)
    (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (hO : ∀ a, a ∈ O ↔ w a ≤ 1) (hD : D.IsStandard) (hΦ : IsLeadingScaledAuto μ Φ)
    (hA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (D.map O.subtype).ring) (hSmooth37 : Algebra.Smooth O D.ring) :
    HasSmoothIntegralModel g A w := by
  let ι : A →ₐ[F] F⸨X⸩ := (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩).comp A.val
  have hι : Function.Injective ι := Φ.injective.comp Subtype.val_injective
  let P : Subalgebra O F⸨X⸩ := D.ring.map (laurentInclusion O)
  let B : Subalgebra O A := P.comap (ι.restrictScalars O)
  have hAD : ∀ y, y ∈ (D.map O.subtype).ring ↔ ∃ a : A, ι a = y := by
    intro y
    rw [← hA, Subalgebra.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, a.2, rfl⟩
  have hB : ∀ a : A, a ∈ B ↔ ι a ∈ P := fun a => Iff.rfl
  refine ⟨ι, μ, O, B, ⟨μ.ne_zero, fun f => ?_, fun k hk => ?_⟩, hO, fun f => ?_, ?_, ?_⟩
  · by_cases hf : (f : F⸨X⸩) = 0
    · have h0 : ι f = 0 := by
        change Φ f = 0
        rw [hf, map_zero]
      simp [h0, hf]
    · have h := hΦ (f : F⸨X⸩).order f (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)
      have hlead : (f : F⸨X⸩).coeff (f : F⸨X⸩).order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hf
      have hOrderEq : (ι f).order = (f : F⸨X⸩).order :=
        order_eq_of_coeff (y := Φ f) h.1 (by rw [h.2]; exact mul_ne_zero (Units.ne_zero _) hlead)
      refine ⟨hOrderEq, ?_⟩
      rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hOrderEq]
      change (Φ f).coeff _ = _
      rw [h.2, Units.val_zpow_eq_zpow_val, Algebra.algebraMap_self, RingHom.id_apply]
  · have hkNotMem : k ∉ D.order_nonpos_and_gap_encard_eq := fun hk' => by
      have := (hD.range k hk').2
      have := hk.1
      omega
    have hlt : ∀ n : ℤ, n < -(k : ℤ) → ((D.map O.subtype).f k).coeff n = 0 := by
      intro n hn
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
      have hm : m ∉ D.order_nonpos_and_gap_encard_eq := fun h => by
        have := (hD.range m h).2
        have := hk.1
        omega
      change (((D.f k).coeff (-(m : ℤ)) : O) : F) = 0
      rw [hD.coeffSingle k hkNotMem m hm]
      split_ifs with hAuxBound6
      · omega
      · rfl
    have hCoeffOne : ((D.map O.subtype).f k).coeff (-(k : ℤ)) = 1 := by
      change (((D.f k).coeff (-(k : ℤ)) : O) : F) = 1
      simp [hD.coeffSingle k hkNotMem k hkNotMem]
    have hOrderNeg : ((D.map O.subtype).f k).order = -(k : ℤ) :=
      order_eq_of_coeff hlt (by rw [hCoeffOne]; exact one_ne_zero)
    refine ⟨(D.map O.subtype).f k, Submodule.subset_span ?_, hOrderNeg, ?_, fun n => (hO _).mp ((D.f k).coeff n).2⟩
    · exact (hAD _).mp (Algebra.subset_adjoin ⟨k, rfl⟩)
    · rw [HahnSeries.leadingCoeff_eq, hOrderNeg, hCoeffOne]
  · rw [hB, mem_map_ring_iff_coeff_mem D hD ((hAD _).mpr ⟨f, rfl⟩)]
    exact forall_congr' fun n => hO _
  · have key : ∀ y ∈ Submodule.span F (Set.range (D.map O.subtype).f),
        ∃ a ∈ Submodule.span F (B : Set A), ι a = y := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        obtain ⟨b, hb⟩ := (hAD _).mp (Algebra.subset_adjoin ⟨j, rfl⟩ :
          (D.map O.subtype).f j ∈ (D.map O.subtype).ring)
        refine ⟨b, Submodule.subset_span ((hB b).mpr ?_), hb⟩
        rw [hb]
        exact Subalgebra.mem_map.mpr ⟨D.f j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
      | zero => exact ⟨0, zero_mem _, map_zero ι⟩
      | add y z _ _ hy hz =>
        obtain ⟨a, ha, rfl⟩ := hy
        obtain ⟨b, hb, rfl⟩ := hz
        exact ⟨a + b, add_mem ha hb, map_add ι a b⟩
      | smul c y _ hy =>
        obtain ⟨a, ha, rfl⟩ := hy
        refine ⟨c • a, Submodule.smul_mem _ c ha, ?_⟩
        rw [Algebra.smul_def, map_mul, AlgHom.commutes, ← smul_eq_algebraMap_mul]
    rw [eq_top_iff]
    rintro a -
    obtain ⟨a', ha', he⟩ := key (ι a) (mem_span_of_mem_mapped_ring D hD ((hAD _).mpr ⟨a, rfl⟩))
    rwa [hι he] at ha'
  · have hP : B.map (ι.restrictScalars O) = P := by
      ext y
      constructor
      · intro hy
        obtain ⟨b, hb, rfl⟩ := Subalgebra.mem_map.mp hy
        exact hb
      · intro hy
        obtain ⟨a, rfl⟩ := (hAD y).mp (mem_mapped_ring_of_mem_map D hy)
        exact Subalgebra.mem_map.mpr ⟨a, hy, rfl⟩
    let e₁ : D.ring ≃ₐ[O] P := Subalgebra.equivMapOfInjective D.ring (laurentInclusion O) (laurentInclusion_injective O)
    let e₂ : B ≃ₐ[O] B.map (ι.restrictScalars O) := Subalgebra.equivMapOfInjective B _ hι
    exact Algebra.Smooth.of_equiv ((e₁.trans (Subalgebra.equivOfEq _ _ hP.symm)).trans e₂.symm)

theorem good_reduction_from_smooth_filtration : FiltrationGoodReductionFromSmoothness := by
  intro _ gradedData F _ _ g A w O D μ Φ hg hO hUpper hD hDiscr hΦ hA
  have hValRing : ∀ x : F, x ∈ O ∨ x⁻¹ ∈ O := by
    intro x
    rw [hO, hO, map_inv₀]
    rcases le_total (w x) 1 with h | h
    · exact Or.inl h
    · exact Or.inr (inv_le_one_of_one_le₀ h)
  obtain ⟨V, hV⟩ : ∃ V : ValuationSubring F, V.toSubring = O := ⟨{ O with mem_or_inv_mem' := hValRing }, rfl⟩
  have : IsIntegrallyClosed O := by
    rw [← hV]
    infer_instance
  have hunit : IsUnit (small g : O) := by
    have hSmallNe : ((small g : ℕ) : F) ≠ 0 := fun h => by
      rw [h, map_zero] at hUpper
      exact zero_ne_one hUpper
    refine isUnit_iff_exists_inv.mpr ⟨⟨((small g : ℕ) : F)⁻¹, (hO _).mpr ?_⟩, Subtype.ext ?_⟩
    · rw [map_inv₀, hUpper, inv_one]
    · simp [hSmallNe]
  exact good_reduction_of_smooth_filtration D A w.1 μ Φ hO hD hΦ hA (gradedData O g D hg hunit hD hDiscr)

end ArithmeticCore.MilnorWood2.PlaneCurveHeights
