/- Reading edition
Uses Laurent series base change and bounds on scaled filtration coefficients to construct
an algebra map satisfying the smooth disk condition.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations

private theorem order_and_leading_coeff_of_first_nonzero {R : Type} [CommRing R] {z : R⸨X⸩} {n : ℤ}
    (h0 : ∀ m < n, z.coeff m = 0) (hn : z.coeff n ≠ 0) : z.order = n ∧ z.leadingCoeff = z.coeff n := by
  have hz : z ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hn
  have hControl4 : n ≤ z.order := by
    by_contra h
    have hlc : z.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_eq_zero.not.2 hz
    rw [HahnSeries.leadingCoeff_eq] at hlc
    exact hlc (h0 _ (lt_of_not_ge h))
  have heq : z.order = n := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) hControl4
  exact ⟨heq, by rw [HahnSeries.leadingCoeff_eq, heq]⟩

private def laurentSeriesFieldMap (F E : Type) [Field F] [Field E] [Algebra F E] : F⸨X⸩ →+* E⸨X⸩ where
  toFun y := y.map (algebraMap F E)
  map_one' := by ext n; simp [HahnSeries.coeff_one, apply_ite]
  map_mul' x y := HahnSeries.map_mul (algebraMap F E).toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private theorem coeff_laurent_series_field_map {F E : Type} [Field F] [Field E] [Algebra F E] (y : F⸨X⸩) (n : ℤ) :
    (laurentSeriesFieldMap F E y).coeff n = algebraMap F E (y.coeff n) := rfl

private theorem algebra_map_eq_single_zero5 {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    algebraMap F E⸨X⸩ a = HahnSeries.single 0 (algebraMap F E a) := by
  rw [HahnSeries.algebraMap_apply']
  simp [PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]

private theorem laurent_series_field_map_algebra_map {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    laurentSeriesFieldMap F E (algebraMap F F⸨X⸩ a) = algebraMap F E⸨X⸩ a := by
  ext n
  rw [coeff_laurent_series_field_map, Genus2.algebraMap_eq_single_zero, algebra_map_eq_single_zero5]
  by_cases h : n = 0 <;> simp [h]

private theorem algebra_map_eq_comp_algebra_map {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    algebraMap F E⸨X⸩ a = algebraMap E E⸨X⸩ (algebraMap F E a) := by
  rw [algebra_map_eq_single_zero5, Genus2.algebraMap_eq_single_zero]

theorem smooth_disk_of_scaled_coeff_bounds : SmoothDiskFromSeries := by
  intro hS F E _ _ _ g A C Φ D Ψ μ v hC hΦ hA hD hΨ hμ hbound
  set muUnit : Eˣ := Units.mk0 μ hμ with hMuLower4
  have hValMu : ∀ n : ℤ, ((muUnit ^ n : Eˣ) : E) = μ ^ n := fun n => by
    rw [Units.val_zpow_eq_zpow_val, hMuLower4, Units.val_mk0]
  obtain ⟨σ, hσ, hSigma4⟩ := ((hS.base2 E).2 muUnit).1
  let ρ : A →+* E⸨X⸩ := (laurentSeriesFieldMap F E).comp (Φ.toRingHom.comp A.val.toRingHom)
  let ι : A →ₐ[F] E⸨X⸩ :=
    { toRingHom := (σ.toRingHom.comp Ψ.toRingHom).comp ρ
      commutes' := fun a => by
        change σ (Ψ (laurentSeriesFieldMap F E (Φ (algebraMap F F⸨X⸩ a)))) = _
        rw [AlgEquiv.commutes, laurent_series_field_map_algebra_map, algebra_map_eq_comp_algebra_map,
          AlgEquiv.commutes, AlgEquiv.commutes] }
  have hι : ∀ a : A, ι a = σ (Ψ (ρ a)) := fun _ => rfl
  refine ⟨ι, hμ, ?_, ?_⟩
  · intro f
    by_cases hf : f.1 = 0
    · have : f = 0 := Subtype.ext hf
      subst this
      simp
    set n := f.1.order
    have hlc : f.1.coeff n ≠ 0 := by
      have := HahnSeries.leadingCoeff_eq_zero.not.2 hf
      rwa [HahnSeries.leadingCoeff_eq] at this
    have h0 : ∀ m < n, f.1.coeff m = 0 := fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
    obtain ⟨h1, hC1_2⟩ := hΦ n f.1 h0
    have h2 : ∀ m < n, (laurentSeriesFieldMap F E (Φ f.1)).coeff m = 0 := fun m hm => by
      rw [coeff_laurent_series_field_map, h1 m hm, map_zero]
    obtain ⟨h3, hTriple5⟩ := hΨ.1 n _ h2
    obtain ⟨h4, hFourthAux⟩ := hσ n _ h3
    have hVal2 : (ι f).coeff n = μ ^ n * algebraMap F E (f.1.coeff n) := by
      rw [hι]
      change (σ (Ψ (laurentSeriesFieldMap F E (Φ f.1)))).coeff n = _
      rw [hFourthAux, hTriple5, coeff_laurent_series_field_map, hC1_2, hValMu]
      simp
    have hNonzero : (ι f).coeff n ≠ 0 := by
      rw [hVal2]
      exact mul_ne_zero (zpow_ne_zero _ hμ) ((map_ne_zero _).2 hlc)
    obtain ⟨ho, hl⟩ := order_and_leading_coeff_of_first_nonzero (fun m hm => by rw [hι]; exact h4 m hm) hNonzero
    refine ⟨ho, ?_⟩
    rw [hl, hVal2, HahnSeries.leadingCoeff_eq]
  · intro k hk
    have hMon : IsMonicPole k (D.f k) := (hS.hReduce E g D hD).2.1 k hk.1
    have hmem : D.f k ∈ D.ring := Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← hΨ.2] at hmem
    obtain ⟨y, hy, hyk⟩ := Subalgebra.mem_map.1 hmem
    have hG : Set.range (fun j => (C.f j).map (algebraMap F E)) ⊆ Set.range ρ := by
      rintro _ ⟨j, rfl⟩
      have hCAux14 : C.f j ∈ C.ring := Algebra.subset_adjoin ⟨j, rfl⟩
      rw [← hA] at hCAux14
      obtain ⟨a, ha, hajNe⟩ := Subalgebra.mem_map.1 hCAux14
      refine ⟨⟨a, ha⟩, ?_⟩
      show laurentSeriesFieldMap F E (Φ a) = (C.f j).map (algebraMap F E)
      rw [← hajNe]
      rfl
    have hIdealMap := ((hS.hReduce F g C hC).2.2.2.2.2.1 E (algebraMap F E)).1
    have hYCompat := ((hS.hReduce E g _ hIdealMap).1 y).1 hy
    have hyAux12 : y ∈ Submodule.span E (Set.range ρ) := by
      rw [hYCompat]
      by_cases hfin : (Function.support fun l : ℕ =>
          y.coeff (-(l : ℤ)) • (C.map (algebraMap F E)).f l).Finite
      · rw [finsum_eq_sum _ hfin]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span (hG ⟨l, rfl⟩))
      · rw [finsum_of_infinite_support hfin]
        exact Submodule.zero_mem _
    have hSigma14 : σ (D.f k) ∈ Submodule.span E (Set.range ι) := by
      rw [← hyk]
      change σ (Ψ y) ∈ _
      clear hyk hYCompat hy
      induction hyAux12 using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a, rfl⟩ := hz
        exact Submodule.subset_span ⟨a, (hι a).symm⟩
      | zero => simp
      | add z z' _ _ hz hz' =>
        rw [map_add, map_add]
        exact Submodule.add_mem _ hz hz'
      | smul c z _ hz =>
        rw [Genus2.algEquiv_smul, Genus2.algEquiv_smul]
        exact Submodule.smul_mem _ _ hz
    have hcoeff : ∀ n : ℤ, (μ ^ k • σ (D.f k)).coeff n = μ ^ k * (μ ^ n * (D.f k).coeff n) := fun n => by
      rw [HahnSeries.coeff_smul, hSigma4, hValMu, smul_eq_mul]
    refine ⟨μ ^ k • σ (D.f k), Submodule.smul_mem _ _ hSigma14, ?_⟩
    have hLow4 : ∀ m < -(k : ℤ), (μ ^ k • σ (D.f k)).coeff m = 0 := fun m hm => by
      rw [hcoeff, hMon.2 m hm, mul_zero, mul_zero]
    have hBase4 : (μ ^ k • σ (D.f k)).coeff (-(k : ℤ)) = 1 := by
      rw [hcoeff, hMon.1, mul_one, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hμ)]
    obtain ⟨ho, hl⟩ := order_and_leading_coeff_of_first_nonzero hLow4 (by rw [hBase4]; exact one_ne_zero)
    refine ⟨ho, by rw [hl, hBase4], fun n => ?_⟩
    by_cases hn : n < -(k : ℤ)
    · rw [hLow4 n hn, map_zero]
      exact zero_le_one
    · obtain ⟨w, hw⟩ : ∃ w : ℕ, n = (w : ℤ) - k := ⟨(n + k).toNat, by omega⟩
      have heq : (μ ^ k • σ (D.f k)).coeff n = μ ^ w * D.c k w := by
        rw [hcoeff, ← mul_assoc, SaturatedFiltration.c, ← hw, ← zpow_natCast μ k, ← zpow_add₀ hμ, ← zpow_natCast μ w]
        congr 2
        omega
      rw [heq]
      exact hbound k hk w

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
