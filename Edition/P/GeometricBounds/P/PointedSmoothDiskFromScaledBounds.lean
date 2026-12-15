/- Reading edition
Constructs a pointed smooth form disk over a field extension from compatible basis changes
and bounds on scaled Laurent coefficients and marked point values.
-/

import P.GeometricBounds.M.MarkedHeightReductionDependencies

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2.PointedSmoothDisk

open ArithmeticCore.MilnorWood2 ArithmeticCore.MilnorWood2.Genus2 ArithmeticCore.MilnorWood2.StepBounds

private theorem finite_support_weighted_neg_coeff {R : Type} [CommRing R] (p : ℕ → R) (y : R⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l).Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  have hc : y.coeff (-(l : ℤ)) ≠ 0 := left_ne_zero_of_mul hl
  have ho := HahnSeries.order_le_of_coeff_ne_zero hc
  simp only [Set.mem_Iic]
  omega

private theorem value_add8 {R : Type} [CommRing R] (p : ℕ → R) (y z : R⸨X⸩) :
    nonpositiveCoeffPairing p (y + z) = nonpositiveCoeffPairing p y + nonpositiveCoeffPairing p z := by
  unfold nonpositiveCoeffPairing
  simp only [HahnSeries.coeff_add, add_mul]
  exact finsum_add_distrib (finite_support_weighted_neg_coeff p y) (finite_support_weighted_neg_coeff p z)

private theorem value_smul5 {R : Type} [CommRing R] (p : ℕ → R) (c : R) (y : R⸨X⸩) :
    nonpositiveCoeffPairing p (c • y) = c * nonpositiveCoeffPairing p y := by
  unfold nonpositiveCoeffPairing
  rw [mul_finsum' _ _ (finite_support_weighted_neg_coeff p y)]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]

private theorem value_zero {R : Type} [CommRing R] (p : ℕ → R) : nonpositiveCoeffPairing p 0 = 0 := by
  simp [nonpositiveCoeffPairing]

private theorem order_leadingCoeff_of_first_nonzero {R : Type} [CommRing R] {z : R⸨X⸩} {n : ℤ}
    (h0 : ∀ m < n, z.coeff m = 0) (hn : z.coeff n ≠ 0) : z.order = n ∧ z.leadingCoeff = z.coeff n := by
  have hz : z ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hn
  have hnLeOrder : n ≤ z.order := by
    by_contra h
    have hlc : z.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_eq_zero.not.2 hz
    rw [HahnSeries.leadingCoeff_eq] at hlc
    exact hlc (h0 _ (lt_of_not_ge h))
  have heq : z.order = n := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) hnLeOrder
  exact ⟨heq, by rw [HahnSeries.leadingCoeff_eq, heq]⟩

private def laurentBaseChange (F E : Type) [Field F] [Field E] [Algebra F E] : F⸨X⸩ →+* E⸨X⸩ where
  toFun y := y.map (algebraMap F E)
  map_one' := by ext n; simp [HahnSeries.coeff_one, apply_ite]
  map_mul' x y := HahnSeries.map_mul (algebraMap F E).toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private theorem coeff_laurent_base_change {F E : Type} [Field F] [Field E] [Algebra F E] (y : F⸨X⸩) (n : ℤ) :
    (laurentBaseChange F E y).coeff n = algebraMap F E (y.coeff n) := rfl

private theorem algebraMap_laurent_eq_single2 {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    algebraMap F E⸨X⸩ a = HahnSeries.single 0 (algebraMap F E a) := by
  rw [HahnSeries.algebraMap_apply']
  simp [PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]

private theorem laurent_base_change_algebraMap {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    laurentBaseChange F E (algebraMap F F⸨X⸩ a) = algebraMap F E⸨X⸩ a := by
  ext n
  rw [coeff_laurent_base_change, Genus2.algebraMap_eq_single_zero, algebraMap_laurent_eq_single2]
  by_cases h : n = 0 <;> simp [h]

private theorem algebraMap_laurent_tower {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    algebraMap F E⸨X⸩ a = algebraMap E E⸨X⸩ (algebraMap F E a) := by
  rw [algebraMap_laurent_eq_single2, Genus2.algebraMap_eq_single_zero]

theorem pointed_smooth_disk_of_scaled_bounds (field_arithmetic_inputs : StepBoundInputs) (pointEval2 : PointEvaluationProperties2) {F E : Type} [Field F] [Field E]
    [Algebra F E] {g n : ℕ} {A : Subalgebra F F⸨X⸩} (χ : Fin n → A →ₐ[F] F) (C : SaturatedFiltration F g)
    (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (hC : C.IsStandard) (hΦ : IsLeadingScaledAuto 1 Φ) (hCA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring)
    (p : Fin n → ℕ → F) (hp : ∀ i, IsPoint2 C (p i)) (hChiEq7 : ∀ i (a : A), χ i a = nonpositiveCoeffPairing (p i) (Φ a))
    (D : PointedFiltration E g n) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩) (μ : E) (v : AbsoluteValue E ℝ) (hD : D.IsStandard)
    (hiso : ((⟨C, p⟩ : PointedFiltration F g n).map (algebraMap F E)).EquivariantBasisChanges D 1 Ψ) (hμ : μ ≠ 0)
    (hb : ∀ j ∈ Set.Icc (2 * g) (4 * g), (∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) ∧ ∀ i, v (μ ^ j * D.val i j) ≤ 1) :
    ∃ ι : A →ₐ[F] E⸨X⸩, IsPointedSmoothFormDisk g χ v ι μ := by
  have hS := field_arithmetic_inputs.cells.order_zero_constant_coeff
  have hΨ : (C.map (algebraMap F E)).EquivariantBasisChanges D.toSaturatedFiltration 1 Ψ := hiso.1
  set muUnit : Eˣ := Units.mk0 μ hμ with hMuLower4
  have hMuUnitZpow : ∀ n : ℤ, ((muUnit ^ n : Eˣ) : E) = μ ^ n := fun n => by
    rw [Units.val_zpow_eq_zpow_val, hMuLower4, Units.val_mk0]
  obtain ⟨σ, hσ, hSigmaSpec⟩ := ((hS.base2 E).2 muUnit).1
  let ρ : A →+* E⸨X⸩ := (laurentBaseChange F E).comp (Φ.toRingHom.comp A.val.toRingHom)
  let ι : A →ₐ[F] E⸨X⸩ :=
    { toRingHom := (σ.toRingHom.comp Ψ.toRingHom).comp ρ
      commutes' := fun a => by
        change σ (Ψ (laurentBaseChange F E (Φ (algebraMap F F⸨X⸩ a)))) = _
        rw [AlgEquiv.commutes, laurent_base_change_algebraMap, algebraMap_laurent_tower,
          AlgEquiv.commutes, AlgEquiv.commutes] }
  have hι : ∀ a : A, ι a = σ (Ψ (ρ a)) := fun _ => rfl
  have hReduceMap := ((hS.hReduce F g C hC).2.2.2.2.2.1 E (algebraMap F E)).1
  have hMappedP : ∀ i, IsPoint2 (C.map (algebraMap F E)) (algebraMap F E ∘ p i) := fun i =>
    ((pointEval2 F g C hC).2 (p i) (hp i)).2.2.2.2.1 E (algebraMap F E) |>.1
  have hMapChi : ∀ i (a : A), algebraMap F E (χ i a) = nonpositiveCoeffPairing (algebraMap F E ∘ p i) (ρ a) := fun i a => by
    rw [hChiEq7]
    exact (((pointEval2 F g C hC).2 (p i) (hp i)).2.2.2.2.1 E (algebraMap F E)).2 (Φ a) |>.symm
  have hSpanDecomp : ∀ y ∈ Submodule.span E (Set.range ρ), ∃ c : A →₀ E, σ (Ψ y) = (c.sum fun a e => e • ι a) ∧
      ∀ i, (c.sum fun a e => e * algebraMap F E (χ i a)) = nonpositiveCoeffPairing (algebraMap F E ∘ p i) y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, rfl⟩ := hz
      refine ⟨Finsupp.single a 1, ?_, fun i => ?_⟩
      · rw [Finsupp.sum_single_index (by simp), one_smul, hι]
      · rw [Finsupp.sum_single_index (by simp), one_mul, hMapChi]
    | zero =>
      refine ⟨0, by simp, fun i => ?_⟩
      rw [Finsupp.sum_zero_index, value_zero]
    | add z z' _ _ hz hz' =>
      obtain ⟨c, hc, hci⟩ := hz
      obtain ⟨c', hc', hcSpec⟩ := hz'
      refine ⟨c + c', ?_, fun i => ?_⟩
      · rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_smul _ _ _), map_add, map_add,
          hc, hc']
      · rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_mul _ _ _), value_add8, hci, hcSpec]
    | smul e z _ hz =>
      obtain ⟨c, hc, hci⟩ := hz
      refine ⟨e • c, ?_, fun i => ?_⟩
      · rw [Finsupp.sum_smul_index (fun _ => by simp), Genus2.algEquiv_smul, Genus2.algEquiv_smul, hc,
          Finsupp.smul_sum]
        simp only [mul_smul]
      · rw [Finsupp.sum_smul_index (fun _ => by simp), value_smul5, ← hci, Finsupp.mul_sum]
        simp only [mul_assoc]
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
    obtain ⟨h1, hPhiCoeff⟩ := hΦ n f.1 h0
    have h2 : ∀ m < n, (laurentBaseChange F E (Φ f.1)).coeff m = 0 := fun m hm => by
      rw [coeff_laurent_base_change, h1 m hm, map_zero]
    obtain ⟨h3, hPsiCoeff⟩ := hΨ.1 n _ h2
    obtain ⟨h4, hSigmaCoeff⟩ := hσ n _ h3
    have hValEq14 : (ι f).coeff n = μ ^ n * algebraMap F E (f.1.coeff n) := by
      rw [hι]
      change (σ (Ψ (laurentBaseChange F E (Φ f.1)))).coeff n = _
      rw [hSigmaCoeff, hPsiCoeff, coeff_laurent_base_change, hPhiCoeff, hMuUnitZpow]
      simp
    have hIotaCoeffNeZero : (ι f).coeff n ≠ 0 := by
      rw [hValEq14]
      exact mul_ne_zero (zpow_ne_zero _ hμ) ((map_ne_zero _).2 hlc)
    obtain ⟨ho, hl⟩ := order_leadingCoeff_of_first_nonzero (fun m hm => by rw [hι]; exact h4 m hm) hIotaCoeffNeZero
    refine ⟨ho, ?_⟩
    rw [hl, hValEq14, HahnSeries.leadingCoeff_eq]
  · intro k hk
    have hDfProp : IsMonicPole k (D.f k) := (hS.hReduce E g D.toSaturatedFiltration hD.1).2.1 k hk.1
    have hmem : D.f k ∈ D.ring := Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← hΨ.2] at hmem
    obtain ⟨y, hy, hyk⟩ := Subalgebra.mem_map.1 hmem
    have hG : Set.range (fun j => (C.f j).map (algebraMap F E)) ⊆ Set.range ρ := by
      rintro _ ⟨j, rfl⟩
      have hCfMemRing : C.f j ∈ C.ring := Algebra.subset_adjoin ⟨j, rfl⟩
      rw [← hCA] at hCfMemRing
      obtain ⟨a, ha, haEq⟩ := Subalgebra.mem_map.1 hCfMemRing
      refine ⟨⟨a, ha⟩, ?_⟩
      show laurentBaseChange F E (Φ a) = (C.f j).map (algebraMap F E)
      rw [← haEq]
      rfl
    have hyReduce := ((hS.hReduce E g _ hReduceMap).1 y).1 hy
    have hyMemSpan : y ∈ Submodule.span E (Set.range ρ) := by
      rw [hyReduce]
      by_cases hfin : (Function.support fun l : ℕ =>
          y.coeff (-(l : ℤ)) • (C.map (algebraMap F E)).f l).Finite
      · rw [finsum_eq_sum _ hfin]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span (hG ⟨l, rfl⟩))
      · rw [finsum_of_infinite_support hfin]
        exact Submodule.zero_mem _
    obtain ⟨c, hc, hci⟩ := hSpanDecomp y hyMemSpan
    have hcoeff : ∀ n : ℤ, (μ ^ k • σ (D.f k)).coeff n = μ ^ k * (μ ^ n * (D.f k).coeff n) := fun n => by
      rw [HahnSeries.coeff_smul, hSigmaSpec, hMuUnitZpow, smul_eq_mul]
    refine ⟨μ ^ k • c, μ ^ k • σ (D.f k), ?_, ?_⟩
    · have hSigmaDfEq : σ (D.f k) = σ (Ψ y) := by rw [← show Ψ y = D.f k from hyk]
      rw [Finsupp.sum_smul_index (fun _ => by   simp), hSigmaDfEq, hc, Finsupp.smul_sum]
      simp only [mul_smul]
    have hSmulCoeffZero : ∀ m < -(k : ℤ), (μ ^ k • σ (D.f k)).coeff m = 0 := fun m hm => by
      rw [hcoeff, hDfProp.2 m hm, mul_zero, mul_zero]
    have hSmulCoeffOne : (μ ^ k • σ (D.f k)).coeff (-(k : ℤ)) = 1 := by
      rw [hcoeff, hDfProp.1, mul_one, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hμ)]
    obtain ⟨ho, hl⟩ := order_leadingCoeff_of_first_nonzero hSmulCoeffZero (by rw [hSmulCoeffOne]; exact one_ne_zero)
    refine ⟨ho, by rw [hl, hSmulCoeffOne], fun m => ?_, fun i => ?_⟩
    · by_cases hm : m < -(k : ℤ)
      · rw [hSmulCoeffZero m hm, map_zero]
        exact zero_le_one
      · obtain ⟨w, hw⟩ : ∃ w : ℕ, m = (w : ℤ) - k := ⟨(m + k).toNat, by omega⟩
        have heq : (μ ^ k • σ (D.f k)).coeff m = μ ^ w * D.c k w := by
          rw [hcoeff, ← mul_assoc, SaturatedFiltration.c, ← hw, ← zpow_natCast μ k, ← zpow_add₀ hμ, ← zpow_natCast μ w]
          congr 2
          omega
        rw [heq]
        exact (hb k hk).1 w
    · have hValEq14 : nonpositiveCoeffPairing (algebraMap F E ∘ p i) y = D.val i k := by
        rw [((pointEval2 E g _ hReduceMap).2 _ (hMappedP i)).2.2.2.2.2 D.toSaturatedFiltration 1 Ψ hD.1 hΨ |>.2 (D.val i) (hD.2 i)
          (hiso.2 i) y hy, show Ψ y = D.f k from hyk]
        exact ((pointEval2 E g D.toSaturatedFiltration hD.1).2 (D.val i) (hD.2 i)).2.1 k
      rw [Finsupp.sum_smul_index (fun _ => by simp)]
      have hsum : (c.sum fun a e => μ ^ k * e * algebraMap F E (χ i a)) = μ ^ k * D.val i k := by
        rw [← hValEq14, ← hci, Finsupp.mul_sum]
        simp only [mul_assoc]
      rw [hsum]
      exact (hb k hk).2 i

end ArithmeticCore.MilnorWood2.StepBounds.Scheme2.PointedSmoothDisk
