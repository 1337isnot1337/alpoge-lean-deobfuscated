/- Reading edition
Transfers marked reduction of a pointed curve at a finite place to the associated standard
filtration equipped with its marked evaluation sequences.
-/

import P.GeometricBounds.M.MarkedHeightReductionDependencies

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.StepBounds.Scheme2.MarkedReductionTransfer

open ArithmeticCore.MilnorWood2 ArithmeticCore.MilnorWood2.Genus2 ArithmeticCore.MilnorWood2.StepBounds

private theorem support_coeff_mul_finite {R : Type} [CommRing R] (p : ℕ → R) (y : R⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l).Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset ?_
  intro l hl
  have h : y.coeff (-(l : ℤ)) ≠ 0 := fun h => hl (by simp [h])
  have := HahnSeries.order_le_of_coeff_ne_zero h
  simp only [Set.mem_Iic]
  omega

private theorem value_smul6 {R : Type} [CommRing R] (p : ℕ → R) (c : R) (y : R⸨X⸩) :
    nonpositiveCoeffPairing p (c • y) = c * nonpositiveCoeffPairing p y := by
  unfold nonpositiveCoeffPairing
  rw [mul_finsum' _ _ (support_coeff_mul_finite p y)]
  congr 1
  ext l
  rw [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]

private theorem order_leadingCoeff_of_scaled_equiv {R : Type} [CommRing R] {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsLeadingScaledAuto μ Φ)
    {y : R⸨X⸩} (hy : y ≠ 0) :
    (Φ y).order = y.order ∧ (Φ y).leadingCoeff = (μ ^ y.order : Rˣ) * y.leadingCoeff := by
  obtain ⟨hLow, hlead⟩ := hΦ y.order y (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)
  have hNonzero : (Φ y).coeff y.order ≠ 0 := by
    rw [hlead]
    intro h
    exact hy (HahnSeries.coeff_order_eq_zero.1 ((Units.mul_right_eq_zero _).1 h))
  have hPhiNe : Φ y ≠ 0 := fun h => hNonzero (by rw [h, HahnSeries.coeff_zero])
  have hOrderEq18 : (Φ y).order = y.order := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hNonzero) ?_
    by_contra h
    exact hPhiNe (HahnSeries.coeff_order_eq_zero.1 (hLow _ (lt_of_not_ge h)))
  refine ⟨hOrderEq18, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hOrderEq18, hlead]

private theorem finitePlace_le_one_iff_valuation {F : Type} [Field F] [NumberField F] (w : NumberField.FinitePlace F)
    (a : F) : w a ≤ 1 ↔ (NumberField.FinitePlace.maximalIdeal w).valuation F a ≤ 1 := by
  rw [← NumberField.FinitePlace.norm_embedding_eq, NumberField.FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]

private theorem algebraMap_laurent_eq_single3 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (r : R) :
    algebraMap R S⸨X⸩ r = HahnSeries.single 0 (algebraMap R S r) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  simp [HahnSeries.C_apply]

private def laurentMapAlgHom (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : R⸨X⸩ →ₐ[R] S⸨X⸩ where
  toFun y := y.map (algebraMap R S)
  map_one' := HahnSeries.map_one (algebraMap R S).toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (algebraMap R S).toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero (algebraMap R S).toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add (algebraMap R S).toAddMonoidHom
  commutes' r := by
    ext n
    change algebraMap R S ((algebraMap R R⸨X⸩ r).coeff n) = (algebraMap R S⸨X⸩ r).coeff n
    rw [algebraMap_eq_single_zero, algebraMap_laurent_eq_single3]
    by_cases h : n = 0 <;> simp [h]

private theorem laurent_base_change_injective {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (h : Function.Injective (algebraMap R S)) : Function.Injective (laurentMapAlgHom R S) := by
  intro y z hyz
  ext n
  apply h
  have := congrArg (fun s : S⸨X⸩ => s.coeff n) hyz
  exact this

theorem marked_filtration_of_marked_reduction (field_arithmetic_inputs : StepBoundInputs) (pointEval2 : PointEvaluationProperties2) {F : Type} [Field F]
    [NumberField F] {g n : ℕ} {A : Subalgebra F F⸨X⸩} (χ : Fin n → A →ₐ[F] F) (hg : 0 < g)
    (hA : IsPointedCurve2 g A) (C : SaturatedFiltration F g) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (hC : C.IsStandard) (hΦ : IsLeadingScaledAuto 1 Φ)
    (hCA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring) (p : Fin n → ℕ → F) (hp : ∀ i, IsPoint2 C (p i))
    (hChiEq8 : ∀ i (a : A), χ i a = nonpositiveCoeffPairing (p i) (Φ a)) (w : NumberField.FinitePlace F)
    (hw : MarkedReduction2 g χ w.1) : HasGoodModelAt2 (⟨C, p⟩ : PointedFiltration F g n) w := by
  have order_zero_constant_coeff := field_arithmetic_inputs.cells.order_zero_constant_coeff
  obtain ⟨-, hOrderEq18, hAThird⟩ := hA
  obtain ⟨ι, μ, O, B, ⟨hμ, hOrderSpec, hMon⟩, hO, hB, hSpan, hBasisData, hPeriod⟩ := hw
  have hOEq : O = ((NumberField.FinitePlace.maximalIdeal w).valuation F).integer := by
    ext a
    exact (hO a).trans (finitePlace_le_one_iff_valuation w a)
  have : IsDiscreteValuationRing O := hOEq ▸ inferInstance
  have : IsFractionRing O F := hOEq ▸ inferInstance
  have hInj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h := (hOrderSpec f).2
    rw [hf, HahnSeries.leadingCoeff_zero, Algebra.algebraMap_self, RingHom.id_apply] at h
    have h' := (mul_eq_zero.1 h.symm).resolve_left (zpow_ne_zero _ hμ)
    exact Subtype.ext (HahnSeries.leadingCoeff_eq_zero.1 h')
  have hOrderNonpos : ∀ f ∈ ι.range, f.order ≤ 0 := by
    intro f hf
    obtain ⟨a, rfl⟩ := (AlgHom.mem_range ι).1 hf
    rw [(hOrderSpec a).1]
    exact hOrderEq18 a.1 a.2
  have hGapCard : {k : ℕ | ∀ f ∈ ι.range, f.order ≠ -k}.encard = g := by
    rw [← hAThird]
    congr 1
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h f hf
      have := h (ι ⟨f, hf⟩) (AlgHom.mem_range_self _ _)
      rwa [(hOrderSpec _).1] at this
    · intro h f hf
      obtain ⟨a, rfl⟩ := (AlgHom.mem_range ι).1 hf
      rw [(hOrderSpec a).1]
      exact h a.1 a.2
  obtain ⟨C', hMove, -, hRange⟩ := (order_zero_constant_coeff.hMinimalVectors F g ι.range).1 hOrderNonpos hGapCard
  have hm1 : ∀ x y : ℝ, x ≤ 1 → 0 ≤ y → y ≤ 1 → x * y ≤ 1 := fun x y hx hy0 hy => by nlinarith
  have hSmul : ∀ (c : F) (y : A), ι (c • y) = c • ι y := fun c y => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, smul_eq_algebraMap_mul]
  have hCoeffLe : ∀ (x : A) (n : ℤ), x ∈ B → w ((ι x).coeff n) ≤ 1 := fun x n hx => (hB x).1 hx n
  have hExistsY : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C'.ring, IsMonicPole j y ∧
      SupportedIn (algebraMap O F).range y := by
    intro j hj
    obtain ⟨f, hf, hfo, hfl, hfw⟩ := hMon j hj
    have hfR : f ∈ ι.range := by
      clear hfo hfl hfw
      induction hf using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, rfl⟩ := hy
        exact AlgHom.mem_range_self _ _
      | zero => exact Subalgebra.zero_mem _
      | add y z _ _ hy hz => exact Subalgebra.add_mem _ hy hz
      | smul c y _ hy => exact smul_mem_laurent_subalgebra _ c hy
    refine ⟨f, hRange ▸ hfR, ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (hfo ▸ hn)⟩,
      fun n => ⟨⟨f.coeff n, (hO _).2 (hfw n)⟩, rfl⟩⟩
    rw [← hfo, ← HahnSeries.leadingCoeff_eq, hfl]
  have hint : ∀ x : A, ∃ a : F, a ≠ 0 ∧ w a ≤ 1 ∧ ∀ n, w ((a • ι x).coeff n) ≤ 1 := by
    intro x
    have hx : x ∈ Submodule.span F (B : Set A) := hSpan ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy => exact ⟨1, one_ne_zero, by simp, fun n => by simpa using hCoeffLe y n hy⟩
    | zero => exact ⟨1, one_ne_zero, by simp, fun n => by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, ha0, hValLe25, ha⟩ := hy
      obtain ⟨c, hc0, hc1, hc⟩ := hz
      refine ⟨a * c, mul_ne_zero ha0 hc0, ?_, fun n => ?_⟩
      · rw [map_mul]
        exact hm1 _ _ hValLe25 (by positivity) hc1
      · have he : ((a * c) • ι (y + z)).coeff n = c * (a • ι y).coeff n + a * (c • ι z).coeff n := by
          simp only [map_add, HahnSeries.coeff_smul, HahnSeries.coeff_add, smul_eq_mul]
          ring
        rw [he]
        refine (NumberField.FinitePlace.add_le w _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
        · exact hm1 _ _ hc1 (by positivity) (ha n)
        · exact hm1 _ _ hValLe25 (by positivity) (hc n)
    | smul c y _ hy =>
      obtain ⟨a, ha0, hValLe25, ha⟩ := hy
      by_cases hc : w c ≤ 1
      · refine ⟨a, ha0, hValLe25, fun n => ?_⟩
        have he : (a • ι (c • y)).coeff n = c * (a • ι y).coeff n := by
          simp only [hSmul, HahnSeries.coeff_smul, smul_eq_mul]
          ring
        rw [he, map_mul]
        exact hm1 _ _ hc (by positivity) (ha n)
      · have hc0 : c ≠ 0 := by
          rintro rfl
          simp at hc
        refine ⟨a * c⁻¹, mul_ne_zero ha0 (inv_ne_zero hc0), ?_, fun n => ?_⟩
        · rw [map_mul, map_inv₀]
          exact hm1 _ _ hValLe25 (by positivity) (inv_le_one_of_one_le₀ (le_of_not_ge hc))
        · have he : ((a * c⁻¹) • ι (c • y)).coeff n = (a • ι y).coeff n := by
            simp only [hSmul, HahnSeries.coeff_smul, smul_eq_mul]
            field_simp
          rw [he]
          exact ha n
  have hScale : ∀ h < 2 * g, ∃ a ≠ (0 : F), SupportedIn (algebraMap O F).range (a • C'.f h) := by
    intro h _
    have hmem : C'.f h ∈ ι.range := hRange ▸ Algebra.subset_adjoin ⟨h, rfl⟩
    obtain ⟨x, hx⟩ := (AlgHom.mem_range ι).1 hmem
    obtain ⟨a, ha0, -, ha⟩ := hint x
    exact ⟨a, ha0, fun n => ⟨⟨_, (hO _).2 (hx ▸ ha n)⟩, rfl⟩⟩
  obtain ⟨D, hDModel, hDSpec2, -⟩ := field_arithmetic_inputs.cells.model O F g C' hg hMove hExistsY hScale
  have hReduceO := (order_zero_constant_coeff.hReduce O g D hDModel).2.2.2.2.2.1 F (algebraMap O F)
  have hReduceF := (order_zero_constant_coeff.hReduce F g (D.map (algebraMap O F)) hReduceO.1).1
  let φ₁ : B →ₐ[O] F⸨X⸩ :=
    { (ι : A →+* F⸨X⸩).comp (B.val : B →+* A) with
      commutes' := fun r => by
        change ι (algebraMap O A r) = algebraMap O F⸨X⸩ r
        rw [IsScalarTower.algebraMap_apply O F A, AlgHom.commutes, algebraMap_laurent_eq_single3,
          algebraMap_laurent_eq_single3]
        rfl }
  let T : Subalgebra O F⸨X⸩ := Algebra.adjoin O (Set.range (D.map (algebraMap O F)).f)
  have hSmulMem : ∀ (c : O) (s : F⸨X⸩), s ∈ T → (c : F) • s ∈ T := by
    intro c s hs
    have he : algebraMap F F⸨X⸩ (c : F) = algebraMap O F⸨X⸩ c := by
      rw [algebraMap_eq_single_zero, algebraMap_laurent_eq_single3]
      rfl
    rw [smul_eq_algebraMap_mul, he]
    exact T.mul_mem (T.algebraMap_mem c) hs
  have hφ₂ : ((laurentMapAlgHom O F).comp D.ring.val).range = T := by
    rw [AlgHom.range_comp, Subalgebra.range_val, SaturatedFiltration.ring, AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  have hφ₁ : φ₁.range = T := by
    apply le_antisymm
    · rintro _ ⟨b, rfl⟩
      change ι b.1 ∈ T
      have hz : ι b.1 ∈ (D.map (algebraMap O F)).ring := by
        rw [hDSpec2, hRange]
        exact AlgHom.mem_range_self ι b.1
      rw [(hReduceF _).1 hz]
      refine finsum_induction (· ∈ T) T.zero_mem (fun _ _ => T.add_mem) (fun l => ?_)
      exact hSmulMem ⟨_, (hO _).2 ((hB b.1).1 b.2 _)⟩ _ (Algebra.subset_adjoin ⟨l, rfl⟩)
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨l, rfl⟩
      have hz : (D.map (algebraMap O F)).f l ∈ ι.range := by
        rw [← hRange, ← hDSpec2]
        exact Algebra.subset_adjoin ⟨l, rfl⟩
      obtain ⟨a, ha⟩ := (AlgHom.mem_range ι).1 hz
      have haB : a ∈ B := by
        refine (hB a).2 (fun n => ?_)
        rw [ha]
        exact (hO _).1 ((D.f l).coeff n).2
      exact ⟨⟨a, haB⟩, ha⟩
  have h₁ : Function.Injective φ₁ := fun x y h => Subtype.ext (hInj h)
  have h₂ : Function.Injective ((laurentMapAlgHom O F).comp D.ring.val) :=
    (laurent_base_change_injective (IsFractionRing.injective O F)).comp Subtype.val_injective
  let e : B ≃ₐ[O] D.ring := (AlgEquiv.ofInjective φ₁ h₁).trans
    ((Subalgebra.equivOfEq _ _ (hφ₁.trans hφ₂.symm)).trans (AlgEquiv.ofInjective _ h₂).symm)
  have he : ∀ b : B, laurentMapAlgHom O F (e b).1 = ι b.1 := by
    intro b
    have h := AlgEquiv.ofInjective_apply _ h₂ (e b)
    simp only [e, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply] at h
    exact h.symm
  have hSmooth : Algebra.Smooth O D.ring := Algebra.Smooth.of_equiv e
  let κ : C.ring →ₐ[F] A :=
    AlgHom.codRestrict ((Φ.symm : F⸨X⸩ →ₐ[F] F⸨X⸩).comp C.ring.val) A (fun x => by
    have hx : (x : F⸨X⸩) ∈ A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) := by rw [hCA]; exact x.2
    obtain ⟨a, ha, hax⟩ := Subalgebra.mem_map.1 hx
    change Φ.symm x ∈ A
    rw [← hax]
    simpa using ha)
  have hκ : ∀ x : C.ring, Φ (κ x : F⸨X⸩) = x := fun x => by simp [κ]
  let μ' : Fˣ := Units.mk0 μ hμ
  obtain ⟨Ψ, hΨ, hPsiSpec⟩ := (field_arithmetic_inputs.cells.hNormalFormData F g C μ' hC).2.2 (ι.comp κ) (fun f => by
    by_cases ha : (κ f : F⸨X⸩) = 0
    · have hf : (f : F⸨X⸩) = 0 := by rw [← hκ f, ha, map_zero]
      have ha' : κ f = 0 := Subtype.ext ha
      simp [hf, ha']
    · obtain ⟨ho, hl⟩ := order_leadingCoeff_of_scaled_equiv hΦ ha
      change (ι (κ f)).order = _ ∧ (ι (κ f)).leadingCoeff = _
      rw [← hκ f, ho, hl, (hOrderSpec _).1, (hOrderSpec _).2]
      simp [μ'])
  have hCD : C.EquivariantBasisChanges (D.map O.subtype) μ' Ψ := by
    refine ⟨hΨ, ?_⟩
    change C.ring.map (Ψ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (D.map (algebraMap O F)).ring
    rw [hDSpec2, hRange]
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hz
      exact ⟨κ ⟨x, hx⟩, hPsiSpec ⟨x, hx⟩⟩
    · intro hz
      obtain ⟨a, rfl⟩ := (AlgHom.mem_range ι).1 hz
      have hxa : Φ a.1 ∈ C.ring := by
        rw [← hCA]
        exact Subalgebra.mem_map.2 ⟨a.1, a.2, rfl⟩
      refine Subalgebra.mem_map.2 ⟨Φ a.1, hxa, ?_⟩
      have hKappa : κ ⟨Φ a.1, hxa⟩ = a := Subtype.ext (by simp [κ])
      rw [AlgEquiv.coe_toAlgHom, ← hPsiSpec ⟨_, hxa⟩, AlgHom.comp_apply, hKappa]
  let chiRestrict : Fin n → B →ₐ[O] O := fun i =>
    { toFun := fun b => ⟨χ i b.1, (hO _).2 ((hPeriod i).1 b.1 b.2)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp)
      commutes' := fun r => Subtype.ext (by
        change χ i (algebraMap O A r) = (r : F)
        rw [IsScalarTower.algebraMap_apply O F A, AlgHom.commutes]
        rfl) }
  choose q hq hqv using fun i => (pointEval2 O g D hDModel).1 ((chiRestrict i).comp (e.symm : D.ring →ₐ[O] B))
  have hValueEq : ∀ i (b : B), ((nonpositiveCoeffPairing (q i) (e b).1 : O) : F) = χ i b.1 := fun i b => by
    rw [← hqv i (e b)]
    simp [chiRestrict]
  have hValueSubtype : ∀ i (a : A), nonpositiveCoeffPairing (O.subtype ∘ q i) (ι a) = χ i a := by
    intro i a
    obtain ⟨c, hc0, -, hc⟩ := hint a
    have hSmulMem2 : c • a ∈ B := (hB _).2 (fun m => by rw [hSmul]; exact hc m)
    have h1 : nonpositiveCoeffPairing (O.subtype ∘ q i) ((e ⟨c • a, hSmulMem2⟩).1.map O.subtype) =
        O.subtype (nonpositiveCoeffPairing (q i) (e ⟨c • a, hSmulMem2⟩).1) :=
      (((pointEval2 O g D hDModel).2 (q i) (hq i)).2.2.2.2.1 F O.subtype).2 _
    have h2 : (e ⟨c • a, hSmulMem2⟩).1.map O.subtype = c • ι a := by
      rw [← hSmul]
      exact he ⟨c • a, hSmulMem2⟩
    rw [h2, value_smul6, Subring.coe_subtype, hValueEq, map_smul, smul_eq_mul] at h1
    exact mul_left_cancel₀ hc0 h1
  refine ⟨O, ⟨D, q⟩, μ', Ψ, hO, ⟨hDModel, hq⟩, ?_, hCD, fun i j => ?_⟩
  · intro L _ _ ρ
    refine ⟨fun _ => ⟨(field_arithmetic_inputs.cells.hModelInput5 g).2 O D hDModel hSmooth L ρ, fun i j hij => ?_⟩,
      fun _ => ⟨(), by simp⟩⟩
    by_contra hNonzero
    obtain ⟨f, hfB, hf1⟩ := (hPeriod i).2 j (fun h => hNonzero h.symm)
    set x := e ⟨f, hfB⟩
    have hu : IsUnit (nonpositiveCoeffPairing (q i) x.1 - nonpositiveCoeffPairing (q j) x.1) := by
      have hd : ((nonpositiveCoeffPairing (q i) x.1 - nonpositiveCoeffPairing (q j) x.1 : O) : F) = χ i f - χ j f := by
        rw [AddSubgroupClass.coe_sub, hValueEq, hValueEq]
      have hChiDiff : χ i f - χ j f ≠ 0 := fun h => by rw [h, map_zero] at hf1; exact zero_ne_one hf1
      refine isUnit_iff_exists_inv.2 ⟨⟨(χ i f - χ j f)⁻¹, (hO _).2 (by rw [map_inv₀, hf1, inv_one])⟩,
        Subtype.ext ?_⟩
      rw [MulMemClass.coe_mul, hd]
      exact mul_inv_cancel₀ hChiDiff
    have hρ : ∀ k, ρ (nonpositiveCoeffPairing (q k) x.1) = nonpositiveCoeffPairing (ρ ∘ q k) (x.1.map ρ) := fun k =>
      ((((pointEval2 O g D hDModel).2 (q k) (hq k)).2.2.2.2.1 L ρ).2 x.1).symm
    have heq : ρ (nonpositiveCoeffPairing (q i) x.1 - nonpositiveCoeffPairing (q j) x.1) = 0 := by
      rw [map_sub, hρ, hρ, sub_eq_zero]
      exact congrArg (fun r => nonpositiveCoeffPairing r (x.1.map ρ)) hij
    exact (hu.map ρ).ne_zero heq
  · have hj : C.f j ∈ C.ring := Algebra.subset_adjoin ⟨j, rfl⟩
    change p i j = nonpositiveCoeffPairing (O.subtype ∘ q i) (Ψ (C.f j))
    rw [← hPsiSpec ⟨_, hj⟩, AlgHom.comp_apply, hValueSubtype, hChiEq8, hκ, ((pointEval2 F g C hC).2 (p i) (hp i)).2.1 j]


end ArithmeticCore.MilnorWood2.StepBounds.Scheme2.MarkedReductionTransfer
