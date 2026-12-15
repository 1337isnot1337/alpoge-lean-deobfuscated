/- Reading edition
Combines Laurent order facts, logarithmic place identities and the product formula with a
description of pluriforms via valuations to assemble a height identity.
-/

import P.Curves.S.SectionHeightDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData



namespace height_identity_proof
open MilnorWood2 CategoryTheory AlgebraicGeometry NumberField
open LaurentSeries (derivative)
open scoped LaurentSeries

section Series
variable {F : Type} [Field F]

theorem derivative_coeff (f : F⸨X⸩) (n : ℤ) :
    (derivative F f).coeff n = ((n + 1 : ℤ) : F) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right,
    zsmul_eq_mul]
  simp

theorem coeff_order_ne_zero {w : F⸨X⸩} (hw : w ≠ 0) : w.coeff w.order ≠ 0 := by
  rw [← HahnSeries.leadingCoeff_eq]
  exact mt HahnSeries.leadingCoeff_eq_zero.1 hw

theorem order_eq_zero_of_coeff {w : F⸨X⸩} (hneg : ∀ n < 0, w.coeff n = 0) (h0 : w.coeff 0 ≠ 0) :
    w.order = 0 := by
  have hw : w ≠ 0 := fun h => h0 (by simp [h])
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_
  by_contra hlt
  exact coeff_order_ne_zero hw (hneg _ (not_le.1 hlt))

theorem coeff_mul_of_order_nonneg_of_order_zero {g w : F⸨X⸩} (hw0 : w.order = 0) (hw : w ≠ 0) (hg : 0 ≤ g.order) :
    (∀ n < 0, (g * w).coeff n = 0) ∧ (g * w).coeff 0 = g.coeff 0 * w.coeff 0 := by
  by_cases hg0 : g = 0
  · subst hg0
    simp
  have hOrderEq21 : (g * w).order = g.order := by rw [HahnSeries.order_mul hg0 hw, hw0, add_zero]
  refine ⟨fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [hOrderEq21]; omega), ?_⟩
  rcases hg.lt_or_eq with hlt | heq
  · rw [HahnSeries.coeff_eq_zero_of_lt_order (x := g) hlt,
      HahnSeries.coeff_eq_zero_of_lt_order (x := g * w) (by rw [hOrderEq21]; exact hlt), zero_mul]
  · have := HahnSeries.coeff_mul_order_add_order g w
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, ← heq, hw0, add_zero] at this
    exact this

theorem order_nonneg_of_mul_unit {g w : F⸨X⸩} (hw0 : w.order = 0) (hw : w ≠ 0)
    (hneg : ∀ n < 0, (g * w).coeff n = 0) (h0 : (g * w).coeff 0 ≠ 0) : 0 ≤ g.order := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at h0
  have hOrderEq21 : (g * w).order = g.order := by rw [HahnSeries.order_mul hg0 hw, hw0, add_zero]
  by_contra hlt
  exact coeff_order_ne_zero (mul_ne_zero hg0 hw) (by rw [hOrderEq21]; exact hneg _ (not_le.1 hlt))

theorem derivative_pow_order_one {f : F⸨X⸩} (hf : f.order = 1) (m : ℕ) :
    (derivative F f ^ m).order = 0 ∧ derivative F f ^ m ≠ 0 ∧
      (derivative F f ^ m).coeff 0 = f.coeff 1 ^ m ∧ f.coeff 1 ≠ 0 := by
  have hfNe : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hc : f.coeff 1 ≠ 0 := by
    have := coeff_order_ne_zero hfNe
    rwa [hf] at this
  have hneg : ∀ n < 0, (derivative F f).coeff n = 0 := fun n hn => by
    rw [derivative_coeff, HahnSeries.coeff_eq_zero_of_lt_order (by rw [hf]; omega), mul_zero]
  have hDerivCoeff : (derivative F f).coeff 0 = f.coeff 1 := by
    rw [derivative_coeff]
    simp
  have hu0 : (derivative F f).order = 0 := order_eq_zero_of_coeff hneg (by rw [hDerivCoeff]; exact hc)
  have hu : derivative F f ≠ 0 := fun h => hc (by rw [← hDerivCoeff, h]; simp)
  refine ⟨by rw [HahnSeries.order_pow, hu0, smul_zero], pow_ne_zero _ hu, ?_, hc⟩
  induction m with
  | zero => simp
  | succ k ih =>
    have hk : 0 ≤ (derivative F f ^ k).order := by rw [HahnSeries.order_pow, hu0, smul_zero]
    rw [pow_succ, (coeff_mul_of_order_nonneg_of_order_zero hu0 hu hk).2, ih, hDerivCoeff, pow_succ]

end Series

section FieldProperties
variable {F : Type} [Field F]

theorem log_infinitePlace_mul_pow (v : InfinitePlace F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) (m : ℕ) :
    Real.log (v (a * c ^ m)) = Real.log (v a) + m * Real.log (v c) := by
  rw [map_mul, map_pow, Real.log_mul (InfinitePlace.pos_iff.2 ha).ne'
    (pow_ne_zero _ (InfinitePlace.pos_iff.2 hc).ne'), Real.log_pow]

variable [NumberField F]

theorem log_finitePlace_mul_pow (v : FinitePlace F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) (m : ℕ) :
    Real.log (v (a * c ^ m)) = Real.log (v a) + m * Real.log (v c) := by
  rw [map_mul, map_pow, Real.log_mul (FinitePlace.pos_iff.2 ha).ne'
    (pow_ne_zero _ (FinitePlace.pos_iff.2 hc).ne'), Real.log_pow]

theorem product_formula_log {c : F} (hc : c ≠ 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) +
      ∑ᶠ v : FinitePlace F, Real.log (v c) = 0 := by
  have h := NumberField.prod_abs_eq_one hc
  have h1 : ∀ w : InfinitePlace F, 0 < w c ^ w.mult :=
    fun w => pow_pos (InfinitePlace.pos_iff.2 hc) _
  have h2 : ∀ w : FinitePlace F, 0 < w c := fun w => FinitePlace.pos_iff.2 hc
  have hA : ∏ w : InfinitePlace F, w c ^ w.mult ≠ 0 := (Finset.prod_pos fun w _ => h1 w).ne'
  have hB : ∏ᶠ w : FinitePlace F, w c ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h
    exact zero_ne_one h
  have := congrArg Real.log h
  rw [Real.log_one, Real.log_mul hA hB, Real.log_prod (fun w _ => (h1 w).ne'),
    Real.log_finprod h2] at this
  simpa [Real.log_pow] using this

theorem finite_support_mul_pow_iff {c : F} (hc : c ≠ 0) (m : ℕ) (a' : FinitePlace F → F) :
    {v : FinitePlace F | v (a' v * c ^ m) ≠ 1}.Finite ↔
      {v : FinitePlace F | v (a' v) ≠ 1}.Finite := by
  have hC : (Function.mulSupport fun v : FinitePlace F => v c).Finite :=
    FinitePlace.hasFiniteMulSupport hc
  constructor
  · intro hf
    refine (hf.union hC).subset fun v hWitness => ?_
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, Function.mem_mulSupport, not_or, not_not] at hn hWitness
    apply hWitness
    rw [← hn.1, map_mul, map_pow, hn.2, one_pow, mul_one]
  · intro hf
    refine (hf.union hC).subset fun v hWitness => ?_
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, Function.mem_mulSupport, not_or, not_not] at hn hWitness
    apply hWitness
    rw [map_mul, map_pow, hn.1, hn.2, one_pow, mul_one]

theorem sum_log_places_mul_pow_eq {c : F} (hc : c ≠ 0) (m : ℕ) (a : InfinitePlace F → F)
    (a' : FinitePlace F → F) (ha : ∀ v, a v ≠ 0) (ha' : ∀ v, a' v ≠ 0)
    (hfin : {v : FinitePlace F | v (a' v) ≠ 1}.Finite) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a v * c ^ m)) +
        ∑ᶠ v : FinitePlace F, Real.log (v (a' v * c ^ m)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a v)) +
        ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) := by
  have hP := product_formula_log hc
  simp only [log_infinitePlace_mul_pow _ (ha _) hc, log_finitePlace_mul_pow _ (ha' _) hc]
  have hs1 : Function.HasFiniteSupport fun v : FinitePlace F => Real.log (v (a' v)) := by
    refine hfin.subset fun v hWitness => ?_
    simp only [Function.mem_support] at hWitness
    simp only [Set.mem_ofPred_eq]
    intro h1
    rw [h1, Real.log_one] at hWitness
    exact hWitness rfl
  have hFinite61 : Function.HasFiniteSupport fun v : FinitePlace F => (m : ℝ) * Real.log (v c) := by
    refine (FinitePlace.hasFiniteMulSupport hc).subset fun v hWitness => ?_
    simp only [Function.mem_support] at hWitness
    simp only [Function.mem_mulSupport]
    intro h1
    rw [h1, Real.log_one, mul_zero] at hWitness
    exact hWitness rfl
  rw [finsum_add_distrib hs1 hFinite61, ← mul_finsum]
  have hI : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v (a v)) + m * Real.log (v c)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a v)) +
        m * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [hI]
  linear_combination (m : ℝ) * hP

end FieldProperties

section SaturatedFiltration
variable {F : Type} [Field F] {C : SmoothCurveData F}

theorem mem_pluriforms_iff (e : C.X ≃ {W : ValuationSubring C.field // Over F W})
    (he : ∀ x, (e x).1.toSubring = localRing2 x) {n : ℕ} (y : Fin n → C.X) (m : ℕ) :
    ∀ ω, ω ∈ C.pluriforms2 (Set.range y) m ↔
      ∀ W ∉ Set.range fun i => (e (y i)).1, Over F W → ω ∈ pluriformsOn2 F m (W : Set C.field) := by
  intro ω
  have hValSubring : ∀ x, (((e x).1 : ValuationSubring C.field) : Set C.field) =
      ((localRing2 x : Subring C.field) : Set C.field) := fun x => by
    rw [← he x]
    rfl
  simp only [pluriforms2, Submodule.mem_iInf]
  constructor
  · intro h W hW hO
    have hx : e.symm ⟨W, hO⟩ ∉ Set.range y := by
      rintro ⟨i, hi⟩
      exact hW ⟨i, by simp only [hi, Equiv.apply_symm_apply]⟩
    have := h _ hx
    rwa [← hValSubring, Equiv.apply_symm_apply] at this
  · intro h x hx
    have hW : (e x).1 ∉ Set.range fun i => (e (y i)).1 := by
      rintro ⟨i, hi⟩
      exact hx ⟨i, e.injective (Subtype.ext hi)⟩
    have := h _ hW (e x).2
    rwa [hValSubring] at this

theorem valuation_lt_one_of_vanishesAt (e : C.X ≃ {W : ValuationSubring C.field // Over F W})
    (he : ∀ x, (e x).1.toSubring = localRing2 x) (x : C.X) {g : C.field}
    (h : VanishesAt2 x g) : (e x).1.valuation g < 1 := by
  obtain ⟨a, ha, rfl⟩ := h
  have hmem : ∀ z : C.field, z ∈ (e x).1 ↔ ∃ b, algebraMap _ C.field b = z := fun z => by
    change z ∈ (e x).1.toSubring ↔ _
    rw [he x]
    rfl
  have mem : algebraMap _ C.field a ∈ (e x).1 := (hmem _).2 ⟨a, rfl⟩
  refine ((e x).1.valuation_lt_one_iff ⟨_, mem⟩).1 ?_
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  obtain ⟨b, hb⟩ := (hmem _).1 ((u⁻¹ : ((e x).1)ˣ) : (e x).1).2
  have ha' := (IsLocalRing.mem_maximalIdeal a).1 ha
  apply ha'
  have hab : a * b = 1 := IsFractionRing.injective _ C.field ?_
  · exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, rfl⟩
  have h1 : (((⟨_, mem⟩ : (e x).1) * ((u⁻¹ : ((e x).1)ˣ) : (e x).1) : (e x).1) : C.field) = 1 := by
    rw [← hu, u.mul_inv]
    rfl
  rw [map_mul, map_one, hb]
  exact h1

end SaturatedFiltration

theorem height_identity (G : ArithmeticPrerequisites) (hMassEq2 : CurveMassEqEmbeddingMass) (hUnitMass2 : UnitMassIffEmbeddingMassLeOne) (hIntegralForm : IntegralFormIffLogarithmic)
    (hPolarForm : PolarFormIffRegularAway) (hCriteria : ExpansionParameterAndValueCriteria) : SectionHeightIffPolarForms := by
  intro F _ _ C x j n m y χ h hx hm hχ
  have : PerfectField F := PerfectField.ofCharZero
  have hWords : IsFunctionField2 F C.field := (G.words' F C).1
  obtain ⟨-, e, hKernelSpec⟩ := G.hKernelInput F C
  have he : ∀ x, (e x).1.toSubring = localRing2 x := fun x => (hKernelSpec x).1
  have hPx := hCriteria F C x j hx
  have hTranscendental : ∀ t : C.field, (j t).order = 1 → Transcendental F t := by
    intro t ht halg
    obtain ⟨c, rfl⟩ := hWords.2 t halg
    rw [AlgHom.commutes] at ht
    apply (derivative_pow_order_one ht 0).2.2.2
    rw [HahnSeries.algebraMap_apply']
    simp
  let P : Fin n → ValuationSubring C.field := fun i => (e (y i).centre2).1
  have hPc : ∀ i, Over F (P i) ∧ ∀ f (c : regularOff2 j), j f = c.1 →
      (P i).valuation (f - algebraMap F C.field (χ i c)) < 1 := fun i =>
    ⟨(e (y i).centre2).2, fun f c hf => valuation_lt_one_of_vanishesAt e he _ (hχ i f c hf)⟩
  have hKey := mem_pluriforms_iff e he (fun i => (y i).centre2) m
  constructor
  · intro hC η θ hη hθ hfin
    obtain ⟨t, ht⟩ := hx.1
    obtain ⟨hw0, hw, hwc, hc⟩ := derivative_pow_order_one (F := F) ht m
    have hTranscendental13 := hTranscendental t ht
    have hPolyMem2 := hPolarForm F C.field hWords j t m ⟨t, ht⟩ hTranscendental13 hm n χ P hPc
    have hFieldAux16 := hUnitMass2 F C.field hWords j t m ⟨t, ht⟩ hTranscendental13 hm
    have hLogBound35 := hIntegralForm F C.field hWords j t m ⟨t, ht⟩ hTranscendental13 hm
    choose s hs1 hFinite61 using fun v => (hPolyMem2 (η v)).1 (hη v).1
    choose s' hEq106 hMem201 using fun v => (hPolyMem2 (θ v)).1 (hθ v).1
    have key : ∀ (g : C.field) (ζ : F⸨X⸩), ζ = j g * derivative F (j t) ^ m →
        (∀ k < 0, ζ.coeff k = 0) → ζ.coeff 0 ≠ 0 →
          0 ≤ (j g).order ∧ ζ.coeff 0 = (j g).coeff 0 * (j t).coeff 1 ^ m ∧ (j g).coeff 0 ≠ 0 := by
      intro g ζ hζ h1 h2
      subst hζ
      have hg := order_nonneg_of_mul_unit hw0 hw h1 h2
      have h3 := (coeff_mul_of_order_nonneg_of_order_zero hw0 hw hg).2
      rw [hwc] at h3
      refine ⟨hg, h3, fun h0 => h2 (by rw [h3, h0, zero_mul])⟩
    have hKeyEta := fun v => key (s v) (η v) (hs1 v) (hη v).1.1 (hη v).2.1
    have hKeyTheta := fun v => key (s' v) (θ v) (hEq106 v) (hθ v).1.1 (hθ v).2.1
    have hFinite : {v : FinitePlace F | v ((j (s' v)).coeff 0) ≠ 1}.Finite := by
      refine (finite_support_mul_pow_iff hc m _).1 ?_
      simpa only [(hKeyTheta _).2.1] using hfin
    have hle := hC t s (fun v => (j (s v)).coeff 0) s' (fun v => (j (s' v)).coeff 0)
      ((hPx.1 t).2 ht)
      (fun v => ⟨⟨(hKey _).2 (hFinite61 v), (hPx.2 _ _).2 ⟨(hKeyEta v).1, rfl⟩, (hKeyEta v).2.2⟩,
        fun σ hσ => by
          rw [hMassEq2]
          exact (hFieldAux16 σ (s v)).1 (by rw [← hs1 v]; exact (hη v).2.2 σ hσ)⟩)
      (fun v => ⟨⟨(hKey _).2 (hMem201 v), (hPx.2 _ _).2 ⟨(hKeyTheta v).1, rfl⟩, (hKeyTheta v).2.2⟩,
        (hLogBound35 v.1 (s' v)).1 (by rw [← hEq106 v]; exact (hθ v).2.2)⟩) hFinite
    simp only [(hKeyEta _).2.1, (hKeyTheta _).2.1]
    rw [sum_log_places_mul_pow_eq hc m _ _ (fun v => (hKeyEta v).2.2) (fun v => (hKeyTheta v).2.2) hFinite]
    exact hle
  · intro hP t s a s' a' ht hs hs' hfin
    have htMem := (hPx.1 t).1 ht
    obtain ⟨hw0, hw, hwc, hc⟩ := derivative_pow_order_one (F := F) htMem m
    have hTranscendental13 := hTranscendental t htMem
    have hPolyMem2 := hPolarForm F C.field hWords j t m ⟨t, htMem⟩ hTranscendental13 hm n χ P hPc
    have hFieldAux16 := hUnitMass2 F C.field hWords j t m ⟨t, htMem⟩ hTranscendental13 hm
    have hLogBound35 := hIntegralForm F C.field hWords j t m ⟨t, htMem⟩ hTranscendental13 hm
    have key : ∀ (g : C.field) (b : F), VanishesAt2 x.centre2 (g - algebraMap F _ b) →
        (j g * derivative F (j t) ^ m).coeff 0 = b * (j t).coeff 1 ^ m := by
      intro g b hWitness
      obtain ⟨h1, h2⟩ := (hPx.2 g b).1 hWitness
      rw [(coeff_mul_of_order_nonneg_of_order_zero hw0 hw h1).2, hwc, h2]
    have hFinite : {v : FinitePlace F |
        v ((j (s' v) * derivative F (j t) ^ m).coeff 0) ≠ 1}.Finite := by
      simp only [key _ _ (hs' _).1.2.1]
      exact (finite_support_mul_pow_iff hc m a').2 hfin
    have hle := hP (fun v => j (s v) * derivative F (j t) ^ m)
      (fun v => j (s' v) * derivative F (j t) ^ m)
      (fun v => ⟨(hPolyMem2 _).2 ⟨s v, rfl, (hKey _).1 (hs v).1.1⟩,
        by rw [key _ _ (hs v).1.2.1]; exact mul_ne_zero (hs v).1.2.2 (pow_ne_zero _ hc),
        fun σ hσ => (hFieldAux16 σ (s v)).2 (by rw [← hMassEq2]; exact (hs v).2 σ hσ)⟩)
      (fun v => ⟨(hPolyMem2 _).2 ⟨s' v, rfl, (hKey _).1 (hs' v).1.1⟩,
        by rw [key _ _ (hs' v).1.2.1]; exact mul_ne_zero (hs' v).1.2.2 (pow_ne_zero _ hc),
        (hLogBound35 v.1 (s' v)).2 (hs' v).2⟩) hFinite
    simp only [key _ _ (hs _).1.2.1, key _ _ (hs' _).1.2.1] at hle
    rwa [sum_log_places_mul_pow_eq hc m a a' (fun v => (hs v).1.2.2) (fun v => (hs' v).1.2.2) hfin] at hle

end height_identity_proof

theorem height_identity_proof : SectionHeightOfPolarExpansion := by
  intro G hMassEq2 _ hUnitMass2 hIntegralForm hPolarForm hCriteria
  exact height_identity_proof.height_identity G hMassEq2 hUnitMass2 hIntegralForm hPolarForm hCriteria

end ArithmeticCore.SmoothCurveData
