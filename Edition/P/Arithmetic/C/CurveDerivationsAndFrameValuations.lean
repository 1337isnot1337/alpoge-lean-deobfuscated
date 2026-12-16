/- Reading edition
Restricts local frames to a smooth curve, constructs a scale for a nonzero derivation, and
relates maximal coordinate valuations through the resulting differential identities.
-/

import P.Arithmetic.S.SpecializationValueWrappers

noncomputable section
namespace ArithmeticCore.Pipeline.Localization5
open CategoryTheory AlgebraicGeometry Module IntermediateField KaehlerDifferential
open SmoothCurveData SmoothCurveData.WeightedCopyFamily SmoothCurveData.MainAssembly

namespace CurveDerivationScales

theorem isMaxValuationRatio_of_decomposition {L : Type} [Field L] {O : ValuationSubring L} {k n₁ n₂ : ℕ} {A α : Fin n₁ → L} {B β : Fin n₂ → L}
    {γ γ' ν : L} (h0 : γ' ≠ 0) (e : O.valuation γ' = O.valuation γ) (hA : ∀ i, A i = γ ^ k * ν * α i)
    (hB : ∀ j, B j = ν * β j) (hα : (∀ i, α i ∈ O) ∧ ∃ i, O.valuation (α i) = 1)
    (hβ : (∀ j, β j ∈ O) ∧ ∃ j, O.valuation (β j) = 1) : IsMaxValuationRatio O k A B γ' := by
  obtain ⟨m, i, hi⟩ := hα
  obtain ⟨m', j, hj⟩ := hβ
  refine ⟨h0, i, j, fun i' => ?_, fun j' => ?_, ?_⟩
  · rw [hA, hA, map_mul _ _ (α i), map_mul _ _ (α i'), hi]
    exact mul_le_mul_right ((O.valuation_le_one_iff _).2 (m i')) _
  · rw [hB, hB, map_mul, map_mul, hj]
    exact mul_le_mul_right ((O.valuation_le_one_iff _).2 (m' j')) _
  · rw [hA, hB, map_mul, map_mul, map_mul, map_pow, hi, hj, e, mul_assoc]

theorem preimage_basic_open_iff_is_unit {Y : Scheme.{0}} [IsIntegral Y] {z : Y} {O : ValuationSubring Y.functionField}
    (hO : O.toSubring = localRing2 z) {f : Y.functionField} : IsUnitAt2 z f ↔ O.valuation f = 1 := by
  have m : ∀ g, g ∈ localRing2 z ↔ O.valuation g ≤ 1 := fun g => by rw [← hO, O.valuation_le_one_iff]; rfl
  rw [IsUnitAt2, m, m, map_inv₀]
  refine ⟨fun h => h.2.1.antisymm ((inv_le_one₀ ((Valuation.pos_iff _).2 h.1)).1 h.2.2), fun h => ⟨?_, h.le, ?_⟩⟩
  · rintro rfl
    simp at h
  · rw [h, inv_one]

variable {Φ : WeilFamily2} {K : Type} [Field K] [CharZero K] (φ : Φ.RelativeHeightBounds K) {z : φ.C.X}
  {O : ValuationSubring φ.C.field} {d : Derivation K φ.C.field φ.C.field}

omit [CharZero K] in
theorem exists_value_mem_of_mem_localRing (hO : O.toSubring = localRing2 z) {f : Φ.K} (hf : f ∈ localRing2 (φ.i z)) :
    ∃ f', HasValueAt φ.q f f' ∧ f' ∈ O ∧ (O.valuation f' = 1 ↔ IsUnitAt2 (φ.i z) f) := by
  obtain ⟨f', h1, h2, h3, -⟩ := (copy_family_assembly.functionExtension φ.C.X Φ.X φ.i).2 z f hf
  exact ⟨f', h1, show f' ∈ O.toSubring from hO ▸ h2, (preimage_basic_open_iff_is_unit hO).symm.trans h3⟩

omit [CharZero K] in
theorem exists_integral_frame_values (hO : O.toSubring = localRing2 z) {n : ℕ} {s : Fin n → Φ.K} {u : Φ.K}
    (h : IsFrame2 (φ.i z) s u) : ∃ α : Fin n → φ.C.field, (∀ i, HasValueAt φ.q (u * s i) (α i)) ∧ (∀ i, α i ∈ O) ∧
      ∃ i, O.valuation (α i) = 1 := by
  choose α h1 h2 h3 using fun i => exists_value_mem_of_mem_localRing φ hO (h.1 i)
  obtain ⟨i, hi⟩ := h.2
  exact ⟨α, h1, h2, i, (h3 i).2 hi⟩

def AdmissibleParams (d : Derivation K φ.C.field φ.C.field) (l : φ.C.field) : Prop := l ≠ 0 ∧
  (∀ f e f' e', Φ.HasDifferentialCoefficient (Φ.c (pointImage φ.q)) f e → HasValueAt φ.q f f' → HasValueAt φ.q e e' → d f' = e' * l) ∧ ∀ z : φ.C.X, ∃ κ ≠ 0,
    HasValueAt φ.q (Φ.c (φ.i z) / Φ.c (pointImage φ.q)) κ ∧ (∀ f ∈ localRing2 z, ∃ e ∈ localRing2 z, d f = e * (κ * l)) ∧
      ∃ f ∈ localRing2 z, ∃ e, IsUnitAt2 z e ∧ d f = e * (κ * l)

theorem exists_derivative_scale (hd : d ≠ 0) : ∃ l, AdmissibleParams φ d l := by
  obtain ⟨ϑ, hGenerator⟩ := copy_family_assembly.pointwiseBoundedRepresentation2 _ K φ
  have key : ∀ f e : φ.C.field, D K φ.C.field f = e • ϑ → d f = e * d.liftKaehlerDifferential ϑ := fun f e h => by
    rw [← d.liftKaehlerDifferential_comp_D, h, map_smul, smul_eq_mul]
  refine ⟨d.liftKaehlerDifferential ϑ, fun hDZero => hd ?_, fun f e f' e' h1 h2 h3 => key _ _ (hGenerator.2 f e f' e' h1 h2 h3),
    fun z => ?_⟩
  · obtain ⟨-, e, he⟩ := copy_family_assembly.hKernelInput K φ.C
    obtain ⟨z, hz⟩ := e.surjective ⟨⊤, fun _ => trivial⟩
    obtain ⟨κ, -, -, h, -⟩ := copy_family_assembly.representationData _ K φ ϑ hGenerator z
    ext f
    obtain ⟨e', -, h'⟩ := h f (by rw [← (he z).1, hz]; trivial)
    rw [key _ _ h', hDZero, mul_zero, Derivation.zero_apply]
  · obtain ⟨κ, hKappaNeZero4, hκ, h, f, hf, e, he, h'⟩ := copy_family_assembly.representationData _ K φ ϑ hGenerator z
    refine ⟨κ, hKappaNeZero4, hκ, fun g hg => ?_, f, hf, e, he, by rw [key _ _ h', mul_assoc]⟩
    obtain ⟨e', m, h''⟩ := h g hg
    exact ⟨e', m, by rw [key _ _ h'', mul_assoc]⟩

omit [CharZero K] in
theorem genericPoint_not_mem_range (h : φ.i z ∉ Set.range Φ.z) : pointImage φ.q ∉ Set.range Φ.z := fun m => by
  rw [(copy_family_assembly.functionExtension φ.C.X Φ.X φ.i).1] at m
  exact h (((genericPoint_specializes z).map φ.i.continuous).mem_closed Φ.z.isClosedEmbedding.isClosed_range m)

omit [CharZero K] in
theorem base_field_compatibility (x : φ.C.RationalPoint2) : φ.q ≫ Φ.π = spec (algebraMap K φ.C.field) ≫ (x.1 ≫ φ.i) ≫ Φ.π := by
  rw [Category.assoc, Category.assoc, φ.isPullback.w, ← Category.assoc, ← Category.assoc x.1, x.2, Category.id_comp,
    (copy_family_assembly.curvePointPair K φ.C).1]

omit [CharZero K] in
theorem scaled_derivative_pow_identity {l f₀ : φ.C.field} (hl : AdmissibleParams φ d l) (h₀ : HasValueAt φ.q (Φ.f (pointImage φ.q)) f₀) (n₀ : f₀ ≠ 0)
    {u₀ u f g s r : Φ.K} {α β f' a b : φ.C.field} (hα : HasValueAt φ.q (u₀ * s) α)
    (hβ : HasValueAt φ.q (u₀ * Φ.chartRatio (pointImage φ.q) ^ Φ.k * r) β) (hg : D (Base Φ.π) Φ.K f = g • Φ.θ) (hf : HasValueAt φ.q f f')
    (ha : HasValueAt φ.q (u * s) a) (hb : HasValueAt φ.q (u * g ^ Φ.k * r) b) : (l / f₀) ^ Φ.k * α * b = d f' ^ Φ.k * a * β := by
  obtain ⟨e, m, he⟩ := (copy_family_assembly.almostSuperadditive _ (pointImage φ.q)).2.2.2 f (mem_hom_iff_intertwines hf)
  obtain ⟨e', hCoeffEq⟩ := ex m
  obtain rfl : g = e * Φ.c (pointImage φ.q) := smul_left_injective Φ.K Φ.ne (hg.symm.trans he)
  have n := ((ne_zero_iff_isUnitAt2 h₀).1 n₀).1
  have key := unique2 (mul hα hb) (mul (pow (mul hCoeffEq h₀) Φ.k) (mul ha hβ)) (by
    simp only [PointedFamily2.chartRatio, mul_pow, div_pow]
    field_simp)
  rw [hl.2.1 f e f' e' he hf hCoeffEq, mul_assoc, key]
  simp only [mul_pow, div_pow]
  field_simp

omit [CharZero K] in
theorem size (hO : O.toSubring = localRing2 z) {l f₀ κ a γ : φ.C.field} (h₀ : HasValueAt φ.q (Φ.f (pointImage φ.q)) f₀)
    (n₀ : f₀ ≠ 0) (hκ : HasValueAt φ.q (Φ.c (φ.i z) / Φ.c (pointImage φ.q)) κ) (hKappaNeZero4 : κ ≠ 0) (ha : HasValueAt φ.q (Φ.f (φ.i z)) a)
    (a0 : a ≠ 0) {u₀ : Φ.K} {α₀ : Fin Φ.ν → φ.C.field} {β₀ : Fin Φ.ν' → φ.C.field}
    (hα₀ : ∀ i, HasValueAt φ.q (u₀ * Φ.s i) (α₀ i)) {i₀ : Fin Φ.ν} (hi₀ : α₀ i₀ ≠ 0)
    (hβ₀ : ∀ j, HasValueAt φ.q (u₀ * Φ.chartRatio (pointImage φ.q) ^ Φ.k * Φ.r j) (β₀ j)) (hGammaNeZero2 : γ ≠ 0)
    (hγ : O.valuation γ = O.valuation (κ * l / a)) : IsMaxValuationRatio O Φ.k (fun i => (l / f₀) ^ Φ.k * α₀ i) β₀ γ := by
  obtain ⟨u, hs, hr⟩ := Φ.presentation (φ.i z)
  obtain ⟨α, hα, mα⟩ := exists_integral_frame_values φ hO hs
  obtain ⟨β, hβ, hBetaSpec⟩ := exists_integral_frame_values φ hO hr
  have e₁ : ∀ i, α i * α₀ i₀ = α i₀ * α₀ i := fun i => unique2 (mul (hα i) (hα₀ i₀)) (mul (hα i₀) (hα₀ i)) (by ring)
  have n₁ := ((ne_zero_iff_isUnitAt2 h₀).1 n₀).1
  have n₂ := ((ne_zero_iff_isUnitAt2 ha).1 a0).1
  have n₃ := (copy_family_assembly.almostSuperadditive Φ.toNodalFamily2 (pointImage φ.q)).1
  have e₂ : ∀ j, β j * α₀ i₀ * a ^ Φ.k = α i₀ * β₀ j * (κ * f₀) ^ Φ.k := fun j =>
    unique2 (mul (mul (hβ j) (hα₀ i₀)) (pow ha _)) (mul (mul (hα i₀) (hβ₀ j)) (pow (mul hκ h₀) _)) (by
      simp only [PointedFamily2.chartRatio, mul_pow, div_pow]
      field_simp)
  have n₄ : α i₀ ≠ 0 := fun e => by
    obtain ⟨i, hi⟩ := mα.2
    have := e₁ i
    rw [e, zero_mul, mul_eq_zero, or_iff_left hi₀] at this
    simp [this] at hi
  refine isMaxValuationRatio_of_decomposition (ν := α₀ i₀ * a ^ Φ.k / (α i₀ * (κ * f₀) ^ Φ.k)) hGammaNeZero2 hγ (fun i => ?_) (fun j => ?_) mα hBetaSpec
  · rw [eq_div_of_mul_eq hi₀ (e₁ i)]
    simp only [mul_pow, div_pow]
    field_simp
  · rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero n₄ (pow_ne_zero _ (mul_ne_zero hKappaNeZero4 n₀)))]
    linear_combination (e₂ j).symm

theorem equation2 (Φ : WeilFamily2) (y : Φ.X) : ∃ g : Φ.K, IsUnitAt2 y (g / Φ.f y) ∧
    (IsUnitAt2 y g ∨ ∃ e e', Φ.HasDifferentialCoefficient (Φ.c y) g (e * e') ∧ IsUnitAt2 y e ∧ IsUnitAt2 y e') := by
  have E := pointed_family_equation_compatibility copy_family_assembly
  obtain ⟨ν, U, P, a, hU, h⟩ := local_unit_cover_holds copy_family_assembly E (unramified_local_equations copy_family_assembly (derivation_nonvanishing copy_family_assembly) E)
    Φ.toPointedFamily2
  obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 (show y ∈ ⨆ j, U j from hU ▸ trivial)
  obtain ⟨-, le, h1, h2⟩ := h j
  refine ⟨_, h1 y hj, h2.imp (fun h => h y hj) fun h => ⟨_, _, ?_, h y hj, (P j).unit y (le hj)⟩⟩
  have := (P j).slope (a j)
  rw [NodalFamily2.HasDifferentialCoefficient] at this ⊢
  rw [this, mul_assoc, div_mul_cancel₀ _ (copy_family_assembly.almostSuperadditive Φ.toNodalFamily2 y).1]

end CurveDerivationScales
open CurveDerivationScales

theorem curve_comparison_of_derivation_scale (_h : HypWithInvariantPair) : CurveSystemExistence := by
  intro Φ K _ _ φ x d hd hx
  obtain ⟨l, hl⟩ := exists_derivative_scale φ hd
  obtain ⟨co, -, E⟩ := pointed_family_equation_compatibility copy_family_assembly Φ.toPointedFamily2
  have gen := (copy_family_assembly.functionExtension φ.C.X Φ.X φ.i).1
  obtain ⟨f₀, h₀⟩ := ex (q := φ.q) (E _).1
  have n₀ := (ne_zero_iff_isUnitAt2 h₀).2 ((E _).2.2 (genericPoint_not_mem_range φ hx))
  obtain ⟨u₀, hs, hr⟩ := Φ.presentation (pointImage φ.q)
  obtain ⟨α₀, hα₀, i₀, hi₀⟩ := exists_values_of_isFrame hs
  obtain ⟨β₀, hβ₀, j₀, hIndexSpec⟩ := exists_values_of_isFrame hr
  refine ⟨⟨φ.q, x.1 ≫ φ.i, fun i => (l / f₀) ^ Φ.k * α₀ i, β₀, base_field_compatibility φ x, gen ▸ (copy_family_assembly.pointRepresentation _ K φ).1 _, genericPoint_not_mem_range φ hx,
    Function.ne_iff.2 ⟨i₀, mul_ne_zero (pow_ne_zero _ (div_ne_zero hl.1 n₀)) hi₀⟩, Function.ne_iff.2 ⟨j₀, hIndexSpec⟩,
    fun u f g f' a b i j => scaled_derivative_pow_identity φ hl h₀ n₀ (hα₀ i) (hβ₀ j)⟩, rfl, fun z O hO => ?_⟩
  have hMemLocal : ∀ f, f ∈ localRing2 z ↔ f ∈ O := fun f => by rw [← hO]; rfl
  obtain ⟨κ, hKappaNeZero4, hκ, h₁, f, hf, e, he, h₂⟩ := hl.2.2 z
  obtain ⟨a, ha, hAProp, hASpec⟩ := exists_value_mem_of_mem_localRing φ hO (E (φ.i z)).1
  have sp : pointImage φ.q ⤳ φ.i z := gen ▸ (genericPoint_specializes z).map φ.i.continuous
  have hUnitQuot : IsUnitAt2 (pointImage φ.q) (Φ.f (φ.i z) / Φ.f (pointImage φ.q)) := ((co (φ.i z)).filter_mono sp).self_of_nhds
  have a0 : a ≠ 0 := left_ne_zero_of_mul ((ne_zero_iff_isUnitAt2 (mul ha (inv2 h₀ n₀))).2 (div_eq_mul_inv (G := Φ.K) _ _ ▸ hUnitQuot))
  obtain ⟨g, hg, hg'⟩ := equation2 Φ (φ.i z)
  obtain ⟨w, hw, hWProp, reflectionPair⟩ := exists_value_mem_of_mem_localRing φ hO hg.2.1
  have hValOne := reflectionPair.2 hg
  have hWNeZero : w ≠ 0 := fun e => by simp [e] at hValOne
  have eg : g / Φ.f (φ.i z) * Φ.f (φ.i z) = g := div_mul_cancel₀ _ ((ne_zero_iff_isUnitAt2 ha).1 a0).1
  have hMulMem : HasValueAt φ.q g (w * a) := eg ▸ mul hw ha
  have hValMulEq : O.valuation (w * a) = O.valuation a := by rw [map_mul, hValOne, one_mul]
  refine ⟨κ * l, w * a, mul_mem hWProp hAProp, size φ hO h₀ n₀ hκ hKappaNeZero4 ha a0 hα₀ hi₀ hβ₀
    (div_ne_zero (mul_ne_zero hKappaNeZero4 hl.1) (mul_ne_zero hWNeZero a0)) (by rw [map_div₀, map_div₀, hValMulEq]), fun f hf => ?_,
    ⟨f, (hMemLocal f).1 hf, by rw [h₂, map_mul, (preimage_basic_open_iff_is_unit hO).1 he, one_mul]⟩, fun lt => ?_, ?_⟩
  · obtain ⟨e, m, h⟩ := h₁ f ((hMemLocal f).2 hf)
    rw [h, map_mul]
    exact mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ((hMemLocal e).1 m))
  · rcases hg' with u | ⟨e₁, e₂, s, u₁, uTwo2⟩
    · obtain ⟨g', v, -, hVSpec⟩ := exists_value_mem_of_mem_localRing φ hO u.2.1
      exact absurd (unique2 hMulMem v rfl ▸ hVSpec.2 u) lt.ne
    · obtain ⟨ε₁, v₁, -, x₁⟩ := exists_value_mem_of_mem_localRing φ hO u₁.2.1
      obtain ⟨ε₂, v₂, -, x₂⟩ := exists_value_mem_of_mem_localRing φ hO uTwo2.2.1
      rw [hl.2.1 g _ _ _ ?_ hMulMem (mul (mul v₁ v₂) hκ), mul_assoc, map_mul, map_mul, x₁.2 u₁, x₂.2 uTwo2, one_mul, one_mul]
      rw [NodalFamily2.HasDifferentialCoefficient] at s ⊢
      rw [s, mul_assoc (e₁ * e₂), div_mul_cancel₀ _ (copy_family_assembly.almostSuperadditive Φ.toNodalFamily2 _).1]
  · rw [hValMulEq, ((O.valuation_le_one_iff _).2 hAProp).lt_iff_ne, Ne, hASpec, (E _).2, not_not]

end ArithmeticCore.Pipeline.Localization5
