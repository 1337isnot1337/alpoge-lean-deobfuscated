/- Reading edition
Combines logarithmic dimension monotonicity, leading coefficient normalization at places
and a cubic valuation inequality to prove the degree balance statement.
-/

import P.SurfaceInequalities.L.LocalDropAssemblyStatements
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open Module ValuedFunctionFields
open scoped NNReal Classical

namespace PlaceHeightMomentMinorant

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem dim_antitone {x y : ℝ≥0} (hx : 0 < x) (h : x ≤ y) : size2 y ≤ size2 x := by
  unfold size2
  exact neg_le_neg (Real.log_le_log (by exact_mod_cast hx) (by exact_mod_cast h))

theorem neglog_sup_eq_min {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : size2 (x ⊔ y) = min (size2 x) (size2 y) := by
  rcases le_total x y with hxy | hxy
  · rw [sup_eq_right.2 hxy, min_eq_right (dim_antitone hx hxy)]
  · rw [sup_eq_left.2 hxy, min_eq_left (dim_antitone hy hxy)]

theorem valuation_pos_of_ne_zero6 (b : Valuation Ω ℝ≥0) {a : Ω} (ha : a ≠ 0) : 0 < b a :=
  pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ha)

theorem finiteDegreeSteps_dim_sup (hMean3 : MeanValueAxioms L t) (A : Finset Ω) (hA : ∀ a ∈ A, a ≠ 0) :
    IsAdmissiblePlaceFunction fun b : NormalizedPlace L t => size2 (A.sup b.1) := by
  rcases A.eq_empty_or_nonempty with rfl | hNonzero
  · have := (hMean3.product 1 one_ne_zero).1
    simpa [size2] using this
  induction hNonzero using Finset.Nonempty.cons_induction with
  | singleton a => simpa using (hMean3.product a (hA a (by simp))).1
  | cons a s ha hs ih =>
    have ih' := ih (fun x hx => hA x (by simp [hx]))
    have ha0 : a ≠ 0 := hA a (by simp)
    have e : (fun b : NormalizedPlace L t => size2 ((Finset.cons a s ha).sup b.1)) =
        fun b => min (size2 (b.1 a)) (size2 (s.sup b.1)) := by
      funext b
      rw [Finset.sup_cons]
      obtain ⟨x, hx⟩ := hs
      exact neglog_sup_eq_min (valuation_pos_of_ne_zero6 b.1 ha0)
        (lt_of_lt_of_le (valuation_pos_of_ne_zero6 b.1 (hA x (by simp [hx]))) (Finset.le_sup (f := b.1) hx))
    rw [e]
    exact hMean3.map₂ min _ _ (by simp) (hMean3.product a ha0).1 ih'

theorem coordinateDependence_eq_sup {ι : Type} [Fintype ι] (s : ι → F) (P : Place5 Ω F) (b : Valuation Ω ℝ≥0) :
    localizationAt s P b = ((Finset.univ.image fun i => P.val (s i / P.uniformizer5 ^ low s P)).filter (· ≠ 0)).sup b := by
  unfold localizationAt
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    by_cases h0 : P.val (s i / P.uniformizer5 ^ low s P) = 0
    · simp [h0]
    · exact Finset.le_sup (f := b) (by simp [h0])
  · refine Finset.sup_le fun x hx => ?_
    obtain ⟨hx, -⟩ := Finset.mem_filter.1 hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.le_sup (f := fun i => b (P.val (s i / P.uniformizer5 ^ low s P))) (Finset.mem_univ i)

theorem finiteDegreeSteps_dim_coordinate (hMean3 : MeanValueAxioms L t) {ι : Type} [Fintype ι] (s : ι → F) (P : Place5 Ω F) :
    IsAdmissiblePlaceFunction fun b : NormalizedPlace L t => size2 (localizationAt s P b.1) := by
  have e : (fun b : NormalizedPlace L t => size2 (localizationAt s P b.1)) = fun b : NormalizedPlace L t =>
      size2 (((Finset.univ.image fun i => P.val (s i / P.uniformizer5 ^ low s P)).filter (· ≠ 0)).sup b.1) :=
    funext fun b => by rw [coordinateDependence_eq_sup]
  rw [e]
  exact finiteDegreeSteps_dim_sup hMean3 _ fun a ha => (Finset.mem_filter.1 ha).2


section Local

variable [IsCurveFunctionField Ω F] (hC : FunctionFieldInputs) {y : Place5 Ω F} {b : Valuation Ω ℝ≥0} {V : ValuationSubring F}

include hC

theorem integral_mul2 {a a' : F} (ha : y.OrderAtLeast3 0 a) (ha' : y.OrderAtLeast3 0 a') : y.OrderAtLeast3 0 (a * a') := by
  simpa using y.bounded_mul67 hC.existence3 ha ha'

theorem integral_pow2 {a : F} (ha : y.OrderAtLeast3 0 a) (m : ℕ) : y.OrderAtLeast3 0 (a ^ m) := by
  induction m with
  | zero => simpa using y.ordGe_zero_algebraMap hC.valZero 1
  | succ m ih => rw [pow_succ]; exact integral_mul2 hC ih ha

theorem val_pow2 {a : F} (ha : y.OrderAtLeast3 0 a) (m : ℕ) : y.val (a ^ m) = y.val a ^ m := by
  induction m with
  | zero => simpa using y.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul 1
  | succ m ih =>
    rw [pow_succ, y.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul (integral_pow2 hC ha m) ha, ih, pow_succ]

theorem val_ne_zero_of_order_zero3 {u : F} (hu : u ≠ 0) (h : y.order3 u = 0) : y.val u ≠ 0 := by
  intro h0
  have := y.sub_val_upperTail hC.valMul (show y.OrderAtLeast3 0 u from (y.upperTail_iff_of_ne_zero hu).2 h.ge)
  rw [h0, map_zero, sub_zero, y.upperTail_iff_of_ne_zero hu, h] at this
  omega

theorem normalize_unit_props {a : F} (ha : a ≠ 0) :
    a / y.uniformizer5 ^ y.order3 a ≠ 0 ∧ y.order3 (a / y.uniformizer5 ^ y.order3 a) = 0 ∧ y.OrderAtLeast3 0 (a / y.uniformizer5 ^ y.order3 a) := by
  have hπ := y.uniformizer_ne_zero4 hC.valNeZero
  have hNonzero : a / y.uniformizer5 ^ y.order3 a ≠ 0 := div_ne_zero ha (zpow_ne_zero _ hπ)
  have ho : y.order3 (a / y.uniformizer5 ^ y.order3 a) = 0 := by
    rw [y.order_div9 hC.existence3 ha (zpow_ne_zero _ hπ), y.order_zpow2 hC.existence3 hπ, y.order_uniformizer hC.valNeZero]
    ring
  exact ⟨hNonzero, ho, (y.upperTail_iff_of_ne_zero hNonzero).2 ho.ge⟩

variable (hV : ∀ f, f ∈ V ↔ y.OrderAtLeast3 0 f ∧ b (y.val f) ≤ 1)

include hV

theorem low_eq_order_of_max {ι : Type} [Fintype ι] (s : ι → F) (i₀ : ι) (h₀ : s i₀ ≠ 0) (hmax : ∀ i, s i / s i₀ ∈ V) :
    low s y = y.order3 (s i₀) ∧ localizationAt s y b = b (y.val (s i₀ / y.uniformizer5 ^ y.order3 (s i₀))) := by
  have hLowEq : low s y = y.order3 (s i₀) := by
    apply IsLeast.csInf_eq
    refine ⟨⟨i₀, h₀, rfl⟩, ?_⟩
    rintro m ⟨i, hi, rfl⟩
    have h1 := ((hV _).1 (hmax i)).1
    rw [y.upperTail_iff_of_ne_zero (div_ne_zero hi h₀), y.order_div9 hC.existence3 hi h₀] at h1
    linarith
  refine ⟨hLowEq, ?_⟩
  have hu := (normalize_unit_props (y := y) hC h₀).2.2
  unfold localizationAt
  rw [hLowEq]
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    have e : s i / y.uniformizer5 ^ y.order3 (s i₀) = s i / s i₀ * (s i₀ / y.uniformizer5 ^ y.order3 (s i₀)) := by
      rw [div_mul_div_cancel₀ h₀]
    rw [e, y.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul ((hV _).1 (hmax i)).1 hu, map_mul]
    exact mul_le_of_le_one_left' ((hV _).1 (hmax i)).2
  · exact Finset.le_sup (f := fun i => b (y.val (s i / y.uniformizer5 ^ y.order3 (s i₀)))) (Finset.mem_univ i₀)

theorem leading_coefficient_cubic_bound {a₁ a₂ a₃ : F} {c T : Ω} (m : ℕ) (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0) (h₃ : a₃ ≠ 0) (hT : T ≠ 0)
    (hValEq : 3 * y.order3 a₃ = 3 * y.order3 a₁ + y.order3 a₂)
    (hle : (V.valuation (algebraMap Ω F c) * V.valuation a₁) ^ 3 * V.valuation a₂ ≤
      V.valuation a₃ ^ 3 * V.valuation (algebraMap Ω F T) ^ m) :
    b c ^ 3 * b (y.val (a₁ / y.uniformizer5 ^ y.order3 a₁)) ^ 3 * b (y.val (a₂ / y.uniformizer5 ^ y.order3 a₂)) ≤
      b (y.val (a₃ / y.uniformizer5 ^ y.order3 a₃)) ^ 3 * b T ^ m := by
  have hπ := y.uniformizer_ne_zero4 hC.valNeZero
  obtain ⟨hu₁, -, hg₁⟩ := normalize_unit_props (y := y) hC h₁
  obtain ⟨hu₂, -, hg₂⟩ := normalize_unit_props (y := y) hC h₂
  obtain ⟨hu₃, -, hg₃⟩ := normalize_unit_props (y := y) hC h₃
  set u₁ := a₁ / y.uniformizer5 ^ y.order3 a₁
  set normalizedSecond := a₂ / y.uniformizer5 ^ y.order3 a₂
  set u₃ := a₃ / y.uniformizer5 ^ y.order3 a₃
  have hTNeZero : algebraMap Ω F T ≠ 0 := by simpa using hT
  have hden : a₃ ^ 3 * algebraMap Ω F T ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ h₃) (pow_ne_zero _ hTNeZero)
  have hR : algebraMap Ω F c ^ 3 * a₁ ^ 3 * a₂ / (a₃ ^ 3 * algebraMap Ω F T ^ m) ∈ V := by
    rw [← valuation_le_iff_div_mem5 V hden]
    simpa [map_mul, map_pow, mul_pow] using hle
  obtain ⟨hRMem, hRb⟩ := (hV _).1 hR
  have hPowEq : (y.uniformizer5 ^ y.order3 a₁) ^ 3 * y.uniformizer5 ^ y.order3 a₂ = (y.uniformizer5 ^ y.order3 a₃) ^ 3 := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add₀ hπ]
    congr 1
    push_cast
    linarith
  have e₁ : a₁ = u₁ * y.uniformizer5 ^ y.order3 a₁ := by simp [u₁, div_mul_cancel₀ _ (zpow_ne_zero _ hπ)]
  have e₂ : a₂ = normalizedSecond * y.uniformizer5 ^ y.order3 a₂ := by simp [normalizedSecond, div_mul_cancel₀ _ (zpow_ne_zero _ hπ)]
  have e₃ : a₃ = u₃ * y.uniformizer5 ^ y.order3 a₃ := by simp [u₃, div_mul_cancel₀ _ (zpow_ne_zero _ hπ)]
  have hScaledEq : algebraMap Ω F c ^ 3 * a₁ ^ 3 * a₂ / (a₃ ^ 3 * algebraMap Ω F T ^ m) *
      (u₃ ^ 3 * algebraMap Ω F T ^ m) = algebraMap Ω F c ^ 3 * u₁ ^ 3 * normalizedSecond := by
    rw [div_mul_eq_mul_div, div_eq_iff hden]
    rw [e₁, e₂, e₃]
    linear_combination (algebraMap Ω F c ^ 3 * u₁ ^ 3 * normalizedSecond * u₃ ^ 3 * algebraMap Ω F T ^ m) * hPowEq
  have hvm : ∀ {f f' : F}, y.OrderAtLeast3 0 f → y.OrderAtLeast3 0 f' → y.val (f * f') = y.val f * y.val f' :=
    fun hf hf' => y.val_mul50 hC.existence3 hC.dualSpan hC.valZero hC.valMul hf hf'
  have hvc : ∀ z : Ω, y.val (algebraMap Ω F z) = z := y.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul
  have hConstTail : ∀ z : Ω, y.OrderAtLeast3 0 (algebraMap Ω F z) := fun z => y.ordGe_zero_algebraMap hC.valZero z
  have hWitness := congrArg (fun f => b (y.val f)) hScaledEq
  rw [hvm hRMem (integral_mul2 hC (integral_pow2 hC hg₃ 3) (integral_pow2 hC (hConstTail T) m)),
    hvm (integral_pow2 hC hg₃ 3) (integral_pow2 hC (hConstTail T) m), val_pow2 hC hg₃, val_pow2 hC (hConstTail T), hvc,
    hvm (integral_mul2 hC (integral_pow2 hC (hConstTail c) 3) (integral_pow2 hC hg₁ 3)) hg₂,
    hvm (integral_pow2 hC (hConstTail c) 3) (integral_pow2 hC hg₁ 3), val_pow2 hC (hConstTail c), val_pow2 hC hg₁, hvc] at hWitness
  simp only [map_mul, map_pow] at hWitness
  rw [← hWitness]
  exact mul_le_of_le_one_left' hRb

end Local

theorem dim_cubic_inequality {c x₁ x₂ x₃ T : ℝ≥0} (m : ℕ) (hc : 0 < c) (h₁ : 0 < x₁) (h₂ : 0 < x₂) (h₃ : 0 < x₃)
    (hT : 0 < T) (h : c ^ 3 * x₁ ^ 3 * x₂ ≤ x₃ ^ 3 * T ^ m) :
    size2 x₃ - size2 x₁ - size2 x₂ / 3 + m * size2 T / 3 ≤ size2 c := by
  have hc' : (0 : ℝ) < c := hc
  have h₁' : (0 : ℝ) < x₁ := h₁
  have h₂' : (0 : ℝ) < x₂ := h₂
  have h₃' : (0 : ℝ) < x₃ := h₃
  have hT' : (0 : ℝ) < T := hT
  have hl := Real.log_le_log (by positivity) (show ((c ^ 3 * x₁ ^ 3 * x₂ : ℝ≥0) : ℝ) ≤ (x₃ ^ 3 * T ^ m : ℝ≥0) by
    exact_mod_cast h)
  push_cast at hl
  rw [Real.log_mul (by positivity) h₂'.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hl
  unfold size2
  push_cast at hl
  linarith

theorem exists_max_valuation_index2 {ι : Type} (V : ValuationSubring F) (A : Finset ι) (f : ι → F) (hNonzero : ∃ i ∈ A, f i ≠ 0) :
    ∃ i ∈ A, f i ≠ 0 ∧ A.sup (fun j => V.valuation (f j)) = V.valuation (f i) ∧ ∀ j ∈ A, f j / f i ∈ V := by
  obtain ⟨i₁, hi₁, hf₁⟩ := hNonzero
  obtain ⟨i, hi, hmax⟩ := A.exists_max_image (fun j => V.valuation (f j)) ⟨i₁, hi₁⟩
  have h0 : f i ≠ 0 := by
    intro h0
    have := hmax i₁ hi₁
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact hf₁ this
  exact ⟨i, hi, h0, le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun j => V.valuation (f j)) hi),
    fun j hj => (valuation_le_iff_div_mem5 V h0).1 (hmax j hj)⟩

theorem sup_valuation_eq_of_max [IsCurveFunctionField Ω F] (hC : FunctionFieldInputs) {y : Place5 Ω F} {b : Valuation Ω ℝ≥0} {V : ValuationSubring F}
    (hV : ∀ f, f ∈ V ↔ y.OrderAtLeast3 0 f ∧ b (y.val f) ≤ 1) {ι : Type} (A : Finset ι) (f : ι → F) {i : ι} (hi : i ∈ A)
    (h0 : f i ≠ 0) (negativeWeightDivisor : ∀ j ∈ A, f j / f i ∈ V) :
    A.sup (fun j => y.R.valuation (f j)) = y.R.valuation (f i) :=
  le_antisymm (Finset.sup_le fun j hj => (valuation_le_iff_div_mem5 y.R h0).2 ((hC.hMemIff Ω F y _).2 ((hV _).1 (negativeWeightDivisor j hj)).1))
    (Finset.le_sup (f := fun j => y.R.valuation (f j)) hi)

end PlaceHeightMomentMinorant

open PlaceHeightMomentMinorant in
theorem degree_balance_holds : degreeBalanceReduction := by
  intro k hBase hEvalBound L Ω F _ _ _ _ _ _ t h hg ρ r E η ξ hE n d hd y
  have hC := k.saturated_of_lift_base
  have hMean3 := k.hMoment3 h
  obtain ⟨⟨hLowerBound, -⟩, hUpperBound2⟩ := hEvalBound L Ω F t h hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := hUpperBound2 n d hd
  obtain ⟨hBaseData, hBaseSpec, -⟩ := hBase.baseData15 L Ω t h
  let φs : NormalizedPlace L t → ℝ := fun b => size2 (localizationAt (fun i : d => i.1.s) y b.1)
  let phiG : NormalizedPlace L t → ℝ := fun b => size2 (localizationAt (fun i : d => i.1.g.2) y b.1)
  let phiE : NormalizedPlace L t → ℝ := fun b => size2 (localizationAt (fun q : E.l => q.1) y b.1)
  let phiT : NormalizedPlace L t → ℝ := fun b => size2 (max 1 (b.1 t))
  have hs : IsAdmissiblePlaceFunction φs := finiteDegreeSteps_dim_coordinate hMean3 _ y
  have hgs : IsAdmissiblePlaceFunction phiG := finiteDegreeSteps_dim_coordinate hMean3 _ y
  have hls : IsAdmissiblePlaceFunction phiE := finiteDegreeSteps_dim_coordinate hMean3 _ y
  have hTs : IsAdmissiblePlaceFunction phiT := hBaseData
  have hTm : mean2 phiT = -1 := hBaseSpec
  have hAdd4 : ∀ {φ ψ : NormalizedPlace L t → ℝ}, IsAdmissiblePlaceFunction φ → IsAdmissiblePlaceFunction ψ → IsAdmissiblePlaceFunction (φ + ψ) :=
    fun hφ hψ => hMean3.map₂ (· + ·) _ _ (by simp) hφ hψ
  have hSmul5 : ∀ (a : ℝ) {φ : NormalizedPlace L t → ℝ}, IsAdmissiblePlaceFunction φ → IsAdmissiblePlaceFunction (a • φ) :=
    fun a φ hφ => hMean3.map₂ (fun x _ => a * x) φ φ (by simp) hφ hφ
  have h1 := hSmul5 (-1) hs
  have h2 := hSmul5 (-(1 / 3)) hls
  have h3 := hSmul5 ((E.k : ℝ) / 3) hTs
  have h12 := hAdd4 hgs h1
  have hSum := hAdd4 h12 h2
  refine ⟨phiG + (-1 : ℝ) • φs + (-(1 / 3) : ℝ) • phiE + ((E.k : ℝ) / 3) • phiT, hAdd4 hSum h3, ?_, ?_⟩
  · have I := hMean3.linear2
    have hDefEq : negativeFirstMoment L (fun i : d => i.1.s) t y = -mean2 φs := rfl
    have eg : negativeFirstMoment L (fun i : d => i.1.g.2) t y = -mean2 phiG := rfl
    have el : negativeFirstMoment L (fun q : E.l => q.1) t y = -mean2 phiE := rfl
    rw [I.add _ _ hSum h3, I.add _ _ h12 h2, I.add _ _ hgs h1, I.smul _ _ hs, I.smul _ _ hls, I.smul _ _ hTs, hTm,
      hDefEq, eg, el]
    ring
  · intro b μ hμ
    obtain ⟨𝒜, h𝒜⟩ := hBase.atlas L Ω F t h E.X ∅
    obtain ⟨hVc, hVRing, -⟩ := (hBase.rings L Ω F t h E.X b (𝒜.S b) (𝒜.M b) (h𝒜.model b)).1 y
    obtain ⟨c, hc, hcVal, hcle⟩ := hμ y (placeValuationSubring y b.1) hVc
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hs0
    obtain ⟨j₀, hgNeZero⟩ := Function.ne_iff.1 hg0
    obtain ⟨q₀, hq₀⟩ := Function.ne_iff.1 hLowerBound
    obtain ⟨i₁, hi₁, h₁, hiMin, hd₁⟩ := exists_max_valuation_index2 (placeValuationSubring y b.1) d (fun i => i.s) ⟨i₀.1, i₀.2, hi₀⟩
    obtain ⟨i₃, hi₃, h₃, hsg, hd₃⟩ := exists_max_valuation_index2 (placeValuationSubring y b.1) d (fun i => i.g.2) ⟨j₀.1, j₀.2, hgNeZero⟩
    obtain ⟨a₂, ha₂, h₂, hqMin, hd₂⟩ := exists_max_valuation_index2 (placeValuationSubring y b.1) E.l (fun q => q) ⟨q₀.1, q₀.2, hq₀⟩
    obtain ⟨-, locs⟩ := low_eq_order_of_max hC hVc (fun i : d => i.1.s) ⟨i₁, hi₁⟩ h₁ (fun i => hd₁ i.1 i.2)
    obtain ⟨-, hSelectedValue⟩ := low_eq_order_of_max hC hVc (fun i : d => i.1.g.2) ⟨i₃, hi₃⟩ h₃ (fun i => hd₃ i.1 i.2)
    obtain ⟨-, exists_small_point⟩ := low_eq_order_of_max hC hVc (fun q : E.l => q.1) ⟨a₂, ha₂⟩ h₂ (fun q => hd₂ q.1 q.2)
    obtain ⟨e1, e2, -⟩ := hd.sec y.R y.algebraMapMem
    have r1 : supScalarValuation d y.R = y.R.valuation i₁.s := sup_valuation_eq_of_max hC hVc d (fun i => i.s) hi₁ h₁ hd₁
    have hSignVal : supSecondValuation d y.R = y.R.valuation i₃.g.2 := sup_valuation_eq_of_max hC hVc d (fun i => i.g.2) hi₃ h₃ hd₃
    have r2 : E.l.sup y.R.valuation = y.R.valuation a₂ := sup_valuation_eq_of_max hC hVc E.l (fun q => q) ha₂ h₂ hd₂
    rw [r1, r2] at e1
    rw [hSignVal, r2] at e2
    have hValEq : 3 * y.order3 i₃.g.2 = 3 * y.order3 i₁.s + y.order3 a₂ := by
      have hWitness : y.R.valuation (i₃.g.2 ^ 3) = y.R.valuation (i₁.s ^ 3 * a₂) := by
        rw [map_pow, map_mul, map_pow, e2, pow_succ, e1]
      have hA := (place_valuation_le_iff_order hC y (mul_ne_zero (pow_ne_zero 3 h₁) h₂)).1 hWitness.le
      have hB := (place_valuation_le_iff_order hC y (pow_ne_zero 3 h₃)).1 hWitness.ge
      rw [y.upperTail_iff_of_ne_zero (pow_ne_zero 3 h₃)] at hA
      rw [y.upperTail_iff_of_ne_zero (mul_ne_zero (pow_ne_zero 3 h₁) h₂)] at hB
      rw [hC.existence3 Ω F y _ _ (pow_ne_zero 3 h₁) h₂, y.order_pow18 hC.existence3 h₁, y.order_pow18 hC.existence3 h₃] at hA hB
      push_cast at hA hB
      omega
    have hExistsT5 : ∃ T : Ω, T ≠ 0 ∧ baseValuationPower t E (placeValuationSubring y b.1) = (placeValuationSubring y b.1).valuation (algebraMap Ω F T) ^ E.k ∧
        b.1 T = max 1 (b.1 t) := by
      unfold baseValuationPower
      by_cases hbt : b.1 t ≤ 1
      · refine ⟨1, one_ne_zero, ?_, by rw [map_one, max_eq_left hbt]⟩
        rw [map_one, map_one, max_eq_left (((placeValuationSubring y b.1).valuation_le_one_iff _).2 (hVRing t hbt))]
      · have htNeZero : t ≠ 0 := by
          rintro rfl
          simp at hbt
        have hnot : algebraMap Ω F t ∉ placeValuationSubring y b.1 := fun hm => hbt (by
          simpa [y.valuation_algebraMap_eq_one3 hC.existence3 hC.dualSpan hC.valZero hC.valMul] using ((hVc _).1 hm).2)
        refine ⟨t, htNeZero, ?_, (max_eq_right (not_le.1 hbt).le).symm⟩
        rw [max_eq_right (le_of_lt (not_le.1 (mt ((placeValuationSubring y b.1).valuation_le_one_iff _).1 hnot)))]
    obtain ⟨T, hTMem, hExistsT5, hTSpec⟩ := hExistsT5
    have hScalarVal : supScalarValuation d (placeValuationSubring y b.1) = (placeValuationSubring y b.1).valuation i₁.s := hiMin
    have hSignValEq : supSecondValuation d (placeValuationSubring y b.1) = (placeValuationSubring y b.1).valuation i₃.g.2 := hsg
    have hsl' : E.l.sup (placeValuationSubring y b.1).valuation = (placeValuationSubring y b.1).valuation a₂ := hqMin
    rw [hScalarVal, hSignValEq, hsl', hExistsT5] at hcle
    have hk := leading_coefficient_cubic_bound hC hVc E.k h₁ h₂ h₃ hTMem hValEq hcle
    have locs' : localizationAt (fun i : d => i.1.s) y b.1 = b.1 (y.val (i₁.s / y.uniformizer5 ^ y.order3 i₁.s)) := locs
    have hValueD : localizationAt (fun i : d => i.1.g.2) y b.1 = b.1 (y.val (i₃.g.2 / y.uniformizer5 ^ y.order3 i₃.g.2)) := hSelectedValue
    have hValueE : localizationAt (fun q : E.l => q.1) y b.1 = b.1 (y.val (a₂ / y.uniformizer5 ^ y.order3 a₂)) := exists_small_point
    have pos : ∀ {a : F}, a ≠ 0 → 0 < b.1 (y.val (a / y.uniformizer5 ^ y.order3 a)) := fun ha =>
      valuation_pos_of_ne_zero6 b.1 (val_ne_zero_of_order_zero3 hC (normalize_unit_props (y := y) hC ha).1 (normalize_unit_props (y := y) hC ha).2.1)
    rw [hTSpec, ← locs', ← hValueD, ← hValueE] at hk
    have hfin := dim_cubic_inequality E.k (valuation_pos_of_ne_zero6 b.1 hc) (locs' ▸ pos h₁) (hValueE ▸ pos h₂) (hValueD ▸ pos h₃)
      (lt_of_lt_of_le one_pos (le_max_left _ _)) hk
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, φs, phiG, phiE, phiT]
    linarith

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
