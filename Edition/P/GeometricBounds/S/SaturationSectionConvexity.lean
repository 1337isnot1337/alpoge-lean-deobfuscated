/- Reading edition
Combines the multivariable elimination saturation statement with mass monotonicity and the
holomorphic submodule structure to prove convexity of section dimensions.
-/

import P.GeometricBounds.S.SectionCountingStatements

noncomputable section

namespace ArithmeticCore.MilnorWood2.Count2

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open Hyperbolic2 (ComplexVec normSq2)

namespace section_convexity_holds

variable {X : Type} [TopologicalSpace X] {n : ℕ}

omit [TopologicalSpace X] in
theorem mass_mono_on (U : BranchedDomain X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x ≤ g' x) :
    U.mass2 g ≤ U.mass2 g' := by
  unfold BranchedDomain.mass2
  exact lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => h x.1 x.2.1

omit [TopologicalSpace X] in
theorem mass_congr_on2 (U : BranchedDomain X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x = g' x) :
    U.mass2 g = U.mass2 g' :=
  le_antisymm (mass_mono_on U fun x hx => (h x hx).le) (mass_mono_on U fun x hx => (h x hx).ge)

theorem holomorphic_mul (U : BranchedDomain X n) {f g : X → ℂ} (hf : U.IsRegularAlong f) (hg : U.IsRegularAlong g) : U.IsRegularAlong (f * g) :=
  fun O σ hσ => by
    show DifferentiableOn ℂ (fun y => f (σ y) * g (σ y)) O
    exact (hf O σ hσ).mul (hg O σ hσ)

def H (U : BranchedDomain X n) : Submodule ℂ (X → ℂ) where
  carrier := {g | U.IsRegularAlong g ∧ ∀ x ∉ U.Ω, g x = 0}
  add_mem' := fun {f g} hf hg => ⟨fun O σ hσ => by
      show DifferentiableOn ℂ (fun y => f (σ y) + g (σ y)) O
      exact (hf.1 O σ hσ).add (hg.1 O σ hσ),
    fun x hx => by simp [hf.2 x hx, hg.2 x hx]⟩
  zero_mem' := ⟨fun O σ _ => by
      show DifferentiableOn ℂ (fun _ => (0 : ℂ)) O
      exact differentiableOn_const 0,
    fun _ _ => rfl⟩
  smul_mem' := fun c f hf => ⟨fun O σ hσ => by
      show DifferentiableOn ℂ (fun y => c • f (σ y)) O
      exact (hf.1 O σ hσ).const_smul c,
    fun x hx => by simp [hf.2 x hx]⟩

theorem mem_holomorphicSections_iff {U : BranchedDomain X n} {g : X → ℂ} : g ∈ H U ↔ U.IsRegularAlong g ∧ ∀ x ∉ U.Ω, g x = 0 := Iff.rfl

theorem enorm_sq_mul_ofReal_exp (z : ℂ) (t : ℝ) :
    ‖z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp t) = ENNReal.ofReal (‖z‖ ^ 2 * Real.exp t) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

end section_convexity_holds


theorem section_convexity_holds : SaturationImpliesConvexity := by
  classical
  have mass_mono_on := @ArithmeticCore.MilnorWood2.Count2.section_convexity_holds.mass_mono_on
  have mass_congr_on2 := @ArithmeticCore.MilnorWood2.Count2.section_convexity_holds.mass_congr_on2
  have holomorphic_mul := @ArithmeticCore.MilnorWood2.Count2.section_convexity_holds.holomorphic_mul
  have mem_holomorphicSections_iff := @ArithmeticCore.MilnorWood2.Count2.section_convexity_holds.mem_holomorphicSections_iff
  have enorm_sq_mul_ofReal_exp := ArithmeticCore.MilnorWood2.Count2.section_convexity_holds.enorm_sq_mul_ofReal_exp
  unfold SaturationImpliesConvexity SectionDimensionConvexity
  intro l sat n X _ U φ B hV hφ hB
  obtain ⟨hs, hconn⟩ := hV
  have hBt : U.IsAdmissibleFunction B := Submodule.subset_span hB
  obtain ⟨r, W, hWSpan, hW⟩ := hB
  have SL := l.hAddition3 n X U hs
  have hMass := l.mass n X U hs
  have factorizationData := l.chartAux n X U hs
  have hLocalData7 := l.hData27 n X U hs
  have hcont : ∀ f, U.IsRegularAlong f → ContinuousOn f U.Ω := SL.2.2.2.2.2.1
  have htc : ∀ ψ, U.IsAdmissibleFunction ψ → ContinuousOn ψ U.Ω := fun ψ h => (hLocalData7.2.2.2.2.2.2.2.2 ψ h).1
  have hNonvanishShift : ∀ c : ℝ, U.IsAdmissibleFunction (φ + c • B) := fun c =>
    Submodule.add_mem _ hφ (Submodule.smul_mem _ c hBt)
  have hSpanEq : ∀ ψ, U.IsAdmissibleFunction ψ → (Submodule.span ℂ (U.bergmanSpaceWithPotential ψ) : Set (X → ℂ)) = U.bergmanSpaceWithPotential ψ := by
    intro ψ hψ
    exact hMass.2.1 (fun x => ENNReal.ofReal (Real.exp (-ψ x)))
      (ENNReal.continuous_ofReal.comp_continuousOn
        (Real.continuous_exp.comp_continuousOn (htc ψ hψ).neg))
  have hNormSqLe : ∀ x i, ‖W i x‖ ^ 2 ≤ exists_lattice_matrix_factorization W x := by
    intro x i
    simp only [ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization, normSq2]
    exact Finset.single_le_sum (f := fun j => ‖W j x‖ ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
  have hExistsNonzero : ∀ x ∈ U.Ω, ∃ i, W i x ≠ 0 := by
    intro x hx
    by_contra hc
    push Not at hc
    have := (hW x hx).1
    simp [ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization, normSq2, hc] at this
  have hShiftWeight : ∀ ψ ψ' : X → ℝ, (∀ x ∈ U.Ω, ψ' x = ψ x + B x) → ∀ x ∈ U.Ω,
      Real.exp (-ψ' x) = Real.exp (-ψ x) / exists_lattice_matrix_factorization W x := by
    intro ψ ψ' hψ x hx
    rw [← Real.exp_log (hW x hx).1, ← (hW x hx).2, ← Real.exp_sub, hψ x hx]
    congr 1
    ring
  have hWeightShift2 : ∀ (ψ ψ' : X → ℝ) (i : Fin r) (f : X → ℂ), (∀ x ∈ U.Ω, ψ' x = ψ x + B x) →
      f ∈ U.bergmanSpaceWithPotential ψ → W i * f ∈ U.bergmanSpaceWithPotential ψ' := by
    intro ψ ψ' i f hψ hf
    refine ⟨holomorphic_mul U (hWSpan i).1 hf.1, fun x hx => by simp [hf.2.1 x hx], ?_⟩
    refine lt_of_le_of_lt (mass_mono_on U fun x hx => ?_) hf.2.2
    show ‖(W i * f) x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ' x)) ≤
      ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))
    rw [enorm_sq_mul_ofReal_exp, enorm_sq_mul_ofReal_exp]
    apply ENNReal.ofReal_le_ofReal
    have hs := (hW x hx).1
    rw [hShiftWeight ψ ψ' hψ x hx, Pi.mul_apply, norm_mul, mul_pow]
    have h1 := hNormSqLe x i
    have h2 : 0 ≤ ‖f x‖ ^ 2 * Real.exp (-ψ x) := by positivity
    calc ‖W i x‖ ^ 2 * ‖f x‖ ^ 2 * (Real.exp (-ψ x) / exists_lattice_matrix_factorization W x)
        = ‖W i x‖ ^ 2 / exists_lattice_matrix_factorization W x * (‖f x‖ ^ 2 * Real.exp (-ψ x)) := by ring
      _ ≤ 1 * (‖f x‖ ^ 2 * Real.exp (-ψ x)) := by
          gcongr
          rw [div_le_one hs]
          exact h1
      _ = ‖f x‖ ^ 2 * Real.exp (-ψ x) := one_mul _
  have hsum : ∀ (f : Fin r → X → ℂ) (ψ : X → ℝ), (∀ i, ContinuousOn (f i) U.Ω) →
      ContinuousOn ψ U.Ω →
      U.mass2 (fun x => ∑ i, ‖f i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))) =
        ∑ i, U.mass2 (fun x => ‖f i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))) := by
    intro f ψ hf hψ
    let _ : MeasurableSpace U.Ω := borel U.Ω
    have _ : BorelSpace U.Ω := ⟨rfl⟩
    obtain ⟨μ, -, -, hμ⟩ := hMass.1.2.2.2
    have hm : ∀ i, Measurable (U.Ω.domRestrict fun x =>
        ‖f i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))) := by
      intro i
      have h1 : Measurable (U.Ω.domRestrict (f i)) := (hf i).domRestrict.measurable
      have h2 : Measurable (U.Ω.domRestrict ψ) := hψ.domRestrict.measurable
      exact (h1.enorm.pow_const 2).mul
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp h2.neg))
    have hms : Measurable (U.Ω.domRestrict fun x =>
        ∑ i, ‖f i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x))) :=
      Finset.measurable_sum _ fun i _ => hm i
    rw [(hμ _ hms).2]
    simp_rw [fun i => (hμ _ (hm i)).2]
    exact lintegral_finsetSum _ fun i _ => hm i
  obtain ⟨x0, hx0⟩ := hconn.nonempty
  obtain ⟨j, hj⟩ := hExistsNonzero x0 hx0
  have hZeroDivisor : ∀ f : X → ℂ, ContinuousOn f U.Ω → (∀ x ∈ U.Ω, W j x * f x = 0) →
      ∀ x ∈ U.Ω, f x = 0 := by
    intro f hf h0 x hx
    have hIsolated := (SL.2.2.2.2.2.2.1 hconn.isPreconnected (W j) (hWSpan j).1 ⟨x0, hx0, hj⟩).1
    exact Set.EqOn.of_subset_closure (f := f) (g := fun _ => (0 : ℂ)) (s := {x ∈ U.Ω | W j x ≠ 0})
      (fun y hy => (mul_eq_zero.1 (h0 y hy.1)).resolve_left hy.2) hf continuousOn_const
      (fun y hy => hy.1) hIsolated hx
  have hinj : ∀ ψ (y : X → ℂ), y ∈ U.bergmanSpaceWithPotential ψ → W j * y = 0 → y = 0 := by
    intro ψ y hy h0
    funext x
    by_cases hx : x ∈ U.Ω
    · exact hZeroDivisor y (hcont y hy.1) (fun z _ => congrFun h0 z) x hx
    · exact hy.2.1 x hx
  have hShiftSpace : ∀ ψ ψ' : X → ℝ, U.IsAdmissibleFunction ψ' → (∀ x ∈ U.Ω, ψ' x = ψ x + B x) →
      ∀ g ∈ ArithmeticCore.MilnorWood2.Count2.section_convexity_holds.H U,
      (∀ i, ∃ h ∈ U.bergmanSpaceWithPotential ψ', W j * h = W i * g) → ∃ u ∈ U.bergmanSpaceWithPotential ψ, W j * u = g := by
    intro ψ ψ' hψ' hψ g hg hex
    choose h hh hProdEq34 using hex
    have hWCont : ∀ i, ContinuousOn (W i) U.Ω := fun i => hcont _ (hWSpan i).1
    have hch : ∀ i, ContinuousOn (h i) U.Ω := fun i => hcont _ (hh i).1
    have hcomm : ∀ i k, ∀ x ∈ U.Ω, W k x * h i x = W i x * h k x := by
      intro i k
      have := hZeroDivisor (fun x => W k x * h i x - W i x * h k x)
        (((hWCont k).mul (hch i)).sub ((hWCont i).mul (hch k))) (fun x hx => by
          have e1 := congrFun (hProdEq34 i) x
          have e2 := congrFun (hProdEq34 k) x
          simp only [Pi.mul_apply] at e1 e2
          linear_combination (W k x) * e1 - (W i x) * e2)
      intro x hx
      exact sub_eq_zero.1 (this x hx)
    let u : X → ℂ := fun x =>
      if x ∈ U.Ω then (∑ i, (starRingEnd ℂ) (W i x) * h i x) / ((exists_lattice_matrix_factorization W x : ℝ) : ℂ) else 0
    have hDivEq : ∀ i, ∀ x ∈ U.Ω, u x * W i x = h i x := by
      intro i x hx
      have hs : ((exists_lattice_matrix_factorization W x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hW x hx).1.ne'
      have hsq : ((exists_lattice_matrix_factorization W x : ℝ) : ℂ) = ∑ k, (starRingEnd ℂ) (W k x) * W k x := by
        simp only [ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization, normSq2, Complex.conj_mul']
        push_cast
        rfl
      simp only [u, hx, ite_true]
      rw [div_mul_eq_mul_div, div_eq_iff hs, Finset.sum_mul, hsq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      linear_combination (-(starRingEnd ℂ) (W k x)) * hcomm i k x hx
    have hbu : W j * u = g := by
      funext x
      by_cases hx : x ∈ U.Ω
      · obtain ⟨i, hi⟩ := hExistsNonzero x hx
        have e := congrFun (hProdEq34 i) x
        simp only [Pi.mul_apply] at e ⊢
        apply mul_left_cancel₀ hi
        rw [← e, ← hDivEq i x hx]
        ring
      · simp [u, hx, (mem_holomorphicSections_iff.1 hg).2 x hx]
    have hHolomorphic : U.IsRegularAlong u := by
      intro O σ hσ ξ hξ
      have hO := hσ.1.mem_nhds hξ
      obtain ⟨i, hi⟩ := hExistsNonzero (σ ξ) (hσ.2.2 ξ hξ).1
      have hWDiff := ((hWSpan i).1 O σ hσ).differentiableAt hO
      have hHDiff := ((hh i).1 O σ hσ).differentiableAt hO
      have hEventuallyEq : ∀ᶠ ζ in 𝓝 ξ, (u ∘ σ) ζ = h i (σ ζ) * (W i (σ ζ))⁻¹ := by
        filter_upwards [hO, hWDiff.continuousAt.eventually_ne hi] with ζ hζ hNonzero
        have hne' : W i (σ ζ) ≠ 0 := hNonzero
        show u (σ ζ) = h i (σ ζ) * (W i (σ ζ))⁻¹
        rw [← div_eq_mul_inv, eq_div_iff hne', hDivEq i _ (hσ.2.2 ζ hζ).1]
      exact ((hHDiff.mul (hWDiff.inv hi)).congr_of_eventuallyEq hEventuallyEq).differentiableWithinAt
    have hNormWeight : ∀ x ∈ U.Ω, ‖u x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ x)) =
        ∑ i, ‖h i x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-ψ' x)) := by
      intro x hx
      simp only [enorm_sq_mul_ofReal_exp]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
      congr 1
      rw [hShiftWeight ψ ψ' hψ x hx]
      have hs := (hW x hx).1
      have e : ∑ i, ‖h i x‖ ^ 2 = ‖u x‖ ^ 2 * exists_lattice_matrix_factorization W x := by
        simp only [ArithmeticCore.MilnorWood2.exists_lattice_matrix_factorization, normSq2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hDivEq i x hx, norm_mul, mul_pow]
      rw [← Finset.sum_mul, e]
      field_simp
    refine ⟨u, ⟨hHolomorphic, fun x hx => by simp [u, hx], ?_⟩, hbu⟩
    exact ((mass_congr_on2 U hNormWeight).trans (hsum h ψ' hch (htc ψ' hψ'))).trans_lt
      (ENNReal.sum_lt_top.2 fun i _ => (hh i).2.2)
  obtain ⟨E, hEDef⟩ : ∃ E : ℕ → Submodule ℂ (X → ℂ), ∀ m, E m = LinearMap.range
      (LinearMap.mulLeft ℂ (W j) ∘ₗ (Submodule.span ℂ (U.bergmanSpaceWithPotential (φ + ((m : ℝ) - 1) • B))).subtype) :=
    ⟨_, fun _ => rfl⟩
  have hMemE : ∀ m x, x ∈ E m ↔ ∃ y ∈ U.bergmanSpaceWithPotential (φ + ((m : ℝ) - 1) • B), W j * y = x := by
    intro m x
    rw [hEDef, LinearMap.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨y.1, ?_, rfl⟩
      have := y.2
      rwa [← SetLike.mem_coe, hSpanEq _ (hNonvanishShift _)] at this
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, Submodule.subset_span hy⟩, rfl⟩
  obtain ⟨P, e, hP, -, hSatProp⟩ := sat (X → ℂ) (Fin r) W (ArithmeticCore.MilnorWood2.Count2.section_convexity_holds.H U)
    (Submodule.span ℂ (U.bergmanSpaceWithPotential φ)) E
    (fun i g hg => mem_holomorphicSections_iff.2 ⟨holomorphic_mul U (hWSpan i).1 (mem_holomorphicSections_iff.1 hg).1,
      fun x hx => by simp [(mem_holomorphicSections_iff.1 hg).2 x hx]⟩)
    (by
      intro m i g hg
      rw [hMemE] at hg ⊢
      obtain ⟨y, hy, rfl⟩ := hg
      refine ⟨W i * y, hWeightShift2 _ _ i y (fun x _ => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring) hy, by ring⟩)
    (by
      intro m g hg hGMem
      rw [hMemE]
      exact hShiftSpace _ (φ + (((m + 1 : ℕ) : ℝ) - 1) • B) (hNonvanishShift _)
        (fun x _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring) g hg
        (fun i => (hMemE _ _).1 (hGMem i)))
    (Submodule.span_le.2 fun f hf => mem_holomorphicSections_iff.2 ⟨hf.1, hf.2.1⟩)
    (Module.Finite.iff_fg.1 (factorizationData.2 φ hφ).1)
  obtain ⟨w, hw⟩ : ∃ w : Fin r → ℂ, MvPolynomial.eval w P ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hP (MvPolynomial.funext fun x => by simp [hc x])
  have hWProp := hSatProp w hw
  have hw1 : φ + (((1 : ℕ) : ℝ) - 1) • B = φ := by simp
  have hw0 : φ + (((0 : ℕ) : ℝ) - 1) • B = φ - B := by
    rw [Nat.cast_zero, zero_sub, neg_one_smul, ← sub_eq_add_neg]
  have hFinDim : FiniteDimensional ℂ (Submodule.span ℂ (U.bergmanSpaceWithPotential φ)) := (factorizationData.2 φ hφ).1
  have hFinDimShift : FiniteDimensional ℂ (Submodule.span ℂ (U.bergmanSpaceWithPotential (φ + B))) :=
    (factorizationData.2 _ (Submodule.add_mem _ hφ hBt)).1
  have hFiniteMinus : FiniteDimensional ℂ (Submodule.span ℂ (U.bergmanSpaceWithPotential (φ + (((0 : ℕ) : ℝ) - 1) • B))) :=
    (factorizationData.2 _ (hNonvanishShift _)).1
  have hFinDimE0 : FiniteDimensional ℂ (E 0) := by
    rw [hEDef 0]; infer_instance
  let b' : X → ℂ := ∑ i, w i • W i
  have hMulShift2 : ∀ v ∈ Submodule.span ℂ (U.bergmanSpaceWithPotential φ), b' * v ∈ Submodule.span ℂ (U.bergmanSpaceWithPotential (φ + B)) := by
    intro v hWitness
    rw [← SetLike.mem_coe, hSpanEq _ hφ] at hWitness
    simp only [b', Finset.sum_mul, smul_mul_assoc]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (hWeightShift2 φ (φ + B) i v (fun x _ => rfl) hWitness))
  let V := Submodule.span ℂ (U.bergmanSpaceWithPotential φ)
  let Y := Submodule.span ℂ (U.bergmanSpaceWithPotential (φ + B))
  let T : V →ₗ[ℂ] (X → ℂ) ⧸ E 1 := (E 1).mkQ ∘ₗ LinearMap.mulLeft ℂ b' ∘ₗ V.subtype
  let quotMap : Y →ₗ[ℂ] (X → ℂ) ⧸ E 1 := (E 1).mkQ ∘ₗ Y.subtype
  have hRankNullT := LinearMap.finrank_range_add_finrank_ker T
  have hRankNull := LinearMap.finrank_range_add_finrank_ker quotMap
  have hTY : LinearMap.range T ≤ LinearMap.range quotMap := by
    intro z hz
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.1 hz
    exact LinearMap.mem_range.2 ⟨⟨b' * v, hMulShift2 v.1 v.2⟩, rfl⟩
  have hRangeLe : Module.finrank ℂ (LinearMap.range T) ≤ Module.finrank ℂ (LinearMap.range quotMap) :=
    LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion hTY)
      (Submodule.inclusion_injective hTY)
  have hKerMemZero : ∀ v : LinearMap.ker T, ((v : V) : X → ℂ) ∈ E 0 := by
    intro v
    have hWitness : (Submodule.Quotient.mk (b' * ((v : V) : X → ℂ)) : (X → ℂ) ⧸ E 1) = 0 :=
      LinearMap.mem_ker.1 v.2
    exact hWProp _ (v : V).2 ((Submodule.Quotient.mk_eq_zero _).1 hWitness)
  let kerMap : LinearMap.ker T →ₗ[ℂ] E 0 :=
    LinearMap.codRestrict (E 0) (V.subtype ∘ₗ (LinearMap.ker T).subtype) hKerMemZero
  have hKerLe : Module.finrank ℂ (LinearMap.ker T) ≤ Module.finrank ℂ (E 0) :=
    LinearMap.finrank_le_finrank_of_injective (f := kerMap) (by
      intro a a' h
      have := congrArg Subtype.val h
      exact Subtype.ext (Subtype.ext this))
  have hE0Le : Module.finrank ℂ (E 0) ≤ Module.finrank ℂ (Submodule.span ℂ (U.bergmanSpaceWithPotential (φ - B))) := by
    rw [hEDef 0]
    refine (LinearMap.finrank_range_le _).trans (le_of_eq ?_)
    rw [hw0]
  have hOneSubset : ∀ e ∈ E 1, e ∈ Y := by
    intro e he
    obtain ⟨y, hy, rfl⟩ := (hMemE 1 e).1 he
    rw [hw1] at hy
    exact Submodule.subset_span (hWeightShift2 φ (φ + B) j y (fun x _ => rfl) hy)
  let e1Map : E 1 →ₗ[ℂ] LinearMap.ker quotMap :=
    LinearMap.codRestrict (LinearMap.ker quotMap)
      (LinearMap.codRestrict Y (E 1).subtype (fun e => hOneSubset e.1 e.2))
      (fun e => by
        rw [LinearMap.mem_ker]
        exact (Submodule.Quotient.mk_eq_zero _).2 e.2)
  have hE1Le : Module.finrank ℂ (E 1) ≤ Module.finrank ℂ (LinearMap.ker quotMap) :=
    LinearMap.finrank_le_finrank_of_injective (f := e1Map) (by
      intro a a' h
      apply Subtype.ext
      have := congrArg (fun z : LinearMap.ker quotMap => ((z : Y) : X → ℂ)) h
      exact this)
  have hE1Eq : Module.finrank ℂ (E 1) = Module.finrank ℂ V := by
    rw [hEDef 1, LinearMap.finrank_range_of_inj]
    · rw [hw1]
    · intro a a' h
      have hm : ((a - a' : _) : X → ℂ) ∈ U.bergmanSpaceWithPotential (φ + (((1 : ℕ) : ℝ) - 1) • B) := by
        have := (a - a').2
        rwa [← SetLike.mem_coe, hSpanEq _ (hNonvanishShift _)] at this
      have h' : W j * ((a - a' : _) : X → ℂ) = 0 := by
        rw [Submodule.coe_sub, mul_sub]
        exact sub_eq_zero.2 h
      exact sub_eq_zero.1 (Subtype.ext (hinj _ _ hm h'))
  show 2 * Module.finrank ℂ V ≤
    Module.finrank ℂ Y + Module.finrank ℂ (Submodule.span ℂ (U.bergmanSpaceWithPotential (φ - B)))
  omega

end ArithmeticCore.MilnorWood2.Count2
