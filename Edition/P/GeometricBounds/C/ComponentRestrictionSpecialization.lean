/- Reading edition
Restricts covering data to connected components preserving regularity and covering
properties, bounds binomial ratios tending to one, and combines these to prove an
admissible specialization step.
-/

import P.GeometricBounds.T.TowerVolumeArgumentCore

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Core

section TowerComponentVolumeAndDimensionBounds
variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n} {x : X}

private lemma BranchedDomain.IsRegularAlong.comp {f : X → ℂ} (h : U.IsRegularAlong f) : (U.comp x).IsRegularAlong f :=
  fun O σ hσ => h O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨connectedComponentIn_subset _ _ (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩

private lemma BranchedDomain.IsRegularFunction.comp {f : X → ℂ} (h : U.IsRegularFunction f) : (U.comp x).IsRegularFunction f := by
  obtain ⟨hf, a, C, hC⟩ := h
  exact ⟨BranchedDomain.IsRegularAlong.comp hf, a, C, fun y hy => hC y (connectedComponentIn_subset _ _ hy)⟩

private lemma BranchedDomain.IsLogSumOfSquares.comp {B : X → ℝ} (h : U.IsLogSumOfSquares B) : (U.comp x).IsLogSumOfSquares B := by
  obtain ⟨r, W, hW, hB⟩ := h
  exact ⟨r, W, fun i => BranchedDomain.IsRegularFunction.comp (hW i), fun y hy => hB y (connectedComponentIn_subset _ _ hy)⟩

private lemma BranchedDomain.IsAdmissibleFunction.comp {φ : X → ℝ} (h : U.IsAdmissibleFunction φ) : (U.comp x).IsAdmissibleFunction φ :=
  Submodule.span_mono (fun _ hB => BranchedDomain.IsLogSumOfSquares.comp hB) h

private lemma BranchedDomain.IsDifferenceOfLogWeights.comp {φ : X → ℝ} (h : U.IsDifferenceOfLogWeights φ) : (U.comp x).IsDifferenceOfLogWeights φ := by
  obtain ⟨B, B', hB, hB', hφ⟩ := h
  exact ⟨B, B', BranchedDomain.IsLogSumOfSquares.comp hB, BranchedDomain.IsLogSumOfSquares.comp hB', hφ⟩

private lemma isOpen_connectedComponentIn {Z : Type*} [TopologicalSpace Z] {Ω W : Set Z}
    (hloc : ∀ x ∈ Ω, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x)
    (hW : IsOpen W) (hWSub3 : W ⊆ Ω) (x : Z) : IsOpen (connectedComponentIn W x) := by
  rw [isOpen_iff_mem_nhds]
  intro v hWitness
  have hvMem : v ∈ W := connectedComponentIn_subset W x hWitness
  obtain ⟨N, hNSub, hN, hNSpec⟩ := hloc v (hWSub3 hvMem) W (hW.mem_nhds hvMem)
  rw [connectedComponentIn_eq hWitness]
  exact Filter.mem_of_superset hNSpec (hN.subset_connectedComponentIn (mem_of_mem_nhds hNSpec) hNSub)

private lemma coveringOn_connectedComponent {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] (f : Y → Z) (P : Set Y) (Ω : Set Z) (hPos22 : IsOpen Ω)
    (hloc : ∀ x ∈ Ω, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x)
    (hf : IsCoveringMapOn (P.domRestrict f) Ω) (hPBound10 : ∀ y ∈ P, f y ∈ Ω) (z : Y) :
    IsCoveringMapOn ((connectedComponentIn P z).domRestrict f) Ω := by
  set C := connectedComponentIn P z with hC
  set g : C → Z := C.domRestrict f with hg
  have hCSubset : C ⊆ P := connectedComponentIn_subset _ _
  have hgCont : Continuous g := continuous_iff_continuousAt.2 fun c =>
    (hf.continuousAt (hPBound10 _ (hCSubset c.2))).comp (continuous_inclusion hCSubset).continuousAt
  intro x hx
  obtain ⟨inst, U, hxU, hU, -, H, hH⟩ := hf x hx
  set V := connectedComponentIn (U ∩ Ω) x
  have hVo : IsOpen V := isOpen_connectedComponentIn hloc (hU.inter hPos22) inter_subset_right x
  have hxV : x ∈ V := mem_connectedComponentIn ⟨hxU, hx⟩
  have hVU : V ⊆ U ∩ Ω := connectedComponentIn_subset _ _
  have hVConn : IsPreconnected V := isPreconnected_connectedComponentIn
  let s : (P.domRestrict f ⁻¹' {x}) → V → P := fun j v => (H.symm (⟨v.1, (hVU v.2).1⟩, j)).1
  have hSection : ∀ j v, f (s j v).1 = v.1 := fun j v => by
    have := hH (H.symm (⟨v.1, (hVU v.2).1⟩, j))
    simp only [Homeomorph.apply_symm_apply] at this
    exact this.symm
  have hSheet : ∀ j v h, (H ⟨s j v, h⟩).2 = j := fun j v h => by
    change (H (H.symm (⟨v.1, (hVU v.2).1⟩, j))).2 = j
    rw [Homeomorph.apply_symm_apply]
  have hSectionCont : ∀ j, Continuous fun v => (s j v).1 := fun j => continuous_subtype_val.comp
    (continuous_subtype_val.comp (H.symm.continuous.comp (Continuous.prodMk
      ((continuous_subtype_val).subtype_mk _) continuous_const)))
  have hComponentMem : ∀ j (v w : V), (s j v).1 ∈ C → (s j w).1 ∈ C := by
    intro j v w hWitness
    have : PreconnectedSpace V := Subtype.preconnectedSpace hVConn
    have hR : IsPreconnected (range fun v => (s j v).1) := isPreconnected_range (hSectionCont j)
    rw [hC, connectedComponentIn_eq hWitness]
    exact hR.subset_connectedComponentIn (mem_range_self v) (range_subset_iff.2 fun v => (s j v).2)
      (mem_range_self w)
  have hsSection : ∀ (y : P) (hy : f y ∈ V), s (H ⟨y, (hVU hy).1⟩).2 ⟨f y, hy⟩ = y := by
    intro y hy
    have h1 : H ⟨y, (hVU hy).1⟩ = (⟨f y, (hVU hy).1⟩, (H ⟨y, (hVU hy).1⟩).2) :=
      Prod.ext (Subtype.ext (hH _)) rfl
    change (H.symm (⟨f y, (hVU hy).1⟩, (H ⟨y, (hVU hy).1⟩).2)).1 = y
    rw [← h1, Homeomorph.symm_apply_apply]
  let J : Set (P.domRestrict f ⁻¹' {x}) := {j | (s j ⟨x, hxV⟩).1 ∈ C}
  have hMemJ : ∀ (c : C) (hc : f c.1 ∈ V), (H ⟨⟨c.1, hCSubset c.2⟩, (hVU hc).1⟩).2 ∈ J := fun c hc =>
    hComponentMem _ ⟨f c.1, hc⟩ ⟨x, hxV⟩
      ((congrArg (· ∈ C) (congrArg Subtype.val (hsSection ⟨c.1, hCSubset c.2⟩ hc))).mpr c.2)
  have : DiscreteTopology J := by have := inst; infer_instance
  let H' : g ⁻¹' V ≃ₜ V × J :=
    { toFun := fun c => (⟨g c.1, c.2⟩, ⟨(H ⟨⟨c.1.1, hCSubset c.1.2⟩, (hVU c.2).1⟩).2, hMemJ c.1 c.2⟩)
      invFun := fun p => ⟨⟨(s p.2.1 p.1).1, hComponentMem _ ⟨x, hxV⟩ p.1 p.2.2⟩,
        show f (s _ _).1 ∈ V by rw [hSection]; exact p.1.2⟩
      left_inv := fun c => by
        apply Subtype.ext
        apply Subtype.ext
        have h := congrArg Subtype.val (hsSection ⟨c.1.1, hCSubset c.1.2⟩ c.2)
        exact h
      right_inv := fun p => Prod.ext (Subtype.ext (hSection _ _)) (Subtype.ext (hSheet _ _ _))
      continuous_toFun := by
        refine Continuous.prodMk ((hgCont.comp continuous_subtype_val).subtype_mk _) ?_
        exact (continuous_snd.comp (H.continuous.comp
          (((continuous_inclusion hCSubset).comp continuous_subtype_val).subtype_mk _))).subtype_mk _
      continuous_invFun := by
        refine ((continuous_subtype_val.comp (continuous_subtype_val.comp (H.symm.continuous.comp
          (Continuous.prodMk ((continuous_subtype_val.comp continuous_fst).subtype_mk _)
            (continuous_subtype_val.comp continuous_snd))))).subtype_mk _).subtype_mk _ }
  exact (show IsEvenlyCovered g x J from
    ⟨inferInstance, V, hxV, hVo, hVo.preimage hgCont, H', fun _ => rfl⟩).to_isEvenlyCovered_preimage

private lemma comp_isCoveringMapOn (hU : U.IsFiniteCover) (x : X) :
    IsCoveringMapOn ((U.comp x).Ω.domRestrict (U.comp x).p) {ξ | MvPolynomial.eval ξ (U.comp x).Δ ≠ 0} := by
  have hopen : IsOpen {ξ : Hyperbolic2.ComplexVec n | MvPolynomial.eval ξ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  refine coveringOn_connectedComponent U.p U.Ω _ hopen (fun ξ _ N hN => ?_) hU.2.2.1 hU.2.1 x
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
  exact ⟨Metric.ball ξ ε, hball, (convex_ball ξ ε).isPreconnected, Metric.ball_mem_nhds ξ hε⟩

private lemma comp_isConnectedCover (hU : U.IsFiniteCover) (hx : x ∈ U.Ω) : (U.comp x).IsConnectedFiniteCover := by
  have hsub : (U.comp x).Ω ⊆ U.Ω := connectedComponentIn_subset _ _
  refine ⟨⟨hU.1, fun y hy => hU.2.1 y (hsub hy), comp_isCoveringMapOn hU x, fun ξ => ?_⟩,
    isConnected_connectedComponentIn_iff.2 hx⟩
  exact (hU.2.2.2 ξ).subset (inter_subset_inter_left _ hsub)

end TowerComponentVolumeAndDimensionBounds

private lemma span_of_bounded_difference {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n} {φ : X → ℝ}
    (h : U.IsDifferenceOfLogWeights φ) : U.IsAdmissibleFunction φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma choose_ratio_bounds (n μ : ℕ) (hμ : 0 < μ) :
    1 ≤ ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) ∧
      ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) ≤ (1 + n / μ) ^ (n + 1) := by
  have hd : ((n + 1).factorial : ℝ) * ((μ + n).choose (n + 1) : ℝ) = ((μ + n).descFactorial (n + 1) : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
  have hPowLeDescFact : (μ : ℝ) ^ (n + 1) ≤ ((μ + n).descFactorial (n + 1) : ℝ) := by
    have h := Nat.pow_sub_le_descFactorial (μ + n) (n + 1)
    rw [show μ + n + 1 - (n + 1) = μ by omega] at h
    exact_mod_cast h
  have hDescFactLePow : ((μ + n).descFactorial (n + 1) : ℝ) ≤ ((μ : ℝ) + n) ^ (n + 1) := by
    exact_mod_cast Nat.descFactorial_le_pow _ _
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hpos : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
  rw [← mul_div_assoc, hd]
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos, ← mul_pow]
    convert hDescFactLePow using 2
    field_simp

private lemma tendsto_choose_ratio_one (n : ℕ) :
    Tendsto (fun μ : ℕ => ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1))) atTop
      (𝓝 1) := by
  have hTendstoOne : Tendsto (fun μ : ℕ => (1 + (n : ℝ) / μ) ^ (n + 1)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).const_add 1).pow (n + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTendstoOne ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (choose_ratio_bounds n μ hμ).1
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (choose_ratio_bounds n μ hμ).2

theorem admissible_specialization_step : AdmissibleSpecializationStep := by
  intro volData hSetup levels vertexEstimate star components n X _ A U ψ L hMap hbound hFamilyBound8 hψ hL η hη
  obtain ⟨c, hc⟩ := vertexEstimate n X A U hMap hFamilyBound8
  set φ₀ : X → ℝ := L - (1 / 2 : ℝ) • ψ with hφ₀
  have hLNonvanishing : U.IsAdmissibleFunction L := span_of_bounded_difference hL
  obtain ⟨-, -, -, -, -, -, hVolProp, -⟩ := volData.hData27 (n + 1) X U hMap.1
  have hαt : U.IsAdmissibleFunction U.α := Submodule.subset_span hVolProp
  have hPhiZeroMem : U.IsAdmissibleFunction φ₀ := Submodule.sub_mem _ hLNonvanishing (Submodule.smul_mem _ _ hψ)
  have htend : Tendsto (fun t : ℕ => ((c : ℝ) + 1) / t) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat _,
      (eventually_gt_atTop 0).mono fun t ht => Set.mem_Ioi.2 (div_pos (by positivity) (Nat.cast_pos.2 ht))⟩
  have hEvVolT : ∀ᶠ t : ℕ in atTop, 0 < t ∧ U.volume3 (φ₀ + (((c : ℝ) + 1) / t) • U.α) < U.volume3 φ₀ + η / 3 :=
    (eventually_gt_atTop 0).and
      (((hSetup.slopeLower n X U φ₀ hMap hPhiZeroMem).2.2.1.comp htend).eventually (gt_mem_nhds (by linarith)))
  obtain ⟨t, ht, htV⟩ := hEvVolT.exists
  set φ : X → ℝ := φ₀ + (((c : ℝ) + 1) / t) • U.α with hφ
  have hφt : U.IsAdmissibleFunction φ := Submodule.add_mem _ hPhiZeroMem (Submodule.smul_mem _ _ hαt)
  have hEvMu : ∀ᶠ μ : ℕ in atTop, 0 < μ ∧ ((n + 1).factorial : ℝ) *
      (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) * U.volume3 φ < U.volume3 φ + η / 3 := by
    refine (eventually_gt_atTop 0).and ?_
    have h := (tendsto_choose_ratio_one n).mul_const (U.volume3 φ)
    rw [one_mul] at h
    exact h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨μ, hμ, hMuBound⟩ := hEvMu.exists
  set K : ℝ := ((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1) with hK
  obtain ⟨i, z, hz, hCov⟩ := hc (t * μ)
  set V := (U.pull (A.proj i)).comp z with hV
  obtain ⟨-, hLevelSpec4, -⟩ := levels X A i
  have hcov := volData.cover (n + 1) X (A.recursiveStep i) U (A.proj i) _ hMap.1 (hLevelSpec4 (n + 1) U)
  have hVAdmissible : V.IsConnectedFiniteCover := comp_isConnectedCover hcov.1 hz
  have hProjMapsTo : MapsTo (A.proj i) V.Ω U.Ω := fun w hw => connectedComponentIn_subset (A.proj i ⁻¹' U.Ω) z hw
  have hCompNonvanishing : V.IsAdmissibleFunction (ψ ∘ A.proj i) := BranchedDomain.IsAdmissibleFunction.comp (hcov.2.2.2.2.2.1 ψ hψ)
  have hLCompLogWeights : V.IsDifferenceOfLogWeights (L ∘ A.proj i) := by
    obtain ⟨B, B', hB, hB', hLEq⟩ := hL
    exact BranchedDomain.IsDifferenceOfLogWeights.comp ⟨B ∘ A.proj i, B' ∘ A.proj i, hcov.2.2.2.2.1 B hB, hcov.2.2.2.2.1 B' hB',
      by rw [hLEq]; rfl⟩
  obtain ⟨r, hr, hRSpec⟩ := components n i X A U z hMap hz
  set η' : ℝ := η / (3 * (n + 1).factorial) with hEtaPrimeDef
  have hEtaPrimePos : 0 < η' := by positivity
  have hStarEventually := star n c μ t i X A U ψ V (L ∘ A.proj i) hbound hVAdmissible hProjMapsTo rfl hCompNonvanishing hLCompLogWeights hμ ht hCov η' hEtaPrimePos
  have hw : L ∘ A.proj i - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + (((c : ℝ) + 1) / t) • V.α = φ ∘ A.proj i := rfl
  have hLocalEstimates2 := hSetup.local_estimates n X (A.recursiveStep i) U (A.proj i) _ φ hMap (hLevelSpec4 (n + 1) U) hφt
  have hPhiProp := (hRSpec φ hφt).1
  filter_upwards [hStarEventually, eventually_ge_atTop i] with j hj hij
  obtain ⟨-, -, -, -, -, hLevelCompat⟩ := levels X A j
  have hLCompProj : (L ∘ A.proj i) ∘ A.exists_power_series_correction hij = L ∘ A.proj j := by
    rw [Function.comp_assoc, (hLevelCompat i hij).1]
  have hStarJ := hj hij
  rw [hLCompProj, hw] at hStarJ
  have hdim := (hRSpec L hLNonvanishing).2 j hij
  have hidx : (A.N j).relIndex (A.N i) * (A.N i).index = (A.N j).index :=
    Subgroup.relIndex_mul_index (A.anti hij)
  have hF : (0 : ℝ) < (n + 1).factorial := by positivity
  have hFactMulEtaPrime : ((n + 1).factorial : ℝ) * η' = η / 3 := by
    rw [hEtaPrimeDef]
    field_simp
  have hK0 : 0 ≤ ((n + 1).factorial : ℝ) * K := by positivity
  have hD : (dim ((U.pull (A.proj j)).boundedStepPoints (L ∘ A.proj j)) : ℝ) ≤
      r * dim ((V.pull (A.exists_power_series_correction hij)).boundedStepPoints (L ∘ A.proj j)) := by exact_mod_cast hdim
  have hRLeIndex : (r : ℝ) ≤ (A.N i).index := by exact_mod_cast hr
  calc ((n + 1).factorial * dim ((U.pull (A.proj j)).boundedStepPoints (L ∘ A.proj j)) : ℝ)
      ≤ (n + 1).factorial * (r * dim ((V.pull (A.exists_power_series_correction hij)).boundedStepPoints (L ∘ A.proj j))) :=
        mul_le_mul_of_nonneg_left hD hF.le
    _ ≤ (n + 1).factorial * (r * ((A.N j).relIndex (A.N i) * (K * V.volume3 (φ ∘ A.proj i) + η'))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hStarJ (Nat.cast_nonneg r)) hF.le
    _ = (A.N j).relIndex (A.N i) * (((n + 1).factorial * K) * (r * V.volume3 (φ ∘ A.proj i)) +
        r * ((n + 1).factorial * η')) := by ring
    _ ≤ (A.N j).relIndex (A.N i) * (((n + 1).factorial * K) * ((A.N i).index * U.volume3 φ) +
        (A.N i).index * (η / 3)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
        · exact mul_le_mul_of_nonneg_left (hPhiProp.trans hLocalEstimates2) hK0
        · rw [hFactMulEtaPrime]
          exact mul_le_mul_of_nonneg_right hRLeIndex (by positivity)
    _ = ((A.N j).relIndex (A.N i) * (A.N i).index : ℕ) * ((n + 1).factorial * K * U.volume3 φ + η / 3) := by
        push_cast
        ring
    _ ≤ (A.N j).index * (U.volume3 (L - (1 / 2 : ℝ) • ψ) + η) := by
        rw [hidx]
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end ArithmeticCore.MilnorWood2.Core
