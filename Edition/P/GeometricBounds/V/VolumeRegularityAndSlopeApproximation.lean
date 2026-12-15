/- Reading edition
Represents finite weight families using common generators and approximates volume
derivatives by scaled generic line degrees to establish local Lipschitz continuity and
monotonicity.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly

noncomputable section

open Set Filter Topology

namespace ArithmeticCore.MilnorWood2.Normalization2

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma generator_of_cover_change {U V : BranchedDomain X n} {J : X → ℂ} (hV : U.IsLeadingScaledAuto V J) {B : X → ℝ}
    (hB : U.IsLogSumOfSquares B) : V.IsLogSumOfSquares B := by
  obtain ⟨r, W, hW, hpos⟩ := hB
  obtain ⟨h, -, hVProp, -⟩ := hV.2.2.1
  refine ⟨r, W, fun i => hV.2.2.2.1 _ (hW i), fun x hx => hpos x ?_⟩
  rw [hVProp] at hx
  exact hx.1

private lemma exists_weight_generators_with_alpha {U : BranchedDomain X n} (hα : U.IsLogSumOfSquares U.α) {ι : Type} [Fintype ι]
    (Φ : ι → X → ℝ) (hΦ : ∀ i, U.IsAdmissibleFunction (Φ i)) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (k₀ : κ) (F : κ → X → ℝ) (c : ι → κ → ℝ),
      (∀ k, U.IsLogSumOfSquares (F k)) ∧ F k₀ = U.α ∧ ∀ i, Φ i = ∑ k, c i k • F k := by
  classical
  choose l hl using fun i => (Finsupp.mem_span_iff_linearCombination ℝ _ _).1 (hΦ i)
  let T := Finset.univ.biUnion fun i => (l i).support
  refine ⟨Option T, inferInstance, inferInstance, none, fun k => k.elim U.α fun g => g.1.1,
    fun i k => k.elim 0 fun g => l i g.1, ?_, rfl, fun i => ?_⟩
  · rintro (_ | g)
    · exact hα
    · exact g.1.2
  · rw [Fintype.sum_option]
    simp only [Option.elim, zero_smul, zero_add]
    rw [Finset.sum_coe_sort T (fun g => l i g • g.1), ← hl i, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset (l i) (Finset.subset_biUnion_of_mem (fun i => (l i).support)
        (Finset.mem_univ i)) (fun g a => a • (g : X → ℝ)) (fun _ _ => zero_smul _ _)]

private lemma generic_line_degree_sum_smul (hInput17 : DegreeLinearityAndAsymptotics) {V : BranchedDomain X (n + 1)} (hV : V.IsFiniteCover) {κ : Type} [Fintype κ]
    (F : κ → X → ℝ) (hF : ∀ k, V.IsAdmissibleFunction (F k)) (a : κ → ℝ) :
    V.genericLineDegree (∑ k, a k • F k) = ∑ k, a k * V.genericLineDegree (F k) := by
  classical
  have hL := (hInput17 n X V hV).1
  have hSumNonvanish : ∀ s : Finset κ, V.IsAdmissibleFunction (∑ k ∈ s, a k • F k) := fun s =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hF k)
  suffices h : ∀ s : Finset κ, V.genericLineDegree (∑ k ∈ s, a k • F k) = ∑ k ∈ s, a k * V.genericLineDegree (F k) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (hL 0 (Submodule.zero_mem _)).2.1 0
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk,
      (hL _ (Submodule.smul_mem _ _ (hF k))).2.2 _ (hSumNonvanish s), (hL _ (hF k)).2.1, ih]

omit [TopologicalSpace X] in
private lemma sum_smul_add_single {κ : Type} [Fintype κ] [DecidableEq κ] (F : κ → X → ℝ) (y : κ → ℝ) (k : κ)
    (t : ℝ) : ∑ j, (y + Pi.single k t : κ → ℝ) j • F j = ∑ j, y j • F j + t • F k := by
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
  simp

private lemma volume_lipschitz_gradient_closure (hVolume4 : VolumeAndEffectivityProperties) (hSB : ImportedVolumeSlopeBound) (hApprox66 : VolumeApproximationByCoverDegree) (hTangent10 : LocalLipschitzAndGradientClosure)
    {U : BranchedDomain X (n + 1)} (hU : U.IsConnectedFiniteCover) {κ : Type} [Fintype κ] [DecidableEq κ] (k₀ : κ)
    (F : κ → X → ℝ) (hF : ∀ k, U.IsLogSumOfSquares (F k)) (hk₀ : F k₀ = U.α) :
    LocallyLipschitz (fun y : κ → ℝ => U.volume3 (∑ k, y k • F k)) ∧
      ∀ y, 0 < U.volume3 (∑ k, y k • F k) → DifferentiableAt ℝ (fun y : κ → ℝ => U.volume3 (∑ k, y k • F k)) y →
        (fun k => fderiv ℝ (fun y : κ → ℝ => U.volume3 (∑ k, y k • F k)) y (Pi.single k 1)) ∈
          closure {b | ∃ (V : BranchedDomain X (n + 1)) (J : X → ℂ) (c : ℝ), 0 < c ∧ U.IsLeadingScaledAuto V J ∧
            b = fun k => c * V.genericLineDegree (F k)} := by
  have hSumNonvanish : ∀ y : κ → ℝ, U.IsAdmissibleFunction (∑ k, y k • F k) := fun y =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (hF k))
  have hScaleMono : ∀ (y : κ → ℝ) (k : κ) (t : ℝ), 0 ≤ t →
      U.volume3 (∑ j, y j • F j) ≤ U.volume3 (∑ j, (y + Pi.single k t : κ → ℝ) j • F j) := by
    intro y k t ht
    have hL := hVolume4 n X U _ hU (hSumNonvanish y)
    rw [sum_smul_add_single]
    exact hL.2.2.2.1 (F k) (Submodule.subset_span (hF k)) (hL.2.2.2.2.1 (F k) (hF k)) t ht
  have hmono : Monotone fun y : κ → ℝ => U.volume3 (∑ k, y k • F k) := by
    intro y y' hyy'
    have h : ∀ s : Finset κ, U.volume3 (∑ j, y j • F j) ≤
        U.volume3 (∑ j, (y + ∑ k ∈ s, Pi.single k ((y' - y) k)) j • F j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, show y + (Pi.single a ((y' - y) a) + ∑ k ∈ s, Pi.single k ((y' - y) k)) =
          (y + ∑ k ∈ s, Pi.single k ((y' - y) k)) + Pi.single a ((y' - y) a) by abel]
        exact ih.trans (hScaleMono _ a _ (sub_nonneg.2 (hyy' a)))
    simpa [Finset.univ_sum_single] using h Finset.univ
  refine hTangent10 κ k₀ _ _ (fun y => (hVolume4 n X U _ hU (hSumNonvanish y)).1) hmono (fun y => ?_) (fun y hy ε hε => ?_)
  · simpa only [sum_smul_add_single, hk₀] using (hVolume4 n X U _ hU (hSumNonvanish y)).2.2.1
  · obtain ⟨V, l, hl, hVSub, hvol⟩ := hApprox66 n X U _ hU (hSumNonvanish y) hy ε hε
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    refine ⟨fun i => (n + 1) * V.genericLineDegree (F i) / (l : ℝ) ^ n,
      ⟨V, hVSub.1.choose, (n + 1) / (l : ℝ) ^ n, by positivity, hVSub.1.choose_spec, by
        funext i; ring⟩, fun i t => ?_⟩
    have hs := hSB n X U V (∑ k, y k • F k + ε • U.α) (F i) l t hU
      (Submodule.add_mem _ (hSumNonvanish y) (Submodule.smul_mem _ _ (hk₀ ▸ Submodule.subset_span (hF k₀)))) (hF i) hl'
      hVSub
    have hNormLeVol : U.volume3 (∑ k, y k • F k) ≤ V.indexWeight / (l : ℝ) ^ (n + 1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    rw [sum_smul_add_single, sum_smul_add_single, hk₀]
    linarith

theorem volume_lipschitz_monotonicity_step : VolumeLipschitzMonotonicityStep := by
  intro hBase hVolume4 hInput17 hSB hApprox66 hTangent10 hFormEstimate2 n X ι _ _ U B hU hB
  have hα : U.IsLogSumOfSquares U.α := (hBase.hData27 (n + 1) X U hU.1).2.2.2.2.2.2.1
  constructor
  · classical
    obtain ⟨κ, _, _, k₀, F, c, hF, hk₀, hc⟩ := exists_weight_generators_with_alpha hα B hB
    let A : (ι → ℝ) →L[ℝ] (κ → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.of fun k i => c i k))
    have hA : (fun x : ι → ℝ => U.volume3 (∑ i, x i • B i)) = (fun y : κ → ℝ => U.volume3 (∑ k, y k • F k)) ∘ A := by
      funext x
      simp only [Function.comp_apply, A, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
        Matrix.mulVec, dotProduct, Matrix.of_apply]
      congr 1
      simp only [hc, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    rw [hA]
    exact (volume_lipschitz_gradient_closure hVolume4 hSB hApprox66 hTangent10 hU k₀ F hF hk₀).1.comp A.lipschitzWith.locallyLipschitz
  · intro φ β hφ hβ hPhiBeta
    obtain ⟨κ, _, _, k₀, F, c, hF, hk₀, hc⟩ :=
      exists_weight_generators_with_alpha hα ![φ, β] (fun i => by fin_cases i <;> assumption)
    obtain ⟨hDProp2, hDBound⟩ := volume_lipschitz_gradient_closure hVolume4 hSB hApprox66 hTangent10 hU k₀ F hF hk₀
    have hφ' : φ = ∑ k, c 0 k • F k := by simpa using hc 0
    have hβ' : β = ∑ k, c 1 k • F k := by simpa using hc 1
    have hSumNonvanish : ∀ y : κ → ℝ, U.IsAdmissibleFunction (∑ k, y k • F k) := fun y =>
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (hF k))
    have key := hFormEstimate2 κ (fun y : κ → ℝ => U.volume3 (∑ k, y k • F k)) (c 1) hDProp2
      (fun y => (hVolume4 n X U _ hU (hSumNonvanish y)).1) (fun y hy hd => ?_) (c 0) 1 zero_le_one
    · simpa [hφ', hβ', add_smul, Finset.sum_add_distrib] using key
    have hD := hDBound y hy hd
    set D := {b | ∃ (V : BranchedDomain X (n + 1)) (J : X → ℂ) (a : ℝ), 0 < a ∧ U.IsLeadingScaledAuto V J ∧
      b = fun k => a * V.genericLineDegree (F k)}
    have hH : IsClosed {b : κ → ℝ | 0 ≤ ∑ k, c 1 k * b k} :=
      isClosed_le continuous_const (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k))
    have hDHalfSpace : D ⊆ {b : κ → ℝ | 0 ≤ ∑ k, c 1 k * b k} := by
      rintro b ⟨V, J, a, ha, hch, rfl⟩
      show 0 ≤ ∑ k, c 1 k * (a * V.genericLineDegree (F k))
      rw [show ∑ k, c 1 k * (a * V.genericLineDegree (F k)) = a * ∑ k, c 1 k * V.genericLineDegree (F k) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring,
        ← generic_line_degree_sum_smul hInput17 hch.1 F (fun k => Submodule.subset_span (generator_of_cover_change hch (hF k))) (c 1), ← hβ']
      exact mul_nonneg ha.le (hPhiBeta V J hch)
    have h1 := closure_minimal hDHalfSpace hH hD
    have hc1 : c 1 = ∑ k, c 1 k • Pi.single k (1 : ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hc1, map_sum]
    simpa [mul_comm] using h1

end ArithmeticCore.MilnorWood2.Normalization2
