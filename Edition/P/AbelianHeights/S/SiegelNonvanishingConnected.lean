/- Reading edition
Proves the nonvanishing set of a line-differentiable function on a convex open subset of
the Siegel space is preconnected, by joining points with broken segments avoiding
countably many zeros.
-/

module
public import P.AbelianHeights.W.WeightedThetaAnalyticStatements
import Mathlib

public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex Set Filter Topology
open scoped Convex

private lemma eventually_posDef2 {X : Type*} [TopologicalSpace X] {n : Type*} [Fintype n]
    {f : X → Matrix n n ℝ} (hf : Continuous f) (hs : ∀ x, (f x).IsSymm) {x₀ : X}
    (h₀ : (f x₀).PosDef) : ∀ᶠ x in 𝓝 x₀, (f x).PosDef := by
  have hK : IsCompact (Metric.sphere (0 : n → ℝ) 1) := isCompact_sphere 0 1
  have hq : Continuous fun p : X × (n → ℝ) => p.2 ⬝ᵥ f p.1 *ᵥ p.2 :=
    continuous_snd.dotProduct ((hf.comp continuous_fst).matrix_mulVec continuous_snd)
  have key : ∀ᶠ x in 𝓝 x₀, ∀ v ∈ Metric.sphere (0 : n → ℝ) 1, 0 < v ⬝ᵥ f x *ᵥ v := by
    refine hK.eventually_forall_of_forall_eventually fun v hWitness => ?_
    have hVNeZero : v ≠ 0 := by
      rintro rfl
      simp at hWitness
    have hpos : 0 < v ⬝ᵥ f x₀ *ᵥ v := by simpa using h₀.dotProduct_mulVec_pos hVNeZero
    exact (hq.tendsto (x₀, v)).eventually (lt_mem_nhds hpos)
  filter_upwards [key] with x hx
  refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun v hWitness => ?_⟩
  · change (f x)ᴴ = f x
    rw [conjTranspose_eq_transpose_of_trivial]
    exact hs x
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hWitness
  have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : n → ℝ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have h := hx _ hu
  rw [smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h
  have hi : 0 < ‖v‖⁻¹ := inv_pos.2 hn
  have h' := (pos_iff_pos_of_mul_pos ((pos_iff_pos_of_mul_pos h).1 hi)).1 hi
  simpa using h'

private lemma mem_positiveImaginarySymmetricPart4 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (h : sourceSiegel τ) :
    τ ∈ positiveImaginarySymmetricPart g := by
  unfold sourceSiegel at h
  change ((τ + τᵀ).map Complex.im).PosDef
  rw [h.1.eq]
  have hMapEq12 : (τ + τ).map Complex.im = τ.map Complex.im + τ.map Complex.im := by
    ext i j
    simp
  rw [hMapEq12]
  exact h.2.add h.2

private lemma convex_sourceSiegel (g : ℕ) :
    Convex ℝ {τ : Matrix (Fin g) (Fin g) ℂ | sourceSiegel τ} := by
  intro τ₁ h₁ τ₂ h₂ a b ha hb hab
  simp only [mem_ofPred_eq] at h₁ h₂ ⊢
  unfold sourceSiegel at h₁ h₂ ⊢
  refine ⟨(h₁.1.smul a).add (h₂.1.smul b), ?_⟩
  have hMapEq12 : (a • τ₁ + b • τ₂).map Complex.im =
      a • τ₁.map Complex.im + b • τ₂.map Complex.im := by
    ext i j
    simp
  rw [hMapEq12]
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    subst hab
    simpa using h₂.2
  · exact (h₁.2.smul ha').add_posSemidef (h₂.2.posSemidef.smul hb)

private lemma isOpen_segment_params_siegel {g : ℕ} {x y : Matrix (Fin g) (Fin g) ℂ} (hx : x.IsSymm)
    (hy : y.IsSymm) {V : Set (Matrix (Fin g) (Fin g) ℂ)} (hV : IsOpen V) :
    IsOpen {t : ℂ | x + t • (y - x) ∈ V ∧ sourceSiegel (x + t • (y - x))} := by
  have hL : Continuous fun t : ℂ => x + t • (y - x) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hsymm : ∀ t : ℂ, (x + t • (y - x)).IsSymm := fun t => hx.add ((hy.sub hx).smul t)
  rw [isOpen_iff_mem_nhds]
  rintro t ⟨htV, htS⟩
  unfold sourceSiegel at htS
  have h₁ : ∀ᶠ s in 𝓝 t, x + s • (y - x) ∈ V :=
    hL.continuousAt.preimage_mem_nhds (hV.mem_nhds htV)
  have h₂ : ∀ᶠ s in 𝓝 t, ((x + s • (y - x)).map Complex.im).PosDef :=
    eventually_posDef2 (hL.matrix_map continuous_im) (fun s => (hsymm s).map _) htS.2
  filter_upwards [h₁, h₂] with s hs₁ hs₂
  exact ⟨hs₁, hsymm s, hs₂⟩

private lemma convex_segment_params_siegel {g : ℕ} (x y : Matrix (Fin g) (Fin g) ℂ)
    {V : Set (Matrix (Fin g) (Fin g) ℂ)} (hV : Convex ℝ V) :
    Convex ℝ {t : ℂ | x + t • (y - x) ∈ V ∧ sourceSiegel (x + t • (y - x))} := by
  intro t₁ ht₁ t₂ ht₂ a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  have key : x + (a • t₁ + (1 - a) • t₂) • (y - x) =
      a • (x + t₁ • (y - x)) + (1 - a) • (x + t₂ • (y - x)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      Complex.real_smul]
    push_cast
    ring
  change x + (a • t₁ + (1 - a) • t₂) • (y - x) ∈ V ∧
    sourceSiegel (x + (a • t₁ + (1 - a) • t₂) • (y - x))
  rw [key]
  exact ⟨hV ht₁.1 ht₂.1 ha hb hab, convex_sourceSiegel g ht₁.2 ht₂.2 ha hb hab⟩

private lemma countable_zeros_of_ne_zero {W : Set ℂ} (hOpen15 : IsOpen W) (hConvex5 : Convex ℝ W) {h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h W) {z₀ : ℂ} (hz₀ : z₀ ∈ W) (hNonzero : h z₀ ≠ 0) :
    {t | t ∈ W ∧ h t = 0}.Countable := by
  have ha : AnalyticOnNhd ℂ h W := hd.analyticOnNhd hOpen15
  apply IsLindelof.countable (HereditarilyLindelofSpace.isLindelof _)
  rw [discreteTopology_subtype_iff]
  rintro z ⟨hzMem, -⟩
  rcases (ha z hzMem).eventually_eq_zero_or_eventually_ne_zero with h' | h'
  · exact (hNonzero (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hConvex5.isPreconnected hzMem h'
      hz₀)).elim
  · rw [inf_principal_eq_bot]
    filter_upwards [h'] with w hw hEvalW2
    exact hw hEvalW2.2

private lemma linearIndependent_real_and_I (c : ℝ) (hc : c ≠ 0) :
    LinearIndependent ℝ ![(c : ℂ), I] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h₁ := congrArg Complex.re hst
  have h₂ := congrArg Complex.im hst
  simp at h₁ h₂
  exact ⟨by simpa [hc] using h₁, h₂⟩

private lemma exists_broken_path_avoiding_countable {W Z : Set ℂ} (hConvex5 : Convex ℝ W) (hOpen15 : IsOpen W)
    (h₀ : (0 : ℂ) ∈ W) (h₁ : (1 : ℂ) ∈ W) (hDataZ : Z.Countable) (hZeroNotMem : (0 : ℂ) ∉ Z)
    (hOneNotMem2 : (1 : ℂ) ∉ Z) : ∃ m : ℂ, segment ℝ 0 m ∪ segment ℝ m 1 ⊆ W \ Z := by
  have hdisj : ∀ (d : ℝ), d ≠ 0 → ((1 / 2 : ℂ) + (d : ℂ)) ∉ Z →
      Set.Countable {t : ℝ | ([(1 / 2 : ℂ) + (d : ℂ) -[ℝ] (1 / 2 : ℂ) + t • I] ∩ Z).Nonempty} := by
    intro d hd hdSub
    apply countable_ofPred_nonempty_of_disjoint _ (fun t => inter_subset_right) hDataZ
    intro t t' htt'
    apply disjoint_iff_inter_eq_empty.2
    have N : {(1 / 2 : ℂ) + (d : ℂ)} ∩ Z = ∅ := singleton_inter_eq_empty.2 hdSub
    rw [inter_assoc, inter_comm Z, inter_assoc, inter_self, ← inter_assoc, ← subset_empty_iff,
      ← N]
    apply inter_subset_inter_left
    exact (segment_inter_eq_endpoint_of_linearIndependent_of_ne
      (linearIndependent_real_and_I d hd) htt'.symm _).subset
  have hA := hdisj (-(1 / 2)) (by norm_num) (by convert hZeroNotMem using 1; norm_num)
  have hB := hdisj (1 / 2) (by norm_num) (by convert hOneNotMem2 using 1; norm_num)
  have hφ : Continuous fun s : ℝ => (1 / 2 : ℂ) + s • I :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hc : (1 / 2 : ℂ) ∈ W := by
    have := hConvex5 h₀ h₁ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    convert this using 1
    rw [Complex.ext_iff]
    norm_num
  have hU : IsOpen ((fun s : ℝ => (1 / 2 : ℂ) + s • I) ⁻¹' W) := hOpen15.preimage hφ
  have hNonzero : ((fun s : ℝ => (1 / 2 : ℂ) + s • I) ⁻¹' W).Nonempty := ⟨0, by simpa using hc⟩
  obtain ⟨t, ht, htCompl⟩ := ((hA.union hB).dense_compl ℝ).exists_mem_open hU hNonzero
  simp only [mem_compl_iff, mem_union, not_or, mem_ofPred_eq, not_nonempty_iff_eq_empty] at ht
  simp only [mem_preimage] at htCompl
  refine ⟨(1 / 2 : ℂ) + t • I, ?_⟩
  rintro z (hz | hz)
  · refine ⟨hConvex5.segment_subset h₀ htCompl hz, fun hzNotMem3 => ?_⟩
    have hz' : z ∈ [(1 / 2 : ℂ) + ((-(1 / 2) : ℝ) : ℂ) -[ℝ] (1 / 2 : ℂ) + t • I] ∩ Z := by
      refine ⟨?_, hzNotMem3⟩
      convert hz using 2
      norm_num
    rw [ht.1] at hz'
    exact hz'
  · refine ⟨hConvex5.segment_subset htCompl h₁ hz, fun hzNotMem3 => ?_⟩
    have hz' : z ∈ [(1 / 2 : ℂ) + ((1 / 2 : ℝ) : ℂ) -[ℝ] (1 / 2 : ℂ) + t • I] ∩ Z := by
      refine ⟨?_, hzNotMem3⟩
      rw [segment_symm]
      convert hz using 2
      norm_num
    rw [ht.2] at hz'
    exact hz'

theorem siegel_nonvanishing_set_preconnected : siegelNonzeroLocusPreconnected := by
  intro g F hF V hVc hVo
  apply isPreconnected_of_forall_pair
  rintro x ⟨hxV, hxS, hxF⟩ y ⟨hyV, hyS, hyF⟩
  have hxSCopy := hxS
  have hySCopy := hyS
  unfold sourceSiegel at hxSCopy hySCopy
  let W : Set ℂ := {t : ℂ | x + t • (y - x) ∈ V ∧ sourceSiegel (x + t • (y - x))}
  have hOpen15 : IsOpen W := isOpen_segment_params_siegel hxSCopy.1 hySCopy.1 hVo
  have hConvex5 : Convex ℝ W := convex_segment_params_siegel x y hVc
  have hZeroMem : (0 : ℂ) ∈ W := by
    change x + (0 : ℂ) • (y - x) ∈ V ∧ sourceSiegel (x + (0 : ℂ) • (y - x))
    simpa using ⟨hxV, hxS⟩
  have hW₁ : (1 : ℂ) ∈ W := by
    change x + (1 : ℂ) • (y - x) ∈ V ∧ sourceSiegel (x + (1 : ℂ) • (y - x))
    simpa using ⟨hyV, hyS⟩
  have hd : DifferentiableOn ℂ (fun t : ℂ => F (x + t • (y - x))) W := by
    intro t ht
    have hD := hF _ (mem_positiveImaginarySymmetricPart4 ht.2) (y - x)
    have hD' : DifferentiableAt ℂ (fun s : ℂ => F (x + t • (y - x) + s • (y - x)))
        ((fun u : ℂ => u - t) t) := by simpa using hD
    have hsub : DifferentiableAt ℂ (fun u : ℂ => u - t) t := differentiableAt_id.sub_const t
    have hcomp := hD'.comp (f := fun u : ℂ => u - t) t hsub
    have heq : (fun u : ℂ => F (x + u • (y - x))) =
        (fun s : ℂ => F (x + t • (y - x) + s • (y - x))) ∘ (fun u : ℂ => u - t) := by
      funext u
      simp only [Function.comp_apply]
      congr 1
      rw [sub_smul]
      abel
    rw [heq]
    exact hcomp.differentiableWithinAt
  have hDataZ := countable_zeros_of_ne_zero hOpen15 hConvex5 hd hZeroMem (by simpa using hxF)
  obtain ⟨m, hm⟩ := exists_broken_path_avoiding_countable hConvex5 hOpen15 hZeroMem hW₁ hDataZ
    (fun h => hxF (by simpa using h.2)) (fun h => hyF (by simpa using h.2))
  refine ⟨(fun t : ℂ => x + t • (y - x)) '' (segment ℝ 0 m ∪ segment ℝ m 1), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨⟨htV, htS⟩, htNotMem⟩ := hm ht
    exact ⟨htV, htS, fun h => htNotMem ⟨⟨htV, htS⟩, h⟩⟩
  · exact ⟨0, Or.inl (left_mem_segment ℝ 0 m), by simp⟩
  · exact ⟨1, Or.inr (right_mem_segment ℝ m 1), by simp⟩
  · exact (IsPreconnected.union m (right_mem_segment ℝ 0 m) (left_mem_segment ℝ m 1)
      (convex_segment 0 m).isPreconnected (convex_segment m 1).isPreconnected).image _
      (continuous_const.add (continuous_id.smul continuous_const)).continuousOn

end ArithmeticCore.AbelianHeights2
