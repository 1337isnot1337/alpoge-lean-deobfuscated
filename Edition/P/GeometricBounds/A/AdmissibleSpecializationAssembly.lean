/- Reading edition
Combines binomial ratio limits, continuity of volume under energy shifts, and pullback
stability of independence and root conditions to assemble the admissible specialization
step.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly

noncomputable section

open Filter Topology

namespace ArithmeticCore.MilnorWood2.Normalization2
open Hyperbolic2 (ComplexVec)

private lemma mem_weight_span_of_weight_difference {X : Type} [TopologicalSpace X] {n : ℕ} {U : BranchedDomain X n} {φ : X → ℝ}
    (h : U.IsDifferenceOfLogWeights φ) : U.IsAdmissibleFunction φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma normalized_choose_bounds (n μ : ℕ) (hμ : 0 < μ) :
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

private lemma tendsto_normalized_choose (n : ℕ) :
    Tendsto (fun μ : ℕ => ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1))) atTop
      (𝓝 1) := by
  have hTendstoOne : Tendsto (fun μ : ℕ => (1 + (n : ℝ) / μ) ^ (n + 1)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).const_add 1).pow (n + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hTendstoOne ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (normalized_choose_bounds n μ hμ).1
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (normalized_choose_bounds n μ hμ).2

private lemma volume_tendsto_energy_shift (hCover2 : VolumeLipschitzAndMonotonicity) (hSpanCond : ConfigurationWeightAndCoverFacts) {X : Type} [TopologicalSpace X]
    {n d : ℕ} (U : BranchedDomain X (n + 1)) (y : X → ComplexVec (d + 2)) (L : X → ℝ) (hU : U.IsConnectedFiniteCover) (hy : U.IsNormalizedConfiguration y)
    (hL : U.IsDifferenceOfLogWeights L) :
    Tendsto (fun t : ℝ => U.volume3 (L - (1 / 2 - t) • energy y)) (𝓝 0) (𝓝 (U.volume3 (L - (1 / 2 : ℝ) • energy y))) := by
  have hψ : U.IsAdmissibleFunction (energy y) := Submodule.subset_span (hSpanCond (n + 1) d X U y hU.1 hy).1
  have hLMem : U.IsAdmissibleFunction L := mem_weight_span_of_weight_difference hL
  have hB : ∀ k, U.IsAdmissibleFunction ((![L, energy y] : Fin 2 → X → ℝ) k) := by
    intro k
    fin_cases k
    exacts [hLMem, hψ]
  have hlip := (hCover2 n X (Fin 2) U ![L, energy y] hU hB).1
  have hContVec : Continuous fun t : ℝ => (![1, t - 1 / 2] : Fin 2 → ℝ) := by
    refine continuous_pi fun k => ?_
    fin_cases k <;> simp <;> fun_prop
  have key : (fun t : ℝ => U.volume3 (L - (1 / 2 - t) • energy y)) =
      (fun x : Fin 2 → ℝ => U.volume3 (∑ k, x k • (![L, energy y] : Fin 2 → X → ℝ) k)) ∘ fun t => ![1, t - 1 / 2] := by
    funext t
    simp only [Function.comp, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
    congr 1
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h := (hlip.continuous.comp hContVec).tendsto 0
  rw [← key] at h
  simpa using h

private lemma BranchedDomain.Indep.pull {X X' ι : Type} [TopologicalSpace X] [TopologicalSpace X'] {n e : ℕ}
    {U : BranchedDomain X n} {π : X' → X} (hπ : U.IsCoveringOfDegree π e) (he : 0 < e) {f : ι → X → ℂ} {h : X → ℂ}
    (hf : U.Indep f h) : (U.pull π).Indep (fun i z => f i (π z)) (fun z => h (π z)) := by
  intro Q hQ
  obtain ⟨x, hx, hhx, hQx⟩ := hf Q hQ
  have hFiberNonempty : (π ⁻¹' {x}).Nonempty := by
    by_contra hcon
    have hcard := hπ.2 x hx
    rw [Set.not_nonempty_iff_eq_empty.1 hcon, Set.encard_empty] at hcard
    exact he.ne' (by exact_mod_cast hcard.symm)
  obtain ⟨z, hz⟩ := hFiberNonempty
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
  refine ⟨z, ?_, ?_, ?_⟩
  · show π z ∈ U.Ω
    rw [hz]
    exact hx
  · show h (π z) ≠ 0
    rw [hz]
    exact hhx
  · simpa only [hz] using hQx

private lemma HasRegularDifferenceRoots.pull (hcover : CoverPullbackProperties) {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    {n d e m : ℕ} {U : BranchedDomain X n} {π : X' → X} (hU : U.IsFiniteCover) (hπ : U.IsCoveringOfDegree π e) {y : X → ComplexVec d}
    (hy : HasRegularDifferenceRoots U y m) : HasRegularDifferenceRoots (U.pull π) (y ∘ π) m := by
  intro i j hij
  obtain ⟨r, hr, hrx⟩ := hy i j hij
  exact ⟨r ∘ π, (hcover n X X' U π e hU hπ).2.2.2.1 r hr, fun z hz => hrx (π z) hz⟩

theorem admissible_specialization_step : AdmissibleSpecializationStep := by
  intro hAddLaws hTower _ local_estimates hFinalBound hAuxExists exists_symmetry_scaling_by_root star_consequence n d m₀ X ι _ _ U y b L hMap hopen hSpanCond hind hint η hη
  obtain ⟨E, hE⟩ := hTower d
  have hMuEv : ∀ᶠ μ : ℕ in atTop, 0 < μ ∧ ∀ i, ((n + 1).factorial : ℝ) *
      (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) * U.volume3 (L i - (1 / 2 : ℝ) • energy y) <
        U.volume3 (L i - (1 / 2 : ℝ) • energy y) + η / 3 := by
    refine (eventually_gt_atTop 0).and (eventually_all.2 fun i => ?_)
    have h := (tendsto_normalized_choose n).mul_const (U.volume3 (L i - (1 / 2 : ℝ) • energy y))
    rw [one_mul] at h
    exact h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨μ, hμ, hMuBound⟩ := hMuEv.exists
  set K : ℝ := ((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)
  have hK1 : 1 ≤ ((n + 1).factorial : ℝ) * K := (normalized_choose_bounds n μ hμ).1
  have hK0 : K ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at hK1
    linarith
  obtain ⟨δ, hδ, hDeltaEq⟩ : ∃ δ > (0 : ℝ), ((n + 1).factorial : ℝ) * K * δ = η / 3 :=
    ⟨η / (3 * (((n + 1).factorial : ℝ) * K)), div_pos hη (by linarith), by field_simp⟩
  have hMEv : ∀ᶠ m : ℕ in atTop, m₀ < m ∧ ∀ i, U.volume3 (L i - (1 / 2 - ((μ : ℝ) + 1) / m) • energy y) <
      U.volume3 (L i - (1 / 2 : ℝ) • energy y) + δ := by
    refine (eventually_gt_atTop m₀).and (eventually_all.2 fun i => ?_)
    have h := (volume_tendsto_energy_shift hFinalBound hAuxExists U y (L i) hMap hSpanCond (hint i)).comp
      (tendsto_const_div_atTop_nhds_zero_nat ((μ : ℝ) + 1))
    exact h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨m, hm₀, hMBound⟩ := hMEv.exists
  have hm : 0 < m := by omega
  obtain ⟨X₁, inst₁, π₁, e₁, he₁, hPiSpec, hCoverGeom, hCoverAux6, hCoverSpec, hCoverConclusion⟩ := exists_symmetry_scaling_by_root (n + 1) d m X U y hMap hopen hSpanCond hm
  obtain ⟨hψ, -, -, -, -, hAuxSpec⟩ := hAuxExists (n + 1) d X U y hMap.1 hSpanCond
  obtain ⟨hPullFirst, hGeoRight2⟩ := hAuxSpec X₁ π₁ e₁ hPiSpec hCoverGeom
  obtain ⟨-, -, -, -, hCoverPull, -, -, -, -, hcomp⟩ := hAddLaws.cover (n + 1) X X₁ U π₁ e₁ hMap.1 hPiSpec
  have hPullIndep : (U.pull π₁).Indep (fun k x => (y ∘ π₁) x (b k)) 1 := BranchedDomain.Indep.pull hPiSpec he₁ hind
  have hPullL : ∀ i, (U.pull π₁).IsDifferenceOfLogWeights (L i ∘ π₁) := by
    intro i
    obtain ⟨B, B', hB, hB', h⟩ := hint i
    exact ⟨B ∘ π₁, B' ∘ π₁, hCoverPull B hB, hCoverPull B' hB', by rw [h]; rfl⟩
  set η' : ℝ := η / (3 * (n + 1).factorial) with hEtaPrimeDef
  have hEtaPrimePos : 0 < η' := by positivity
  obtain ⟨j, hj⟩ := (eventually_all.2 fun i => star_consequence n d μ m E X₁ (U.pull π₁) (y ∘ π₁) b (L i ∘ π₁) hE hCoverAux6
    hPullFirst hPullIndep (hPullL i) hμ hm hCoverConclusion η' hEtaPrimePos).exists
  obtain ⟨-, -, -, -, hPullAuxSpec, -⟩ := hAuxExists (n + 1) d X₁ (U.pull π₁) (y ∘ π₁) hCoverAux6.1 hPullFirst
  have hExistAux2 := (hPullAuxSpec (E j)).2
  refine ⟨(E j).Over (y ∘ π₁), inferInstance, π₁ ∘ (E j).proj (y ∘ π₁), (E j).deg * e₁, m,
    Nat.mul_pos (E j).deg_pos he₁, hm₀, hcomp _ _ _ hExistAux2, hGeoRight2 (E j) hCoverSpec,
    HasRegularDifferenceRoots.pull hAddLaws.cover hCoverAux6.1 hExistAux2 hCoverConclusion, fun i => ?_⟩
  set c : ℝ := 1 / 2 - ((μ : ℝ) + 1) / m
  have hSubMem : U.IsAdmissibleFunction (L i - c • energy y) :=
    Submodule.sub_mem _ (mem_weight_span_of_weight_difference (hint i)) (Submodule.smul_mem _ c (Submodule.subset_span hψ))
  have hcover : (U.pull π₁).volume3 (L i ∘ π₁ - c • energy (y ∘ π₁)) ≤ e₁ * U.volume3 (L i - c • energy y) :=
    local_estimates n X X₁ U π₁ e₁ (L i - c • energy y) hMap hPiSpec hSubMem
  have h1 : (dim ((U.pull (π₁ ∘ (E j).proj (y ∘ π₁))).boundedStepPoints (L i ∘ (π₁ ∘ (E j).proj (y ∘ π₁)))) : ℝ) ≤
      (E j).deg * (K * (U.pull π₁).volume3 (L i ∘ π₁ - c • energy (y ∘ π₁)) + η') := hj i
  have hF : (0 : ℝ) < (n + 1).factorial := by positivity
  have hD : (0 : ℝ) ≤ (E j).deg := by positivity
  have he : (1 : ℝ) ≤ e₁ := by exact_mod_cast he₁
  have hFactMulEtaPrime : ((n + 1).factorial : ℝ) * η' = η / 3 := by
    rw [hEtaPrimeDef]
    field_simp
  have hW : ((n + 1).factorial : ℝ) * K * (U.pull π₁).volume3 (L i ∘ π₁ - c • energy (y ∘ π₁)) ≤
      e₁ * (U.volume3 (L i - (1 / 2 : ℝ) • energy y) + 2 * η / 3) :=
    calc ((n + 1).factorial : ℝ) * K * (U.pull π₁).volume3 (L i ∘ π₁ - c • energy (y ∘ π₁))
        ≤ ((n + 1).factorial : ℝ) * K * (e₁ * U.volume3 (L i - c • energy y)) :=
          mul_le_mul_of_nonneg_left hcover (by linarith)
      _ = e₁ * (((n + 1).factorial : ℝ) * K * U.volume3 (L i - c • energy y)) := by ring
      _ ≤ e₁ * (((n + 1).factorial : ℝ) * K * (U.volume3 (L i - (1 / 2 : ℝ) • energy y) + δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hMBound i).le (by linarith)) (by linarith)
      _ = e₁ * (((n + 1).factorial : ℝ) * K * U.volume3 (L i - (1 / 2 : ℝ) • energy y) + η / 3) := by
          rw [mul_add, hDeltaEq]
      _ ≤ e₁ * (U.volume3 (L i - (1 / 2 : ℝ) • energy y) + 2 * η / 3) :=
          mul_le_mul_of_nonneg_left (by linarith [hMuBound i]) (by linarith)
  calc ((n + 1).factorial : ℝ) * (dim ((U.pull (π₁ ∘ (E j).proj (y ∘ π₁))).boundedStepPoints (L i ∘ (π₁ ∘ (E j).proj (y ∘ π₁)))) : ℝ)
      ≤ ((n + 1).factorial : ℝ) * ((E j).deg * (K * (U.pull π₁).volume3 (L i ∘ π₁ - c • energy (y ∘ π₁)) + η')) :=
        mul_le_mul_of_nonneg_left h1 hF.le
    _ = (E j).deg * (((n + 1).factorial : ℝ) * K * (U.pull π₁).volume3 (L i ∘ π₁ - c • energy (y ∘ π₁)) +
        ((n + 1).factorial : ℝ) * η') := by ring
    _ ≤ (E j).deg * (e₁ * (U.volume3 (L i - (1 / 2 : ℝ) • energy y) + 2 * η / 3) + e₁ * (η / 3)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add hW ?_) hD
        rw [hFactMulEtaPrime]
        exact le_mul_of_one_le_left (by linarith) he
    _ = (((E j).deg * e₁ : ℕ) : ℝ) * (U.volume3 (L i - (1 / 2 : ℝ) • energy y) + η) := by
        push_cast
        ring

end ArithmeticCore.MilnorWood2.Normalization2
