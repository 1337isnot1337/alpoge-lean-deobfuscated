/- Reading edition
Proves by induction on dimension, slicing by a linear form, that independent sections pull
back along a degree-d cover to at least d·r/kⁿ independent directional sections.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly
import P.GeometricBounds.I.IndependentFamiliesOnSlices

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.Normalization2
open Hyperbolic2 (ComplexVec normSq2)

private def independentCoverSections (n : ℕ) : Prop := ∀ (k r d : ℕ) (X X' : Type) [TopologicalSpace X] [TopologicalSpace X']
  (U : BranchedDomain X n) (π : X' → X) (W : Fin r → X → ℂ), U.IsFiniteCover → U.IsCoveringOfDegree π d → 0 < k → (∀ i, U.IsRegularAlong (W i)) →
  LinearIndependent ℂ (fun i => U.Ω.indicator (W i)) → ∃ (s : ℕ) (F : Fin s → X' → ℂ), d * r ≤ k ^ n * s ∧
    LinearIndependent ℂ F ∧ ∀ j, F j ∈ (U.pull π).weightedBergmanSpace ((U.pull π).singularPolynomialWeight (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * n + 1))


private theorem differentiableOn_dim_zero (f : ComplexVec 0 → ℂ) (O : Set (ComplexVec 0)) : DifferentiableOn ℂ f O := by
  have hf : f = fun _ => f 0 := funext fun y => congrArg f (Subsingleton.elim y 0)
  rw [hf]
  exact differentiableOn_const _

private theorem eq_zero_of_bergman_zero {X : Type} {r : ℕ} {W : Fin r → X → ℂ} {x : X} (h : exists_lattice_matrix_factorization W x = 0) (i : Fin r) :
    W i x = 0 := by
  unfold exists_lattice_matrix_factorization normSq2 at h
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖W j x‖)).1 h i (Finset.mem_univ i)
  simpa using this

private theorem independentCoverSections_zero : independentCoverSections 0 := by
  classical
  intro k r d X X' _ _ U π W hU hπ hk hW hind
  have hOmegaFinite : U.Ω.Finite := by
    have hBase84 : U.stableLead 0 = U.Ω := by
      ext x
      simp [BranchedDomain.stableLead, Subsingleton.elim (U.p x) 0]
    rw [← hBase84]
    exact hU.2.2.2 0
  set S : Finset X := hOmegaFinite.toFinset.filter (fun x => exists_lattice_matrix_factorization W x ≠ 0) with hS
  have hSubOmega : ∀ x ∈ S, x ∈ U.Ω := fun x hx => by
    simp only [hS, Finset.mem_filter, Set.Finite.mem_toFinset] at hx
    exact hx.1
  have hr : r ≤ S.card := by
    have hli : LinearIndependent ℂ (fun i (x : S) => W i x) := by
      rw [Fintype.linearIndependent_iff] at hind ⊢
      intro g hg
      apply hind g
      funext y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      by_cases hy : y ∈ U.Ω
      · by_cases hy' : exists_lattice_matrix_factorization W y = 0
        · simp [Set.indicator_of_mem hy, eq_zero_of_bergman_zero hy']
        · have hyS : y ∈ S := by simp [hS, hy, hy']
          have := congrFun hg ⟨y, hyS⟩
          simpa [Finset.sum_apply, Set.indicator_of_mem hy] using this
      · simp [Set.indicator_of_notMem hy]
    have := hli.fintype_card_le_finrank
    simpa [Module.finrank_fintype_fun_eq_card] using this
  have hBase84 : ∀ x : S, ∃ e : Fin d → X', Function.Injective e ∧ ∀ i, π (e i) = (x : X) := by
    intro x
    have h := hπ.2 (x : X) (hSubOmega x x.2)
    have hfin : (π ⁻¹' {(x : X)}).Finite := Set.finite_of_encard_eq_coe h
    have hcard : hfin.toFinset.card = d := by
      have := hfin.encard_eq_coe_toFinset_card
      rw [h] at this
      exact_mod_cast this.symm
    let eqv := Finset.equivFinOfCardEq hcard
    refine ⟨fun i => (eqv.symm i).1, fun i j hij => eqv.symm.injective (Subtype.ext hij), fun i => ?_⟩
    exact hfin.mem_toFinset.1 (eqv.symm i).2
  choose e heInjective hSection6 using hBase84
  have hInj42 : Function.Injective (fun p : S × Fin d => e p.1 p.2) := by
    rintro ⟨x, i⟩ ⟨y, j⟩ h
    simp only at h
    have hxy : x = y := Subtype.ext (by rw [← hSection6 x i, ← hSection6 y j, h])
    subst hxy
    rw [heInjective x h]
  have hG : LinearIndependent ℂ (fun p : S × Fin d => fun z : X' => if z = e p.1 p.2 then (1 : ℂ) else 0) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg q
    have := congrFun hg (e q.1 q.2)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Pi.zero_apply] at this
    rw [Finset.sum_eq_single q] at this
    · simpa using this
    · intro b _ hb
      split_ifs with h
      · exact absurd (hInj42 h).symm hb
      · rfl
    · intro h
      exact absurd (Finset.mem_univ q) h
  let eqv := Fintype.equivFin (S × Fin d)
  refine ⟨Fintype.card (S × Fin d), fun j z => if z = e (eqv.symm j).1 (eqv.symm j).2 then 1 else 0, ?_,
    hG.comp _ eqv.symm.injective, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, pow_zero, one_mul]
    rw [mul_comm]
    exact Nat.mul_le_mul_right d hr
  intro j
  set p := eqv.symm j
  set z₀ := e p.1 p.2 with hz₀
  have hPiZeroEq : π z₀ = p.1 := hSection6 p.1 p.2
  have hPiZMem : π z₀ ∈ S := by rw [hPiZeroEq]; exact p.1.2
  refine ⟨fun O σ _ => differentiableOn_dim_zero _ O, fun z hz => ?_, ?_⟩
  · show (if z = z₀ then (1 : ℂ) else 0) = 0
    split_ifs with h
    · exact absurd (h ▸ hSubOmega _ hPiZMem) hz
    · rfl
  set D := (U.pull π).singularPolynomialWeight (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * 0 + 1) z₀ with hD
  have hDNeTop : D ≠ ⊤ := by
    have hpos : 0 < exists_lattice_matrix_factorization (fun i => W i ∘ π) z₀ := by
      have h1 : exists_lattice_matrix_factorization W (π z₀) ≠ 0 := by
        have := hPiZMem
        simp only [hS, Finset.mem_filter] at this
        exact this.2
      have h2 : 0 ≤ exists_lattice_matrix_factorization W (π z₀) := by unfold exists_lattice_matrix_factorization normSq2; positivity
      exact lt_of_le_of_ne h2 (Ne.symm h1)
    simp only [hD, BranchedDomain.singularPolynomialWeight]
    refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_ne_zero ?_ ENNReal.ofReal_ne_top) ?_
    · exact (ENNReal.ofReal_pos.2 hpos).ne'
    · exact ENNReal.ofReal_ne_top
  have hbound : ∀ z, ‖(if z = z₀ then (1 : ℂ) else 0)‖ₑ ^ 2 * (U.pull π).singularPolynomialWeight (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * 0 + 1) z ≤
      if z = z₀ then D else 0 := by
    intro z
    by_cases h : z = z₀
    · subst h
      simp
      exact le_rfl
    · simp [h]
  unfold BranchedDomain.mass2
  calc (∫⁻ ξ, ∑' x : (U.pull π).stableLead ξ, ‖(if (x : X') = z₀ then (1 : ℂ) else 0)‖ₑ ^ 2 *
        (U.pull π).singularPolynomialWeight (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * 0 + 1) x)
      ≤ ∫⁻ _ : ComplexVec 0, D := by
        refine lintegral_mono fun ξ => ?_
        calc _ ≤ ∑' x : (U.pull π).stableLead ξ, (if (x : X') = z₀ then D else 0) :=
              ENNReal.tsum_le_tsum fun x => hbound x
          _ ≤ ∑' z : X', (if z = z₀ then D else 0) :=
              ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (fun z => if z = z₀ then D else 0)
          _ = D := tsum_ite_eq z₀ (fun _ => D)
    _ < ⊤ := by
        rw [lintegral_const, volume_pi, Measure.pi_univ]
        simpa using hDNeTop.lt_top

private theorem slice_isAffinePairCover {n d : ℕ} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    {U : BranchedDomain X (n + 1)} {π : X' → X} (a : ComplexVec (n + 1)) (h : U.IsCoveringOfDegree π d) : (U.slice a).IsCoveringOfDegree π d :=
  ⟨fun x hx => h.1 x hx.1, fun x hx => h.2 x hx.1⟩

private theorem tripleForm_normSq_le {n : ℕ} {X : Type} (U : BranchedDomain X (n + 1)) (a : ComplexVec (n + 1)) (x : X) :
    ‖U.linearForm9 a x‖ ^ 2 ≤ (1 + ∑ i, ‖a i‖) ^ 2 * (1 + normSq2 (U.p x)) := by
  have hN : 0 ≤ normSq2 (U.p x) := Finset.sum_nonneg fun i _ => by positivity
  set R := √(1 + normSq2 (U.p x)) with hRDef
  have hR1 : 1 ≤ R := Real.one_le_sqrt.2 (by linarith)
  have hp : ∀ j, ‖U.p x j‖ ≤ R := fun j => by
    rw [Real.le_sqrt (norm_nonneg _) (by linarith)]
    have : ‖U.p x j‖ ^ 2 ≤ normSq2 (U.p x) :=
      Finset.single_le_sum (f := fun i => ‖U.p x i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)
    linarith
  have hT : ∑ i : Fin n, ‖a i.succ‖ * ‖U.p x i.succ‖ ≤ (∑ i : Fin n, ‖a i.succ‖) * R := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp _) (norm_nonneg _)
  have ha0 : ‖a 0‖ ≤ ‖a 0‖ * R := le_mul_of_one_le_right (norm_nonneg _) hR1
  have hNormLe : ‖U.linearForm9 a x‖ ≤ (1 + ∑ i, ‖a i‖) * R := by
    unfold BranchedDomain.linearForm9
    have h1 : ‖U.p x 0 - (a 0 + ∑ i : Fin n, a i.succ * U.p x i.succ)‖ ≤
        ‖U.p x 0‖ + (‖a 0‖ + ∑ i : Fin n, ‖a i.succ‖ * ‖U.p x i.succ‖) := by
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add le_rfl ?_)))
      exact (norm_sum_le _ _).trans (le_of_eq (by simp))
    rw [Fin.sum_univ_succ]
    nlinarith [hp 0]
  have hRSq : R ^ 2 = 1 + normSq2 (U.p x) := Real.sq_sqrt (by linarith)
  calc ‖U.linearForm9 a x‖ ^ 2 ≤ ((1 + ∑ i, ‖a i‖) * R) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hNormLe 2
    _ = (1 + ∑ i, ‖a i‖) ^ 2 * (1 + normSq2 (U.p x)) := by rw [mul_pow, hRSq]

private theorem pow_ratio_le_one_add_sq {φ : ℝ} {u w k : ℕ} (hk : 0 < k) (hu : u ≤ k * w) (hw : k * w < u + k) (hφ : 0 < φ) :
    φ ^ (2 * w) * (φ ^ (2 * u)) ^ (-(k : ℝ)⁻¹) ≤ 1 + φ ^ 2 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hu' : (u : ℝ) ≤ k * w := by exact_mod_cast hu
  have hw' : (k : ℝ) * w ≤ u + k := by exact_mod_cast hw.le
  have he : φ ^ (2 * w) * (φ ^ (2 * u)) ^ (-(k : ℝ)⁻¹) = φ ^ ((2 * w : ℝ) - 2 * u / k) := by
    rw [← Real.rpow_natCast φ (2 * u), ← Real.rpow_mul hφ.le, ← Real.rpow_natCast φ (2 * w),
      ← Real.rpow_add hφ]
    congr 1
    push_cast
    ring
  have he0 : 0 ≤ (2 * w : ℝ) - 2 * u / k := by
    rw [sub_nonneg, div_le_iff₀ hk']
    nlinarith
  have hRatioLe : (2 * w : ℝ) - 2 * u / k ≤ 2 := by
    have : (2 * w : ℝ) - 2 ≤ 2 * u / k := by
      rw [le_div_iff₀ hk']
      nlinarith
    linarith
  rw [he]
  rcases le_total φ 1 with h1 | h1
  · have := Real.rpow_le_one hφ.le h1 he0
    nlinarith [sq_nonneg φ]
  · have := Real.rpow_le_rpow_of_exponent_le h1 hRatioLe
    rw [Real.rpow_two] at this
    linarith

private theorem ennreal_weight_comparison {φ A B C P M : ℝ} {u w k m : ℕ} (hk : 0 < k) (hu : u ≤ k * w)
    (hw : k * w < u + k) (hφ : 0 ≤ φ) (hB : 0 ≤ B) (hC : 0 < C) (hP : 0 < P)
    (hM : 1 + φ ^ 2 ≤ M * P) (h : φ ^ (2 * u) * B ≤ C * A) (E : ℝ≥0∞) :
    ENNReal.ofReal (φ ^ (2 * w)) * E * (ENNReal.ofReal A ^ (-(k : ℝ)⁻¹) * ENNReal.ofReal ((P ^ (m + 1))⁻¹)) ≤
      ENNReal.ofReal C ^ (k : ℝ)⁻¹ * ENNReal.ofReal M *
        (E * (ENNReal.ofReal B ^ (-(k : ℝ)⁻¹) * ENNReal.ofReal ((P ^ m)⁻¹))) := by
  set c : ℝ := (k : ℝ)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  have hA' : ENNReal.ofReal A ^ (-c) ≤
      ENNReal.ofReal (φ ^ (2 * u)) ^ (-c) * ENNReal.ofReal B ^ (-c) * ENNReal.ofReal C ^ c := by
    have h1 : ENNReal.ofReal (φ ^ (2 * u) * B * C⁻¹) ≤ ENNReal.ofReal A := by
      apply ENNReal.ofReal_le_ofReal
      rw [← div_eq_mul_inv, div_le_iff₀ hC]
      linarith
    have h2 : ENNReal.ofReal A ^ (-c) ≤ ENNReal.ofReal (φ ^ (2 * u) * B * C⁻¹) ^ (-c) := by
      rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h1 hc0)
    refine h2.trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.mul_rpow_of_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top,
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ENNReal.ofReal_inv_of_pos hC]
    have hInvRpow : (ENNReal.ofReal C)⁻¹ ^ (-c) = ENNReal.ofReal C ^ c := by
      rw [ENNReal.inv_rpow, ENNReal.rpow_neg, inv_inv]
    rw [hInvRpow]
  have hφ' : ENNReal.ofReal (φ ^ (2 * w)) * ENNReal.ofReal (φ ^ (2 * u)) ^ (-c) ≤ ENNReal.ofReal (M * P) := by
    rcases hφ.eq_or_lt with h0 | h0
    · subst h0
      rcases Nat.eq_zero_or_pos w with hw0 | hw0
      · subst hw0
        have hu0 : u = 0 := by omega
        subst hu0
        simp only [mul_zero, pow_zero, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one]
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
      · rw [zero_pow (by omega), ENNReal.ofReal_zero, zero_mul]
        exact zero_le
    · rw [ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal ((pow_ratio_le_one_add_sq hk hu hw h0).trans hM)
  have hMulEq : ENNReal.ofReal (M * P) * ENNReal.ofReal ((P ^ (m + 1))⁻¹) =
      ENNReal.ofReal M * ENNReal.ofReal ((P ^ m)⁻¹) := by
    have hMNonneg : 0 ≤ M := by
      have : 0 < M * P := by nlinarith [sq_nonneg φ]
      exact (pos_of_mul_pos_left this hP.le).le
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hMNonneg]
    congr 1
    rw [pow_succ]
    field_simp
  calc ENNReal.ofReal (φ ^ (2 * w)) * E * (ENNReal.ofReal A ^ (-c) * ENNReal.ofReal ((P ^ (m + 1))⁻¹))
      ≤ ENNReal.ofReal (φ ^ (2 * w)) * E * ((ENNReal.ofReal (φ ^ (2 * u)) ^ (-c) * ENNReal.ofReal B ^ (-c) *
          ENNReal.ofReal C ^ c) * ENNReal.ofReal ((P ^ (m + 1))⁻¹)) := by gcongr
    _ = (ENNReal.ofReal (φ ^ (2 * w)) * ENNReal.ofReal (φ ^ (2 * u)) ^ (-c)) * ENNReal.ofReal ((P ^ (m + 1))⁻¹) *
          (ENNReal.ofReal C ^ c * (E * ENNReal.ofReal B ^ (-c))) := by ring
    _ ≤ ENNReal.ofReal (M * P) * ENNReal.ofReal ((P ^ (m + 1))⁻¹) *
          (ENNReal.ofReal C ^ c * (E * ENNReal.ofReal B ^ (-c))) := by gcongr
    _ = ENNReal.ofReal C ^ c * ENNReal.ofReal M * (E * (ENNReal.ofReal B ^ (-c) * ENNReal.ofReal ((P ^ m)⁻¹))) := by
          rw [hMulEq]; ring

private theorem holomorphic_tripleForm_pow_mul {n w : ℕ} {X X' : Type} [TopologicalSpace X'] {U : BranchedDomain X (n + 1)}
    {π : X' → X} (a : ComplexVec (n + 1)) {F : X' → ℂ} (hF : (U.pull π).IsRegularAlong F) :
    (U.pull π).IsRegularAlong (fun z => U.linearForm9 a (π z) ^ w * F z) := by
  intro O σ hσ
  have hF' := hF O σ hσ
  have hdiff : DifferentiableOn ℂ
      (fun ξ : ComplexVec (n + 1) => (ξ 0 - (a 0 + ∑ i : Fin n, a i.succ * ξ i.succ)) ^ w * (F ∘ σ) ξ) O :=
    DifferentiableOn.mul (Differentiable.differentiableOn (by fun_prop)) hF'
  refine hdiff.congr fun ξ hξ => ?_
  have hp : U.p (π (σ ξ)) = ξ := (hσ.2.2 ξ hξ).2
  simp [BranchedDomain.linearForm9, hp]

private theorem exists_extension_with_tripleForm (l : BoxEstimates) (x : L2ExtensionFromSlice) {n k r d m u w : ℕ} {X X' : Type}
    [TopologicalSpace X] [TopologicalSpace X'] {U : BranchedDomain X (n + 1)} {π : X' → X} {W : Fin r → X → ℂ}
    {g : Fin m → X → ℂ} {a : ComplexVec (n + 1)} {C : ℝ} (hU : U.IsFiniteCover) (hπ : U.IsCoveringOfDegree π d) (hk : 0 < k)
    (ha : (U.slice a).Δ ≠ 0) (hg : ∀ i, U.IsRegularAlong (g i)) (hu : u ≤ k * w) (hw : k * w < u + k)
    (hC : ∀ x ∈ U.Ω, ‖U.linearForm9 a x‖ ^ (2 * u) * exists_lattice_matrix_factorization g x ≤ C * exists_lattice_matrix_factorization W x) {G : X' → ℂ}
    (hG : G ∈ ((U.slice a).pull π).weightedBergmanSpace (((U.slice a).pull π).singularPolynomialWeight (fun i => g i ∘ π) (k : ℝ)⁻¹ (2 * n + 1))) :
    ∃ F : X' → ℂ, (U.pull π).IsRegularAlong F ∧ (∀ z ∉ (U.pull π).Ω, F z = 0) ∧ (∀ z ∈ ((U.slice a).pull π).Ω, F z = G z) ∧
      (fun z => U.linearForm9 a (π z) ^ w * F z) ∈
        (U.pull π).weightedBergmanSpace ((U.pull π).singularPolynomialWeight (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * (n + 1) + 1)) := by
  have hcov := l.cover (n + 1) X X' U π d hU hπ
  have hV : (U.pull π).IsFiniteCover := hcov.1
  have hgPullHol : ∀ i, (U.pull π).IsRegularAlong (g i ∘ π) := fun i => hcov.2.2.1 _ (hg i)
  obtain ⟨C0, hC0Spec⟩ := x n
  obtain ⟨F, hF, hFG, -⟩ := hC0Spec X' (U.pull π) a (Fin m) (fun i => g i ∘ π) (k : ℝ)⁻¹ (2 * n + 1) hV ha hgPullHol
    (by positivity) (by omega) G hG
  refine ⟨F, hF.1, hF.2.1, fun z hz => hFG hz, holomorphic_tripleForm_pow_mul a hF.1, fun z hz => by simp [hF.2.1 z hz], ?_⟩
  set c : ℝ := (k : ℝ)⁻¹ with hc
  set C1 : ℝ := max C 1 with hOneLe2
  set T : ℝ := ∑ i, ‖a i‖ with hT
  set K : ℝ≥0∞ := ENNReal.ofReal C1 ^ c * ENNReal.ofReal (1 + (1 + T) ^ 2) with hK
  have hKNeTop : K ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hsq : ∀ {ι : Type} [Fintype ι] (v : ι → X → ℂ) (x : X), 0 ≤ exists_lattice_matrix_factorization v x := fun v x =>
    Finset.sum_nonneg fun i _ => by positivity
  have hInj42 : ∀ z, ‖U.linearForm9 a (π z) ^ w * F z‖ₑ ^ 2 * (U.pull π).singularPolynomialWeight (fun i => W i ∘ π) c (2 * (n + 1) + 1) z ≤
      K * (‖F z‖ₑ ^ 2 * (U.pull π).singularPolynomialWeight (fun i => g i ∘ π) c (2 * n + 1 + 1) z) := by
    intro z
    by_cases hz : π z ∈ U.Ω
    · have hN : 0 ≤ normSq2 (U.p (π z)) := Finset.sum_nonneg fun i _ => by positivity
      have hφ := tripleForm_normSq_le U a (π z)
      have h1 : ‖U.linearForm9 a (π z)‖ ^ (2 * u) * exists_lattice_matrix_factorization g (π z) ≤ C1 * exists_lattice_matrix_factorization W (π z) :=
        (hC (π z) hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)   (hsq W _))
      have hM : 1 + ‖U.linearForm9 a (π z)‖ ^ 2 ≤ (1 + (1 + T) ^ 2) * (1 + normSq2 (U.p (π z))) := by nlinarith
      have key := ennreal_weight_comparison (m := 2 * n + 1 + 1) hk hu hw (norm_nonneg        _) (hsq g (π z))
        (lt_of_lt_of_le one_pos (le_max_right C 1)) (by linarith) hM h1     (‖F z‖ₑ ^ 2)
      have hE : ‖U.linearForm9 a (π z) ^ w * F z‖ₑ ^ 2 =
          ENNReal.ofReal (‖U.linearForm9 a (π z)‖ ^ (2 * w)) * ‖F z‖ₑ ^ 2 := by
        rw [enorm_mul, mul_pow, enorm_pow, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_pow (by positivity), ← pow_mul, mul_comm w 2]
      have hm : 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 := by ring
      simp only [BranchedDomain.singularPolynomialWeight]
      rw [hE, hm]
      exact key
    · have : F z = 0 := hF.2.1 z hz
      simp [this]
  calc (U.pull π).mass2 (fun z => ‖U.linearForm9 a (π z) ^ w * F z‖ₑ ^ 2 *
        (U.pull π).singularPolynomialWeight (fun i => W i ∘ π) c (2 * (n + 1) + 1) z)
      ≤ (U.pull π).mass2 (fun z => K * (‖F z‖ₑ ^ 2 * (U.pull π).singularPolynomialWeight (fun i => g i ∘ π) c (2 * n + 1 + 1) z)) :=
        lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun z => hInj42 z
    _ = K * (U.pull π).mass2 (fun z => ‖F z‖ₑ ^ 2 * (U.pull π).singularPolynomialWeight (fun i => g i ∘ π) c (2 * n + 1 + 1) z) := by
        simp only [BranchedDomain.mass2, ENNReal.tsum_mul_left]
        exact lintegral_const_mul' K _ hKNeTop
    _ < ⊤ := ENNReal.mul_lt_top hKNeTop.lt_top hF.2.2

private theorem holomorphic_add {n : ℕ} {X : Type} [TopologicalSpace X] {V : BranchedDomain X n} {f g : X → ℂ} (hf : V.IsRegularAlong f)
    (hg : V.IsRegularAlong g) : V.IsRegularAlong (fun x => f x + g x) :=
  fun O σ h => (hf O σ h).add (hg O σ h)

private theorem holomorphic_mul {n : ℕ} {X : Type} [TopologicalSpace X] {V : BranchedDomain X n} {f g : X → ℂ} (hf : V.IsRegularAlong f)
    (hg : V.IsRegularAlong g) : V.IsRegularAlong (fun x => f x * g x) :=
  fun O σ h => (hf O σ h).mul (hg O σ h)

private theorem holomorphic_const {n : ℕ} {X : Type} [TopologicalSpace X] {V : BranchedDomain X n} (b : ℂ) : V.IsRegularAlong (fun _ => b) :=
  fun _ _ _ => differentiableOn_const b

private theorem holomorphic_finset_sum {n : ℕ} {X ι : Type} [TopologicalSpace X] {V : BranchedDomain X n} (s : Finset ι)
    {f : ι → X → ℂ} (hf : ∀ i, V.IsRegularAlong (f i)) : V.IsRegularAlong (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using holomorphic_const (V := V) 0
  | insert i s hi ih => simpa [Finset.sum_insert hi] using holomorphic_add (hf i) ih

private theorem holomorphic_pow {n : ℕ} {X : Type} [TopologicalSpace X] {V : BranchedDomain X n} {f : X → ℂ} (hf : V.IsRegularAlong f)
    (e : ℕ) : V.IsRegularAlong (fun x => f x ^ e) := by
  induction e with
  | zero => simpa using holomorphic_const (V := V) 1
  | succ e ih => simpa [pow_succ] using holomorphic_mul ih hf

private theorem holomorphic_tripleForm {n : ℕ} {X : Type} [TopologicalSpace X] (V : BranchedDomain X (n + 1)) (a : ComplexVec (n + 1)) :
    V.IsRegularAlong (V.linearForm9 a) := by
  intro O σ h
  have hd : DifferentiableOn ℂ (fun ξ : ComplexVec (n + 1) => ξ 0 - (a 0 + ∑ i : Fin n, a i.succ * ξ i.succ)) O := by
    fun_prop
  refine hd.congr fun ξ hξ => ?_
  simp [BranchedDomain.linearForm9, (h.2.2 ξ hξ).2]

private theorem eq_zero_of_tripleForm_pow_mul (c : GeometricInputs2) {n : ℕ} {X : Type} [TopologicalSpace X]
    {V : BranchedDomain X (n + 1)} {a : ComplexVec (n + 1)} (hV : V.IsFiniteCover) (e : ℕ) :
    ∀ f : X → ℂ, V.IsRegularAlong f → (∀ x ∈ V.Ω, V.linearForm9 a x ^ e * f x = 0) → ∀ x ∈ V.Ω, f x = 0 := by
  induction e with
  | zero => intro f _ h x hx; simpa using h x hx
  | succ e ih =>
    intro f hf h
    have h' := ih (fun x => V.linearForm9 a x * f x) (holomorphic_mul (holomorphic_tripleForm V a) hf)
      (fun x hx => by rw [← mul_assoc, ← pow_succ]; exact h x hx)
    exact (c.step8 n X V a f hV hf).1 h'

private theorem linearIndependent_tripleForm_powers (c : GeometricInputs2) {n N : ℕ} {X : Type} [TopologicalSpace X]
    {V : BranchedDomain X (n + 1)} {a : ComplexVec (n + 1)} (hV : V.IsFiniteCover) {w : Fin N → ℕ} (hw : Function.Injective w)
    {s : Fin N → ℕ} {F : ∀ i, Fin (s i) → X → ℂ} (hF : ∀ i j, V.IsRegularAlong (F i j))
    (hind : ∀ i, LinearIndependent ℂ (fun j => (V.slice a).Ω.indicator (F i j))) :
    LinearIndependent ℂ (fun p : Σ i, Fin (s i) => fun z => V.linearForm9 a z ^ w p.1 * F p.1 p.2 z) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c' hc
  by_contra hNonzero
  obtain ⟨p, hp⟩ := not_forall.1 hNonzero
  set I : Finset (Fin N) := Finset.univ.filter (fun i => ∃ j, c' ⟨i, j⟩ ≠ 0)
  have hINonempty : I.Nonempty := ⟨p.1, by simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨p.2, hp⟩⟩
  obtain ⟨i₀, hiZeroIn, hi0Min⟩ := I.exists_min_image w hINonempty
  set h : Fin N → X → ℂ := fun i z => ∑ j, c' ⟨i, j⟩ * F i j z
  have hrel : ∀ z, ∑ i, V.linearForm9 a z ^ w i * h i z = 0 := by
    intro z
    have := congrFun hc z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    rw [Fintype.sum_sigma] at this
    simpa [h, Finset.mul_sum, mul_left_comm] using this
  have hhZeroOff : ∀ i ∉ I, ∀ z, h i z = 0 := by
    intro i hi z
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hi
    simp [h, hi]
  set H : X → ℂ := fun z => ∑ i, V.linearForm9 a z ^ (w i - w i₀) * h i z
  have hProdZero : ∀ z, V.linearForm9 a z ^ w i₀ * H z = 0 := by
    intro z
    rw [← hrel z]
    simp only [H, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ I
    · rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (hi0Min i hi)]
    · simp [hhZeroOff i hi z]
  have hHHol : V.IsRegularAlong H := holomorphic_finset_sum _ fun i =>
    holomorphic_mul (holomorphic_pow (holomorphic_tripleForm V a) _) (holomorphic_finset_sum _ fun j => holomorphic_mul (holomorphic_const _) (hF i j))
  have hHZero : ∀ z ∈ V.Ω, H z = 0 := eq_zero_of_tripleForm_pow_mul c hV (w i₀) H hHHol (fun z _ => hProdZero z)
  have hVanish72 : ∀ z ∈ (V.slice a).Ω, h i₀ z = 0 := by
    intro z hz
    have hf : V.linearForm9 a z = 0 := by
      simp only [BranchedDomain.slice] at hz
      simp [BranchedDomain.linearForm9, hz.2]
    have hHz := hHZero z hz.1
    simp only [H] at hHz
    rw [Finset.sum_eq_single i₀] at hHz
    · simpa using hHz
    · intro i _ hi
      by_cases hiMem6 : i ∈ I
      · have hpos : 0 < w i - w i₀ :=
          Nat.sub_pos_of_lt (lt_of_le_of_ne (hi0Min i hiMem6) (fun e => hi (hw e.symm)))
        simp [hf, zero_pow hpos.ne']
      · simp [hhZeroOff i hiMem6 z]
    · simp
  have hc0 := (Fintype.linearIndependent_iff.1 (hind i₀)) (fun j => c' ⟨i₀, j⟩) (by
    funext z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    by_cases hz : z ∈ (V.slice a).Ω
    · simp only [Set.indicator_of_mem hz]
      exact hVanish72 z hz
    · simp [Set.indicator_of_notMem hz])
  simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hiZeroIn
  obtain ⟨j, hj⟩ := hiZeroIn
  exact hj (hc0 j)

private theorem independentCoverSections_succ (l : BoxEstimates) (c : GeometricInputs2) (x : L2ExtensionFromSlice) {n : ℕ} (ih : independentCoverSections n) :
    independentCoverSections (n + 1) := by
  intro k r d X X' _ _ U π W hU hπ hk hW hind
  have : (ae (volume : Measure (ComplexVec (n + 1)))).NeBot := ae_neBot.2 (NeZero.ne _)
  obtain ⟨a, ha⟩ : ∃ a : ComplexVec (n + 1), (U.slice a).Δ ≠ 0 := (l.slice n X U hU).1.exists
  have hS := (l.slice n X U hU).2 a ha
  obtain ⟨N, w, u, m, g, C, hNSpec, hwu, hg, hmAux8, hC, hr⟩ := Slices.IndependentWeightedSectionsOnCover.Bounded3.exists_independent_slice_families c hU ha hk hW hind
  have hG := fun i => ih k (m i) d X X' (U.slice a) π (g i) hS.1 (slice_isAffinePairCover a hπ) hk
    (fun j => hS.2.2.1 _ (hg i j)) (hmAux8 i)
  choose s G hsG hIndexedEq hPairAux10 using hG
  have hF := fun i j => exists_extension_with_tripleForm l x hU hπ hk ha (hg i) (hwu i).1 (hwu i).2 (hC i) (hPairAux10 i j)
  choose F hFMem6 hF0 hFEq2 hSigmaAux13 using hF
  have hV := (l.cover (n + 1) X X' U π d hU hπ).1
  refine ⟨∑ i, s i, fun j => (fun p : Σ i, Fin (s i) => fun z => U.linearForm9 a (π z) ^ w p.1 * F p.1 p.2 z)
    (finSigmaFinEquiv.symm j), ?_, ?_, fun j => hSigmaAux13 _ _⟩
  · calc d * r ≤ d * (k * ∑ i, m i) := Nat.mul_le_mul_left _ hr
      _ = k * ∑ i, d * m i := by rw [← Finset.mul_sum]; ring
      _ ≤ k * ∑ i, k ^ n * s i := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ => hsG i)
      _ = k ^ (n + 1) * ∑ i, s i := by rw [← Finset.mul_sum]; ring
  · have hVanish72 : ∀ i, LinearIndependent ℂ (fun j => ((U.pull π).slice a).Ω.indicator (F i j)) := by
      intro i
      convert hIndexedEq i using 1
      funext j z
      by_cases hz : z ∈ ((U.slice a).pull π).Ω
      · exact (Set.indicator_of_mem hz _).trans (hFEq2 i j z hz)
      · exact (Set.indicator_of_notMem hz _).trans ((hPairAux10 i j).2.1 z hz).symm
    exact (linearIndependent_tripleForm_powers c (V := U.pull π) (a := a) hV hNSpec hFMem6 hVanish72).comp _
      finSigmaFinEquiv.symm.injective

theorem independent_cover_sections_step : IndependentCoverSectionsStep := by
  intro l c x n
  induction n with
  | zero => exact independentCoverSections_zero
  | succ n ih => exact independentCoverSections_succ l c x ih

end ArithmeticCore.MilnorWood2.Normalization2
