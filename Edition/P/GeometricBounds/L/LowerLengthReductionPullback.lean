/- Reading edition
Combines mass comparisons, exponential weight estimates, and Bergman-type bounds on bases
of sections to show pulled-back directional sections lie in the weighted L² space, proving
the lower length reduction.
-/

import P.GeometricBounds.V.VolumeEstimatesAndPositivityAssembly

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace ArithmeticCore.MilnorWood2.Normalization2
open Hyperbolic2 (normSq2)

private lemma sum_norm_sq_nonneg9 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ normSq2 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma mass_le_const_mul2 {Y : Type} {m : ℕ} (R : BranchedDomain Y m) (g g' : Y → ℝ≥0∞) (K : ℝ≥0∞)
    (hK : K ≠ ⊤) (h : ∀ x ∈ R.Ω, g x ≤ K * g' x) : R.mass2 g ≤ K * R.mass2 g' := by
  unfold BranchedDomain.mass2
  rw [← lintegral_const_mul' K _ hK]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun x => h x x.2.1

private lemma exp_neg_bound_of_le (k : ℕ) (hk : 0 < k) (m : ℕ) (s A t u v : ℝ) (hWitness : v = t + m * u)
    (hs0 : 0 ≤ s) (hA : 0 < A) (hs : s ≤ A * Real.exp (k * t)) :
    ENNReal.ofReal (Real.exp (-v)) ≤
      ENNReal.ofReal (A ^ (k : ℝ)⁻¹) * (ENNReal.ofReal s ^ (-(k : ℝ)⁻¹) * ENNReal.ofReal (Real.exp u ^ m)⁻¹) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hneg : -(k : ℝ)⁻¹ < 0 := neg_lt_zero.2 (inv_pos.2 hk')
  rcases hs0.eq_or_lt with hs' | hs'
  · rw [← hs', ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg hneg, ENNReal.top_mul, ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hA _)).ne'
    · exact (ENNReal.ofReal_pos.2 (inv_pos.2 (pow_pos (Real.exp_pos u) m))).ne'
  · rw [ENNReal.ofReal_rpow_of_pos hs', ← ENNReal.ofReal_mul (Real.rpow_nonneg hs'.le _),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hA.le _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hLogLe : Real.log s ≤ Real.log A + k * t := by
      have := Real.log_le_log hs' hs
      rwa [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp] at this
    have hScaled := mul_le_mul_of_nonneg_right hLogLe (inv_nonneg.2 hk'.le)
    rw [add_mul, mul_comm (k : ℝ) t, mul_assoc, mul_inv_cancel₀ hk'.ne', mul_one] at hScaled
    rw [Real.rpow_def_of_pos hA, Real.rpow_def_of_pos hs', ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add,
      ← Real.exp_add, hWitness]
    exact Real.exp_le_exp.2 (by linarith)

private lemma exists_basis_family {Y : Type} [TopologicalSpace Y] {m : ℕ} (R : BranchedDomain Y m) (w : Y → ℝ)
    (hS : (Submodule.span ℂ (R.boundedStepPoints w) : Set (Y → ℂ)) = R.boundedStepPoints w)
    [Module.Finite ℂ (Submodule.span ℂ (R.boundedStepPoints w))] :
    ∃ W : Fin (dim (R.boundedStepPoints w)) → Y → ℂ, (∀ i, W i ∈ R.boundedStepPoints w) ∧ LinearIndependent ℂ W := by
  let b := Module.finBasis ℂ (Submodule.span ℂ (R.boundedStepPoints w))
  refine ⟨fun i => (b i : Y → ℂ), fun i => ?_, ?_⟩
  · have h := (b i).2
    rw [← SetLike.mem_coe, hS] at h
    exact h
  · exact b.linearIndependent.map' (Submodule.span ℂ (R.boundedStepPoints w)).subtype (Submodule.ker_subtype _)

private lemma exists_bergman_exp_bound {Y : Type} [TopologicalSpace Y] {m r : ℕ} (R : BranchedDomain Y m) (w : Y → ℝ) (W : Fin r → Y → ℂ)
    (hW : ∀ i, W i ∈ R.boundedStepPoints w) : ∃ A : ℝ, 0 < A ∧ ∀ x ∈ R.Ω, exists_lattice_matrix_factorization W x ≤ A * Real.exp (w x) := by
  choose C hC using fun i => (hW i).2.2
  refine ⟨∑ i, |C i| + 1, by positivity, fun x hx => ?_⟩
  calc exists_lattice_matrix_factorization W x = ∑ i, ‖W i x‖ ^ 2 := rfl
    _ ≤ ∑ i, |C i| * Real.exp (w x) := Finset.sum_le_sum fun i _ =>
        (hC i x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
    _ ≤ (∑ i, |C i| + 1) * Real.exp (w x) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

private lemma mem_of_directionalLoss {n r k : ℕ} {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    (U : BranchedDomain X (n + 1)) (π : X' → X) (W : Fin r → X → ℂ) (φ ψ : X → ℝ) (A : ℝ) (hk : 0 < k) (hA : 0 < A)
    (hφ : ∀ x, φ x = ψ x + (2 * n + 4) * U.α x)
    (hW : ∀ x ∈ U.Ω, exists_lattice_matrix_factorization W x ≤ A * Real.exp (k * (ψ x + U.α x))) (F : X' → ℂ)
    (hF : F ∈ (U.pull π).weightedBergmanSpace ((U.pull π).singularPolynomialWeight (fun i => W i ∘ π) (k : ℝ)⁻¹ (2 * (n + 1) + 1))) :
    F ∈ (U.pull π).bergmanSpaceWithPotential (φ ∘ π) := by
  obtain ⟨hCard, hF0, hMassLt⟩ := hF
  refine ⟨hCard, hF0, lt_of_le_of_lt (mass_le_const_mul2 _ _ _ (ENNReal.ofReal (A ^ (k : ℝ)⁻¹))
    ENNReal.ofReal_ne_top ?_) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hMassLt)⟩
  intro x hx
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (zero_le)
  show ENNReal.ofReal (Real.exp (-φ (π x))) ≤ _
  have hExpAlpha : 1 + normSq2 (U.p (π x)) = Real.exp (U.α (π x)) :=
    (Real.exp_log (add_pos_of_pos_of_nonneg one_pos (sum_norm_sq_nonneg9 _))).symm
  have h := exp_neg_bound_of_le k hk (2 * (n + 1) + 1) (exists_lattice_matrix_factorization W (π x)) A (ψ (π x) + U.α (π x)) (U.α (π x))
    (φ (π x)) (by rw [hφ]; push_cast; ring) (sum_norm_sq_nonneg9 _) hA (hW _ hx)
  rw [← hExpAlpha] at h
  exact h

theorem lower_length_reduction : LowerLengthBoundImplication := by
  intro l normBound3 diamond n d X X' _ _ U π φ hU hπ hφ
  have hAlphaNonvanish : U.IsAdmissibleFunction U.α := Submodule.subset_span (l.hData27 (n + 1) X U hU).2.2.2.2.2.2.1
  obtain ⟨ψ, hPsiDef, hψφ⟩ : ∃ ψ : X → ℝ, ψ = φ - (2 * n + 4 : ℝ) • U.α ∧
      ∀ x, φ x = ψ x + (2 * n + 4) * U.α x :=
    ⟨_, rfl, fun x => by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring⟩
  rw [← hPsiDef]
  have hψ : U.IsAdmissibleFunction ψ := hPsiDef ▸ Submodule.sub_mem _ hφ (Submodule.smul_mem _ _ hAlphaNonvanish)
  obtain ⟨hCoverFst, -, -, -, -, hCoverNonvanish, -⟩ := l.cover (n + 1) X X' U π d hU hπ
  have : Module.Finite ℂ (Submodule.span ℂ ((U.pull π).bergmanSpaceWithPotential (φ ∘ π))) :=
    ((l.chartAux (n + 1) X' (U.pull π) hCoverFst).2 _ (hCoverNonvanish φ hφ)).1
  have key : ∀ c, c < U.volume3 ψ → (d : ℝ) * c ≤ (n + 1).factorial * dim ((U.pull π).bergmanSpaceWithPotential (φ ∘ π)) := by
    intro c hc
    obtain ⟨k, hkBound, hkGeOne⟩ :=
      (((normBound3 n X U ψ c hU hψ).2 hc 1 one_pos).and_eventually (eventually_ge_atTop 1)).exists
    have hk : 0 < k := hkGeOne
    have hScaledNonvanish : U.IsAdmissibleFunction ((k : ℝ) • (ψ + (1 : ℝ) • U.α)) :=
      Submodule.smul_mem _ _ (Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hAlphaNonvanish))
    have : Module.Finite ℂ (Submodule.span ℂ (U.boundedStepPoints ((k : ℝ) • (ψ + (1 : ℝ) • U.α)))) :=
      ((l.chartAux (n + 1) X U hU).2 _ hScaledNonvanish).2.1
    obtain ⟨W, hWMem, hWBasis⟩ := exists_basis_family U ((k : ℝ) • (ψ + (1 : ℝ) • U.α))
      ((l.mass (n + 1) X U hU).2.2.1 _)
    have hIndicatorIndependent : LinearIndependent ℂ fun i => U.Ω.indicator (W i) := by
      have h : (fun i => U.Ω.indicator (W i)) = W := by
        funext i x
        by_cases hx : x ∈ U.Ω
        · exact Set.indicator_of_mem hx _
        · rw [Set.indicator_of_notMem hx, (hWMem i).2.1 x hx]
      rw [h]
      exact hWBasis
    obtain ⟨s, F, hds, hFSpan, hFIndep⟩ :=
      diamond (n + 1) k _ d X X' U π W hU hπ hk (fun i => (hWMem i).1) hIndicatorIndependent
    obtain ⟨A, hA, hASpec⟩ := exists_bergman_exp_bound U ((k : ℝ) • (ψ + (1 : ℝ) • U.α)) W hWMem
    have hWBound14 : ∀ x ∈ U.Ω, exists_lattice_matrix_factorization W x ≤ A * Real.exp (k * (ψ x + U.α x)) := fun x hx => by
      have h := hASpec x hx
      simpa only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, one_mul] using h
    have hFAdjoin : ∀ j, F j ∈ (U.pull π).bergmanSpaceWithPotential (φ ∘ π) := fun j =>
      mem_of_directionalLoss U π W φ ψ A hk hA hψφ hWBound14 (F j) (hFIndep j)
    have hDimGe : s ≤ dim ((U.pull π).bergmanSpaceWithPotential (φ ∘ π)) := by
      have h1 := finrank_span_eq_card hFSpan
      rw [Fintype.card_fin] at h1
      rw [← h1]
      exact Submodule.finrank_mono (Submodule.span_mono (range_subset_iff.2 hFAdjoin))
    have hkPowPos : (0 : ℝ) < (k : ℝ) ^ (n + 1) := by positivity
    have h1 : (d : ℝ) * dim (U.boundedStepPoints ((k : ℝ) • (ψ + (1 : ℝ) • U.α))) ≤ (k : ℝ) ^ (n + 1) * s := by
      exact_mod_cast hds
    have h2 : (s : ℝ) ≤ dim ((U.pull π).bergmanSpaceWithPotential (φ ∘ π)) := by exact_mod_cast hDimGe
    have h3 : c * (k : ℝ) ^ (n + 1) ≤
        (n + 1).factorial * (dim (U.boundedStepPoints ((k : ℝ) • (ψ + (1 : ℝ) • U.α))) : ℝ) := by exact_mod_cast hkBound
    have hdNonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hFactNonneg : (0 : ℝ) ≤ (n + 1).factorial := Nat.cast_nonneg _
    refine le_of_mul_le_mul_right ?_ hkPowPos
    calc (d : ℝ) * c * (k : ℝ) ^ (n + 1) = d * (c * (k : ℝ) ^ (n + 1)) := by ring
      _ ≤ d * ((n + 1).factorial * (dim (U.boundedStepPoints ((k : ℝ) • (ψ + (1 : ℝ) • U.α))) : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 hdNonneg
      _ = (n + 1).factorial * (d * dim (U.boundedStepPoints ((k : ℝ) • (ψ + (1 : ℝ) • U.α)))) := by ring
      _ ≤ (n + 1).factorial * ((k : ℝ) ^ (n + 1) * s) := mul_le_mul_of_nonneg_left h1 hFactNonneg
      _ ≤ (n + 1).factorial * ((k : ℝ) ^ (n + 1) * dim ((U.pull π).bergmanSpaceWithPotential (φ ∘ π))) := by gcongr
      _ = (n + 1).factorial * dim ((U.pull π).bergmanSpaceWithPotential (φ ∘ π)) * (k : ℝ) ^ (n + 1) := by ring
  by_contra hlt
  push Not at hlt
  have hd : (0 : ℝ) < d := by
    rcases (Nat.cast_nonneg (α := ℝ) d).eq_or_lt with h | h
    · rw [← h, zero_mul] at hlt
      exact absurd hlt (not_lt.2 (by positivity))
    · exact h
  have hq : ((n + 1).factorial * (dim ((U.pull π).bergmanSpaceWithPotential (φ ∘ π)) : ℝ)) / d < U.volume3 ψ :=
    (div_lt_iff₀ hd).2 (by linarith)
  obtain ⟨c, hc1, hcLt⟩ := exists_between hq
  have h1 := (div_lt_iff₀ hd).1 hc1
  have h2 := key c hcLt
  linarith

end ArithmeticCore.MilnorWood2.Normalization2
