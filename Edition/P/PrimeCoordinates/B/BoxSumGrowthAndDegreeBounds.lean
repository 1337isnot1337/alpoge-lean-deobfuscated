/- Reading edition
Uses orthogonal iterated box sums to bound norm growth by a square root, derives polarity
from renaming orbits, and shows supported polar vectors have nonpositive degree on
generated subobjects.
-/

module

public import P.PrimeCoordinates.S.SignedDigitExpansionPartitions
public import P.PrimeCoordinates.D.DegreeFunctionalOnPowerSubmodules

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace FiniteRankModel

theorem nonpos_of_nat_mul_le_sqrt {r D : ℝ} (h : ∀ N : ℕ, 0 < N → N * r ≤ D * √N) : r ≤ 0 := by
  by_contra! hr
  obtain ⟨N, hN⟩ := exists_nat_gt ((D / r) ^ 2)
  have hNPos7 : (0 : ℝ) < N := (sq_nonneg _).trans_lt hN
  have hs : D / r < √N :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (by rwa [Real.sq_sqrt hNPos7.le])
  have hD : D < √N * r := (div_lt_iff₀ hr).1 hs
  have e := Real.mul_self_sqrt hNPos7.le
  have := h N (by exact_mod_cast hNPos7)
  nlinarith [mul_lt_mul_of_pos_left hD (Real.sqrt_pos.2 hNPos7)]
section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

theorem norm_box_sum_of_orthogonal {z : ℕ → X} {c : ℝ} (hc : 0 ≤ c) (hn : ∀ i, norm2 (z i) = c)
    (h : ∀ N, pairing2 (boxSum z N) (z N) = 0) (N : ℕ) : norm2 (boxSum z N) = c * √N := by
  induction N with
  | zero => simp [boxSum, norm2]
  | succ n ih =>
    have e : norm2 (boxSum z (n + 1)) ^ 2 = (c * √(n + 1 : ℕ)) ^ 2 := by
      rw [boxSum, normOf_box_sq, ih, h, hn, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt (Nat.cast_nonneg _)]
      push_cast
      ring
    exact (pow_left_inj₀ (normOf_nonneg _) (mul_nonneg hc (Real.sqrt_nonneg _)) two_ne_zero).1 e
theorem IsBoxCone.boxSum {𝒦 : Set X} (h : IsBoxCone 𝒦) {z : ℕ → X} {N : ℕ}
    (hz : ∀ i < N, z i ∈ 𝒦) : boxSum z N ∈ 𝒦 := by
  induction N with
  | zero => exact h.zero
  | succ n ih => exact h.box _ (ih fun i hi => hz i (by omega)) _ (hz n (by omega))
variable [MulAction RenamingGroup X] [IsIsometricSMul RenamingGroup X] [SMulCommClass RenamingGroup ℝ≥0 X]
theorem in_fixed_polar_of_orthogonal_orbit {x : X} (g : ℕ → RenamingGroup)
    (h : ∀ N, pairing2 (boxSum (fun i => g i • x) N) (g N • x) = 0) : InFixedPolar x := fun p hp => by
  have hn : ∀ i, norm2 (g i • x) = norm2 x := fun i => by
    rw [norm2, norm2, ← dist_smul (g i) x 0, action_zero]
  have e : ∀ i, pairing2 p (g i • x) = pairing2 x p := fun i => by rw [inner_comm, ← inner_smul_smul2 (g i) x p, hp]
  refine nonpos_of_nat_mul_le_sqrt (D := norm2 x * norm2 p) fun N _ => ?_
  have h₁ := sum_inner_le_inner_sum p (fun i => g i • x) N
  have h₂ := abs_inner_le_norm_mul_norm p (boxSum (fun i => g i • x) N)
  rw [norm_box_sum_of_orthogonal (normOf_nonneg x) hn h N] at h₂
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  nlinarith [le_abs_self (pairing2 p (boxSum (fun i => g i • x) N))]
theorem norm_box_sum_swaps_le {I σ J} (h : DisjointSupportSwaps ∅ I σ J) {x : X} (hN : InFixedPolar x)
    (hx : SupportedOn I x) {N : ℕ} (pos : 0 < N) :
    norm2 (boxSum (fun i => σ i • x) N) ≤ norm2 x * √N := by
  have hm := dist_swap_average_sq_le h (u := x) (by simpa using hx) pos
  rw [support_proj_empty_eq_fixed_proj hx, (fixed_polar_iff_fixed_proj_eq_zero x).1 hN, ← norm2, boxAverage, normOf_smul] at hm
  have hNPos7 : (0 : ℝ) < N := by exact_mod_cast pos
  push_cast at hm
  rw [mul_pow, inv_pow, ← div_eq_inv_mul, div_le_div_iff₀ (by positivity) hNPos7] at hm
  rw [← Real.sqrt_sq (normOf_nonneg x), ← Real.sqrt_mul (sq_nonneg _)]
  exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith))
end Cone

variable {K : Type} [Field K] {W : EquivariantModel K} {ι : Type} [Fintype ι]

theorem first_moment_eq_zero_of_fixed_polar {x : W.M.F} (h : InFixedPolar x) : x.mean2 = 0 := by
  have e : ∀ c : ℝ, pairing2 x ((0 : W.M.F).translate2 c) = c * x.mean2 := fun c => by
    rw [Filtration2.inner_translate_right]; simp
  have inv : ∀ c : ℝ, GloballyFixed ((0 : W.M.F).translate2 c) := fun c g => by
    rw [W.smul_eq_actOn, W.actOn_shift, W.actOn_zero]
  have h₁ := h _ (inv 1)
  have h₂ := h _ (inv (-1))
  rw [e] at h₁ h₂
  linarith
theorem sum_degree_le_degree_box_sum (z : ℕ → W.M.F) (S : W.M.Sub ι) (N : ℕ) :
    ∑ i ∈ Finset.range N, degree5 (z i) S ≤ degree5 (boxSum z N) S := by
  have hDegZero2 : degree5 (0 : W.M.F) S = 0 := by
    cases isEmpty_or_nonempty ι
    · simp [degree5, degree_integrand_eq_zero_of_is_empty]
    · rw [degree_eq_card_mul_gram, normOf_eq_zero.1 ((norm_pow_filtration ι 0).trans (normOf_eq_zero.2 rfl)), inner_zero_right2,
        mul_zero]
  induction N with
  | zero => rw [Finset.sum_range_zero]; exact hDegZero2.symm.le
  | succ n ih =>
    rw [Finset.sum_range_succ, boxSum]
    linarith [add_degree_le_degree_box (boxSum z n) (z n) S]
theorem degree_smul_map (g : RenamingGroup) (x : W.M.F) (S : W.M.Sub ι) :
    degree5 (g • x) ((W.act.hom g).app ι S) = degree5 x S := by
  have e : weightedIndicatorSum (g • x) ((W.act.hom g).app ι S) = weightedIndicatorSum x S := funext fun a => by
    rw [weightedIndicatorSum, weightedIndicatorSum, smul_step, ← SubmoduleModel.Hom.app_pow, ← SubmoduleModel.Hom.app_inf, W.hActDim, W.hActDim]
  simp only [degree5, e]
theorem supported_on_of_adapted {I : Finset CoordSlot} {x : PartitionPath CoordSlot} (h : x.AdaptedTo I) : SupportedOn I (W.F x) :=
  supported_of_adapted_path h
theorem exists_disjoint_support_of_generated {I : Finset CoordSlot} {S : W.M.Sub ι} (hS : SubmoduleModel.Generated (disjointGenerators W I) ι S) :
    ∃ I', Disjoint I I' ∧ ∀ (g : RenamingGroup) J, Renaming g.1 J → Disjoint I' J →
      (W.act.hom g).app ι S = S := by
  have key : ∃ I', Disjoint I I' ∧ SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted W.F I') ι S := by
    induction hS with
    | gen hU => obtain ⟨I', hd, hU⟩ := hU; exact ⟨I', hd, .gen hU⟩
    | bot => exact ⟨∅, Finset.disjoint_empty_right _, .bot _⟩
    | inf _ _ a b | sup _ _ a b =>
      obtain ⟨I₁, d₁, a⟩ := a
      obtain ⟨I₂, d₂, b⟩ := b
      refine ⟨I₁ ∪ I₂, Finset.disjoint_union_right.2 ⟨d₁, d₂⟩, ?_⟩
      constructor
      exacts [a.mono fun _ hU => .gen (supported_steps_mono (by simp) hU),
        b.mono fun _ hU => .gen (supported_steps_mono (by simp) hU)]
    | map t _ a => obtain ⟨I', d, a⟩ := a; exact ⟨I', d, a.map t⟩
    | comap t _ a => obtain ⟨I', d, a⟩ := a; exact ⟨I', d, a.comap t⟩
  obtain ⟨I', hd, hw⟩ := key
  exact ⟨I', hd, fun g J hg hIndexJ => SubmoduleModel.Hom.app_eq_of_eq_on_generators (W.act.hom g) (ψ := SubmoduleModel.Hom.id2 _)
    (fun U hU => move_supported_step_eq hg hIndexJ.symm hU) hw⟩
theorem degree_nonpos_of_disjoint_generated {I : Finset CoordSlot} {x : W.M.F} (hN : InFixedPolar x) (hx : SupportedOn I x) {S : W.M.Sub ι}
    (hS : SubmoduleModel.Generated (disjointGenerators W I) ι S) : degree5 x S ≤ 0 := by
  obtain ⟨I', hd, fix⟩ := exists_disjoint_support_of_generated hS
  obtain ⟨σ, J, hc, hIndexJ⟩ := exists_disjoint_support_swaps (Finset.disjoint_empty_left I) I'
  obtain ⟨C, hC, hfv⟩ := exists_degree_le_mul_norm S
  have e : ∀ i, degree5 (σ i • x) S = degree5 x S := fun i => by
    rw [← degree_smul_map (σ i) x S, fix (σ i) _ (hc.swap_action i).renaming.1
      (Finset.disjoint_union_right.2 ⟨hd.symm, (hIndexJ i).symm⟩)]
  refine nonpos_of_nat_mul_le_sqrt (D := C * norm2 x) fun N hNPos7 => ?_
  have h₁ := sum_degree_le_degree_box_sum (fun i => σ i • x) S N
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  linarith [hfv (boxSum (fun i => σ i • x) N),
    mul_le_mul_of_nonneg_left (norm_box_sum_swaps_le hc hN hx hNPos7) hC]
theorem degree_zero_of_disjoint_generated {I : Finset CoordSlot} {x : W.M.F} (hN : InFixedPolar x) (hx : SupportedOn I x)
    (ind : ∀ U ∈ disjointGenerators W I, pairing2 (Filtration2.indicator2 U) x = 0) {S : W.M.Sub ι}
    (hS : SubmoduleModel.Generated (disjointGenerators W I) ι S) : degree5 x S = 0 :=
  degree_zero_of_generated (first_moment_eq_zero_of_fixed_polar hN) (fun _ _ _ hS' => degree_nonpos_of_disjoint_generated hN hx hS')
    (fun U hU => (degree_eq_gram_indicator x U).trans (ind U hU)) hS
theorem gram_zero_of_steps_disjoint_generated {I : Finset CoordSlot} {x y : W.M.F} (hN : InFixedPolar x) (hx : SupportedOn I x)
    (ind : ∀ U ∈ disjointGenerators W I, pairing2 (Filtration2.indicator2 U) x = 0) (hy : StepsDisjointGenerated W I y) : pairing2 x y = 0 :=
  gram_zero_of_steps_in_approx_closure (first_moment_eq_zero_of_fixed_polar hN) (fun _ hS => degree_zero_of_disjoint_generated hN hx ind hS) hy
theorem gram_indicator_of_dim_inf_mul {U : W.M.Sub Unit} {x : W.M.F}
    (h : ∀ a, size2 (U ⊓ x.step a) = size2 U * size2 (x.step a)) :
    pairing2 (Filtration2.indicator2 U) x = size2 U * x.mean2 := by
  have e : ∀ a, weightedIndicatorSum x U a = size2 U * weightedIndicatorSum x (⊤ : W.M.Sub Unit) a := fun a => by
    simp only [weightedIndicatorSum, SubmoduleModel.Sub.pow_unit, top_inf_eq, h, FiniteRankModel.dim_top, Fintype.card_unit, Nat.cast_one,
      one_mul, W.mass]
    split_ifs <;> ring
  have e' : degree5 x U = size2 U * degree5 x (⊤ : W.M.Sub Unit) := by simp only [degree5, e, integral_const_mul]
  rw [← degree_eq_gram_indicator, e', degree_top2]
  simp
end AuxiliaryTheory.PrimeCoordinates
