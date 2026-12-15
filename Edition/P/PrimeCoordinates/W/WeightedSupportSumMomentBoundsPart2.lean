/- Reading edition
Bounds even moments of weighted support sums by expanding powers of independent summands.
Establishes integrability, a superadditive squared-norm inequality and a recursive moment
estimate showing that all moments exist when p ≥ 3.
-/

module

public import P.PrimeCoordinates.W.WeightedTailSecondMomentFormulaPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] (D : WeightedSupportSystem W)
namespace WeightedSupportSystem
variable {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, isAdmissibleWeight p (γ α))
  {E : σ → SampleDomain → ZMod p} (hE : Uniform2 fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : Filtration2.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.digitPartition (γ α) (E α)))
include rep
omit [W.IsDense] [IsFiniteMeasure ν] hγ hE in
private theorem rep_sum_except (j : σ) :
    Φ.Rep (fun ω => ∑ i, X i ω - X j ω) (D.weightedSum7 (fun i : {i // i ≠ j} => γ i) fun i => E i) := by
  have e : (fun ω => ∑ i, X i ω - X j ω) = fun ω => ∑ i : {i // i ≠ j}, X i ω := funext fun ω => by
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ j)]
    exact Finset.sum_subtype _ (by simp) _
  rw [e]
  exact rep_finset_box_sum _ fun i => rep i
private theorem has_all_moments_sum_except (j : σ) : HasAllMoments ν fun ω => ∑ i, X i ω - X j ω :=
  (HasAllMoments.sum2 _ fun i _ => D.weighted_support_rep_has_all_moments (hγ i) (hE.one2 i) (rep i)).sub2
    (D.weighted_support_rep_has_all_moments (hγ j) (hE.one2 j) (rep j))
private theorem integral_mul_sum_sub_pow_eq_zero (j : σ) (n : ℕ) : ∫ ω, X j ω * (∑ i, X i ω - X j ω) ^ n ∂ν = 0 := by
  have hR := hE.reindex3 (τ := {i // i ≠ j}) Subtype.val_injective
  have hGammaExceptJ := D.fixed_weighted_support_sum (fun i : {i // i ≠ j} => hγ i) hR
  have hGammaAtJ := D.gram_weighted_support_eq_zero (hγ j) hE (i := Subtype.val) (fun t => t.2) hGammaExceptJ
  have r := D.rep_sum_except rep j
  exact D.integral_mul_measurable_pair_eq_zero (hγ j) (hE.one2 j) hR.1 hGammaExceptJ hGammaExceptJ hGammaAtJ hGammaAtJ (rep j) r r
    (F := (·.1 ^ n)) (by fun_prop)
    ((D.weighted_support_rep_has_all_moments (hγ j) (hE.one2 j) (rep j)).mul ((D.has_all_moments_sum_except hγ hE rep j).pow n)).integrable2
private theorem integral_sq_mul_sum_sub_pow (hp : 3 ≤ p) (j : σ) (n : ℕ) :
    ∫ ω, X j ω ^ 2 * (∑ i, X i ω - X j ω) ^ n ∂ν =
    norm2 (D.digitPartition (γ j) (E j)) ^ 2 * ∫ ω, (∑ i, X i ω - X j ω) ^ n ∂ν := by
  have hO := D.has_all_moments_sum_except hγ hE rep j
  exact Filtration2.Flat.integral_sq_mul_of_constant_tail_ratio (rep j) (D.rep_sum_except rep j) (fun a => D.weighted_tail_eq_val_mul_sq_norm
    (fun i : {i // i ≠ j} => hγ i) (hE.reindex3 (Equiv.optionSubtypeNe j).injective) a hp (hγ j))
    (F := (· ^ n)) (by fun_prop)
    (((D.weighted_support_rep_has_all_moments (hγ j) (hE.one2 j) (rep j)).pow 2).mul (hO.pow n)).integrable2 (hO.pow n).integrable2
private theorem integral_sum_even_pow_succ_le (hp : 3 ≤ p) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∫ ω, (∑ i, X i ω) ^ (2 * m + 2) ∂ν ≤ (2 * m + 1) * ((1 + δ) ^ (2 * m) *
      ((∑ j, ∫ ω, X j ω ^ 2 ∂ν) * ∫ ω, (∑ i, X i ω) ^ (2 * m) ∂ν) +
        (1 + δ⁻¹) ^ (2 * m) * ∑ j, ∫ ω, X j ω ^ (2 * m + 2) ∂ν) :=
  integral_even_pow_sum_le (fun j => D.weighted_support_rep_has_all_moments (hγ j) (hE.one2 j) (rep j))
    (fun j => integral_nonneg fun ω => sq_nonneg _) hδ m (D.integral_mul_sum_sub_pow_eq_zero hγ hE rep) fun j =>
      Filtration2.Flat.norm_sq_eq_weighted_step_sum (rep j) ▸ D.integral_sq_mul_sum_sub_pow hγ hE rep hp j (2 * m)
end Flat

theorem integrable_pow_support_sum (n : ℕ) : Integrable (fun t : ℝ => t ^ n) (D.weightedSum7 γ E).extendedGroupLaw := by
  obtain ⟨ν, _, Φ, rep⟩ := D.exists_flat_coordinate_representation hE (·) γ hγ
  exact (Filtration2.Flat.integrable_law_iff (rep_finset_box_sum _ rep) (by fun_prop)).2
    ((HasAllMoments.sum2 _ fun i _ => D.weighted_support_rep_has_all_moments (hγ i) (hE.one2 i) (rep i)).pow n).integrable2
theorem sum_sq_norm_le_sq_norm_support_sum : ∑ α, norm2 (D.digitPartition (γ α) (E α)) ^ 2 ≤ norm2 (D.weightedSum7 γ E) ^ 2 := by
  obtain ⟨ν, _, Φ, rep⟩ := D.exists_flat_coordinate_representation hE (·) γ hγ
  have hX := fun α => D.weighted_support_rep_has_all_moments (hγ α) (hE.one2 α) (rep α)
  have hU := HasAllMoments.sum2 Finset.univ fun α _ => hX α
  rw [weightedSum7, Filtration2.Flat.norm_sq_eq_weighted_step_sum (rep_finset_box_sum Finset.univ rep)]
  refine le_of_eq ?_
  calc ∑ α, norm2 (D.digitPartition (γ α) (E α)) ^ 2 = ∑ α, ∫ ω, ω α * ∑ i, ω i ∂ν :=
        Finset.sum_congr rfl fun α _ => ?_
    _ = _ := by
      rw [← integral_finsetSum _ fun α _ => ((hX α).mul hU).integrable2]
      simp only [← Finset.sum_mul, sq]
  rw [Filtration2.Flat.norm_sq_eq_weighted_step_sum (rep α), eq_comm, ← sub_eq_zero,
    ← integral_sub ((hX α).mul hU).integrable2 ((hX α).pow 2).integrable2]
  simpa [mul_sub, sq] using D.integral_mul_sum_sub_pow_eq_zero hγ hE rep α 1
omit [W.IsDense] [Fintype σ] [DecidableEq σ] hE in
private theorem weighted_support_law_eq (α : σ) {e e' : SampleDomain → ZMod p} (he : Uniform2 e) (hOneLeE4 : Uniform2 e') :
    (D.digitPartition (γ α) e).extendedGroupLaw = (D.digitPartition (γ α) e').extendedGroupLaw := by
  obtain ⟨g, hg⟩ := conj' he.1 hOneLeE4.1 fun c => (he.2 c).trans (hOneLeE4.2 c).symm
  rw [← hg, ← D.eqv (γ α) (hγ α) g e he]
  exact (smul_preserves_law_moment g _).1.symm
theorem even_moment_le_prime_power_error (hp : 3 ≤ p) (m N : ℕ) {t : ℝ} (ht : t = ((p : ℝ) ^ N)⁻¹) :
    ∫ s, s ^ (2 * m + 2) ∂(D.weightedSum7 γ E).extendedGroupLaw ≤ (2 * m + 1) * ((1 + t) ^ (2 * m) *
      ((∑ α, norm2 (D.digitPartition (γ α) (E α)) ^ 2) * ∫ s, s ^ (2 * m) ∂(D.weightedSum7 γ E).extendedGroupLaw) +
        (t ^ 2 + t) ^ (2 * m) * ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.digitPartition (γ α) (E α)).extendedGroupLaw) := by
  have u0 : (0 : ℝ) < (p : ℝ) ^ N := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) N
  have t0 : 0 < t := ht ▸ inv_pos.2 u0
  generalize hq : p ^ (4 * N) = q
  obtain ⟨E', hESpec⟩ := exists_nondegenerate_family p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ :=
    D.power2 (fun _ => q) (fun _ => hq ▸ pow_pos (Fact.out : p.Prime).pos _) hE hESpec
  generalize hc : (NNReal.sqrt q)⁻¹ = c
  have hCEqTSq : (c : ℝ) = t ^ 2 := by
    rw [← hc, NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, ← hq, Nat.cast_pow, ht,
      show (p : ℝ) ^ (4 * N) = (((p : ℝ) ^ N) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
      inv_pow]
  have e1 : (c : ℝ) ^ 2 * q = 1 := by
    rw [hCEqTSq, ht, ← hq, Nat.cast_pow, ← mul_inv_cancel₀ (pow_ne_zero 4 u0.ne')]
    ring
  have law := (isoTransfer_preserves_total φ hφ (coneSum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))).trans
    (isoTransfer_preserves_total ψ hψ _).symm
  simp only [map_filtration_box_sum, hx, hc,
    D.weighted_support_comp_even_power (hγ _) (hESpec.one2 _) (n := 2 * N) (hq.symm.trans (by ring))] at law
  obtain ⟨ν, _, Φ, rep⟩ := D.exists_flat_coordinate_representation hESpec (·) (fun j => γ j.1) fun j => hγ j.1
  have hSumMomentsEq : ∀ k : ℕ, ∫ s, s ^ k ∂(D.weightedSum7 γ E).extendedGroupLaw = ∫ ω, (∑ j, (c : ℝ) * ω j) ^ k ∂ν := fun k => by
    rw [weightedSum7, law, Filtration2.Flat.integral_law_eq_integral_comp
      (rep_finset_box_sum _ fun α => Φ.smul c (rep_finset_box_sum _ fun l => rep ⟨α, l⟩)) (F := (· ^ k)) (by fun_prop)]
    simp only [Fintype.sum_sigma, Finset.mul_sum]
  have hCoordMomentsEq : ∀ (j : Σ _ : σ, Fin q) k, ∫ ω, ((c : ℝ) * ω j) ^ k ∂ν =
      (c : ℝ) ^ k * ∫ s, s ^ k ∂(D.digitPartition (γ j.1) (E j.1)).extendedGroupLaw := fun j k => by
    rw [← D.weighted_support_law_eq hγ j.1 (hESpec.one2 j) (hE.one2 j.1), Filtration2.Flat.integral_law_eq_integral_comp (rep j) (F := (· ^ k))
      (by fun_prop), ← integral_const_mul]
    simp only [mul_pow]
  have key := D.integral_sum_even_pow_succ_le (X := fun j (ω : _ → ℝ) => c * ω j) (fun j => (hγ j.1).smul c) hESpec
    (fun j => by rw [D.smul (hγ j.1) (hESpec.one2 j) c]; exact Φ.smul c (rep j)) hp t0 m
  simp only [hCoordMomentsEq, Fintype.sum_sigma, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum] at key
  rw [← mul_assoc ((c : ℝ) ^ 2), e1, one_mul, ← mul_assoc ((c : ℝ) ^ (2 * m + 2)), show (c : ℝ) ^
    (2 * m + 2) * q = c ^ (2 * m) by linear_combination (c : ℝ) ^ (2 * m) * e1] at key
  simp only [hSumMomentsEq, Filtration2.norm_sq_eq_integral_sq, Fintype.sum_sigma, ← Finset.mul_sum]
  refine key.trans_eq ?_
  rw [show t ^ 2 + t = (1 + t⁻¹) * c by
    rw [hCEqTSq, add_mul, one_mul, sq, ← mul_assoc, inv_mul_cancel₀ t0.ne', one_mul], mul_pow]
  ring
theorem even_moment_recursion (hp : 3 ≤ p) {m : ℕ} (hm : m ≠ 0) : ∫ s, s ^ (2 * m + 2) ∂(D.weightedSum7 γ E).extendedGroupLaw ≤
    (2 * m + 1) * (norm2 (D.weightedSum7 γ E) ^ 2 * ∫ s, s ^ (2 * m) ∂(D.weightedSum7 γ E).extendedGroupLaw) := by
  have ht : Tendsto (fun N : ℕ => ((p : ℝ) ^ N)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  have key : ∀ a b r : ℝ, (∀ N : ℕ, a ≤ (fun t : ℝ => (2 * m + 1) * ((1 + t) ^ (2 * m) * b +
      (t ^ 2 + t) ^ (2 * m) * r)) ((p : ℝ) ^ N)⁻¹) → a ≤ (2 * m + 1) * b := fun a b r h =>
    (ge_of_tendsto' (((by fun_prop : Continuous fun t : ℝ => (2 * m + 1) * ((1 + t) ^ (2 * m) * b +
      (t ^ 2 + t) ^ (2 * m) * r)).tendsto 0).comp ht) h).trans_eq (by simp [hm])
  exact (key _ _ _ fun N => D.even_moment_le_prime_power_error hγ hE hp m N rfl).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (D.sum_sq_norm_le_sq_norm_support_sum hγ hE)
      (integral_nonneg fun s => (even_two_mul m).pow_nonneg s)) (by positivity))
theorem support_sum_has_gaussian_moments (hp : 3 ≤ p) : HasGaussianMoments (D.weightedSum7 γ E) := fun k => ⟨D.integrable_pow_support_sum hγ hE _, by
  induction k with
  | zero => simp [(Filtration2.distribution_univ (D.weightedSum7 γ E)).trans W.mass]
  | succ k ih =>
    rcases k with _ | k
    · simp [Filtration2.norm_sq_eq_integral_sq]
    refine (D.even_moment_recursion hγ hE hp k.succ_ne_zero).trans <| (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ih (by positivity)) (by positivity)).trans_eq ?_
    rw [show 2 * (k + 1 + 1) - 1 = 2 * k + 1 + 2 by omega,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_add_two]
    push_cast
    ring⟩
end WeightedSupportSystem

end AuxiliaryTheory.PrimeCoordinates
