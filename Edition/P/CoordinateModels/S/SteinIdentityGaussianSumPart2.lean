/- Reading edition
Proves a Stein-type identity for weighted support sums. Approximates them by normalized
sums of independent variables, bounds the error by third moments, and lets the scale grow
to get exact equality.
-/

module

public import P.PrimeCoordinates.W.WeightedSupportSumMomentBoundsPart2
public import P.Auxiliary.S.SteinCharacterizationOfGaussian
import all P.PrimeCoordinates.W.WeightedSupportSumMomentBoundsPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open PrimeCoordinates MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] (D : WeightedSupportSystem W)
  {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, isAdmissibleWeight p (γ α))
  {E : σ → SampleDomain → ZMod p} (hE : Uniform2 fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : Filtration2.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.digitPartition (γ α) (E α)))
include rep

private theorem integral_coord_mul_remainder_eq_zero (j : σ) {F : ℝ → ℝ} (hF : BoundedMeasurable F) :
    ∫ ω, X j ω * F (∑ i, X i ω - X j ω) ∂ν = 0 := by
  have hIndepExceptJ := hE.reindex3 (Subtype.val_injective (p := (· ≠ j)))
  have fix := D.fixed_weighted_support_sum (fun i : {i // i ≠ j} => hγ i) hIndepExceptJ
  exact D.integral_mul_measurable_pair_eq_zero (hγ j) (hE.one2 j) hIndepExceptJ.1 fix fix
    (D.gram_weighted_support_eq_zero (hγ j) hE (fun i : {i // i ≠ j} => i.2) fix)
    (D.gram_weighted_support_eq_zero (hγ j) hE (fun i => i.2) fix)
    (rep j) (D.rep_sum_except rep j) (D.rep_sum_except rep j) (F := fun z => F z.1)
    (hF.measurable_coe_real.comp measurable_fst)
    (hF.integrable_mul_comp (D.weighted_support_rep_has_all_moments (hγ j) (hE.one2 j) (rep j)).integrable2
      (D.has_all_moments_sum_except hγ hE rep j).measurable_coe_real)
private theorem integral_sq_mul_remainder (hp : 3 ≤ p) (j : σ) {F : ℝ → ℝ} (hF : BoundedMeasurable F) :
    ∫ ω, X j ω ^ 2 * F (∑ i, X i ω - X j ω) ∂ν =
      norm2 (D.digitPartition (γ j) (E j)) ^ 2 * ∫ ω, F (∑ i, X i ω - X j ω) ∂ν := by
  have V := (D.has_all_moments_sum_except hγ hE rep j).measurable_coe_real
  refine Filtration2.Flat.integral_sq_mul_of_constant_tail_ratio (rep j) (D.rep_sum_except rep j) (fun a => ?_) hF.measurable_coe_real
    (hF.integrable_mul_comp ((D.weighted_support_rep_has_all_moments (hγ j) (hE.one2 j) (rep j)).pow 2).integrable2 V) (hF.integrable2 V)
  exact D.weighted_tail_eq_val_mul_sq_norm (fun i : {i // i ≠ j} => hγ i)
    (hE.reindex3 (Equiv.optionSubtypeNe j).injective) a hp (hγ j)
private theorem stein_error_le_moments (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : SteinTest f f' L) :
    |∫ ω, (∑ i, X i ω) * f (∑ i, X i ω) ∂ν -
        (∑ j, norm2 (D.digitPartition (γ j) (E j)) ^ 2) * ∫ ω, f' (∑ i, X i ω) ∂ν| ≤
      L * ∑ j, (∫ t, |t| ^ 3 ∂(D.digitPartition (γ j) (E j)).extendedGroupLaw +
        norm2 (D.digitPartition (γ j) (E j)) ^ 2 * ∫ t, |t| ∂(D.digitPartition (γ j) (E j)).extendedGroupLaw) := by
  have key := h.val_sum_le_log_card (fun α => D.weighted_support_rep_has_all_moments (hγ α) (hE.one2 α) (rep α)) (fun _ => sq_nonneg _)
    (fun j => integral_coord_mul_remainder_eq_zero D hγ hE rep j h.bdd) (fun j => integral_sq_mul_remainder D hγ hE rep hp j h.derivBounded)
  simpa only [fun j => Filtration2.Flat.integral_law_eq_integral_comp (rep j) (F := fun t => |t| ^ 3) (by fun_prop),
    fun j => Filtration2.Flat.integral_law_eq_integral_comp (rep j) (F := fun t => |t|) (by fun_prop)] using key
end Flat

private theorem exists_flat_normalized_sum_representation {N q : ℕ} (hq : q = p ^ (2 * N)) :
    ∃ (E' : (Σ _ : σ, Fin q) → SampleDomain → ZMod p)
    (_ : Uniform2 fun ω j => E' j ω) (ν : Measure ((Σ _ : σ, Fin q) → ℝ)) (_ : IsFiniteMeasure ν)
    (Φ : Filtration2.Flat (W.M.Sub Unit) ν), (∀ j, Φ.Rep (fun ω => ω j) (D.digitPartition (γ j.1) (E' j))) ∧
      ∀ F : ℝ → ℝ, Measurable F →
        ∫ s, F s ∂(D.weightedSum7 γ E).extendedGroupLaw = ∫ ω, F (((p : ℝ) ^ N)⁻¹ * ∑ j, ω j) ∂ν := by
  obtain ⟨E', hRenamed⟩ := exists_nondegenerate_family p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ :=
    D.power2 (fun _ => q) (fun _ => hq ▸ pow_pos (Fact.out : p.Prime).pos _) hE hRenamed
  obtain ⟨ν, fin, Φ, rep⟩ := D.exists_flat_coordinate_representation hRenamed id (fun j => γ j.1) fun j => hγ j.1
  have root : (((NNReal.sqrt q)⁻¹ : ℝ≥0) : ℝ) = ((p : ℝ) ^ N)⁻¹ := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, hq, Nat.cast_pow, pow_mul',
      Real.sqrt_sq (by positivity)]
  have left : FiniteRankModel.mapFiltration φ hφ (coneSum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩)) = D.weightedSum7 γ E := by
    rw [map_filtration_box_sum]
    exact congrArg _ (funext fun α => (hx α ⟨γ α, hγ α⟩).1)
  have right : Φ.Rep (fun ω => ∑ α, ((p : ℝ) ^ N)⁻¹ * ∑ l, ω ⟨α, l⟩)
      (FiniteRankModel.mapFiltration ψ hψ (coneSum Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))) := by
    rw [map_filtration_box_sum]
    refine rep_finset_box_sum _ fun α => ?_
    simp only [(hx α ⟨γ α, hγ α⟩).2, D.weighted_support_comp_even_power (hγ α) (hRenamed.one2 _) hq, ← root]
    exact Φ.smul _ (rep_finset_box_sum _ fun l => rep ⟨α, l⟩)
  refine ⟨E', hRenamed, ν, fin, Φ, rep, fun F hF => ?_⟩
  rw [← left, isoTransfer_preserves_total, ← isoTransfer_preserves_total ψ hψ, Filtration2.Flat.integral_law_eq_integral_comp right hF]
  simp only [← Finset.mul_sum, Fintype.sum_sigma]
private theorem stein_error_le_scaled_moments (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : SteinTest f f' L) (N : ℕ) :
    |∫ s, s * f s ∂(D.weightedSum7 γ E).extendedGroupLaw -
        (∑ α, norm2 (D.digitPartition (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.weightedSum7 γ E).extendedGroupLaw| ≤
      ((p : ℝ) ^ N)⁻¹ * (L * ∑ α, (∫ t, |t| ^ 3 ∂(D.digitPartition (γ α) (E α)).extendedGroupLaw +
        norm2 (D.digitPartition (γ α) (E α)) ^ 2 * ∫ t, |t| ∂(D.digitPartition (γ α) (E α)).extendedGroupLaw)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ (2 * N) := ⟨_, rfl⟩
  obtain ⟨E', hRenamed, ν, _, Φ, rep, law⟩ := exists_flat_normalized_sum_representation D hγ hE hq
  set u : ℝ := ((p : ℝ) ^ N)⁻¹ with hu
  have hu0 : 0 ≤ u := by positivity
  have huSqMul : u ^ 2 * q = 1 := by
    rw [hu, hq, inv_pow, ← pow_mul, Nat.cast_pow, mul_comm N 2]
    exact inv_mul_cancel₀ (by positivity)
  have hDegEq : ∀ j : Σ _ : σ, Fin q, (D.digitPartition (γ j.1) (E' j)).extendedGroupLaw = (D.digitPartition (γ j.1) (E j.1)).extendedGroupLaw :=
    fun j => D.weighted_support_law_eq hγ j.1 (hRenamed.one2 j) (hE.one2 j.1)
  have hc : ∀ j : Σ _ : σ, Fin q,
      norm2 (D.digitPartition (γ j.1) (E' j)) ^ 2 = norm2 (D.digitPartition (γ j.1) (E j.1)) ^ 2 := fun j => by
    rw [Filtration2.norm_sq_eq_integral_sq, Filtration2.norm_sq_eq_integral_sq, hDegEq]
  have main := stein_error_le_moments D (fun j => hγ j.1) hRenamed rep hp (h.scale_transfer_props u)
  beta_reduce at main
  simp only [hc, hDegEq, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, integral_const_mul] at main
  rw [law (fun s => s * f s) (measurable_id.mul h.bdd.measurable_coe_real), law _ h.derivBounded.measurable_coe_real]
  simp only [mul_assoc, integral_const_mul, ← Finset.mul_sum, Fintype.sum_sigma] at main ⊢
  have fin : ∀ A B C R : ℝ, |A - q * (C * (u * B))| ≤ u ^ 2 * (L * (q * R)) →
      |u * A - C * B| ≤ u * (L * R) := fun A B C R hm => by
    have key : u * A - C * B = u * (A - q * (C * (u * B))) := by linear_combination (C * B) * huSqMul
    rw [key, abs_mul, abs_of_nonneg hu0]
    exact (mul_le_mul_of_nonneg_left hm hu0).trans_eq (by linear_combination u * L * R * huSqMul)
  exact fin _ _ _ _ main
theorem weightedSupportSum_stein_identity (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : SteinTest f f' L) :
    ∫ s, s * f s ∂(D.weightedSum7 γ E).extendedGroupLaw =
      (∑ α, norm2 (D.digitPartition (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.weightedSum7 γ E).extendedGroupLaw := by
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' (x := atTop) ?_ fun N =>
    stein_error_le_scaled_moments D hγ hE hp h N))
  have one : (1 : ℝ) < p := Nat.one_lt_cast.2 (by omega)
  convert (tendsto_pow_atTop_atTop_of_one_lt one).inv_tendsto_atTop.mul_const _ using 2
  simp
end AuxiliaryTheory.CoordinateModels
