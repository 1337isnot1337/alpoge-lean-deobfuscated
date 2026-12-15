/- Reading edition
Uses unipotent shear matrices with distinct integer translations to build branching data,
then bounds distances and norms of interpolated step points through elementary quadratic
inequalities with logarithmic scale constants.
-/

module

public import P.AuxiliaryBounds.U.UnitIntervalModelEstimates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Branch2
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone

theorem mul_sub_le_of_sq_sub_le {a b Z S β m : ℝ} (hS : 0 ≤ S) (hSLeZ2 : S ≤ Z) (ha : |a - Z| ≤ β)
    (hb : |b - S| ≤ β) (hm : Z ^ 2 - S ^ 2 ≤ 2 * m) : b * (a - b) ≤ m + 2 * β * Z + 2 * β ^ 2 := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := And.intro (abs_le.1 ha) (abs_le.1 hb)
  nlinarith [sq_nonneg (Z - S), sq_nonneg (a - Z - 2 * (b - S))]

def branchSpace (k : ℕ) (v : Fin k) : ℤ := -((v : ℕ) : ℤ)

theorem branch_space_injective (K : Type*) [Ring K] (p : ℕ) [CharP K p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v => (branchSpace k v : K) := by
  intro v w h
  simp only [branchSpace, Int.cast_neg, Int.cast_natCast, neg_inj] at h
  exact Fin.ext (((CharP.natCast_eq_natCast K p).1 h).eq_of_lt_of_lt (v.2.trans_le hk)
    (w.2.trans_le hk))

theorem int_matrix_cast_eq_branch_chart_matrix (K : Type) [Field K] {k : ℕ} (v : Fin k) :
    intMatrixCast K !![1, ((v : ℕ) : ℤ); 0, 1] = LocalModels.chartMatrix (((branchSpace k v : ℤ) : K) : OnePoint K) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [intMatrixCast, branchSpace, LocalModels.chartMatrix]

def chartData {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ}
    (hk : Function.Injective fun v => (branchSpace k v : K))
    (z : Fin k → M.F) (R : ℕ) (hz : ∀ v, LocalModels.IsIntegerStep (z v) R) : LocalModels.Data2 M k where
  g v := intMatrixCast K !![1, ((v : ℕ) : ℤ); 0, 1]
  det v := by simp [intMatrixCast, Matrix.det_fin_two]
  pairwise_first_rows_independent v w h e := h (hk (by simpa [intMatrixCast, branchSpace, eq_comm] using e))
  z := z
  R _ := R
  int := hz

theorem is_adapted_of_cast_add_ne_zero {K : Type} [Field K] {M : FiniteRankModel.{0} K} {k : ℕ} (D : LocalModels.Data2 M k)
    (hg : ∀ v, D.g v = intMatrixCast K !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : ∀ v : Fin k, ((Q + (v : ℕ) : ℤ) : K) ≠ 0) :
    D.IsAdapted ((Q : K), ((1 : ℤ) : K)) := by
  refine ⟨fun h => by simpa using congrArg Prod.snd h, fun v => ?_⟩
  simpa [LocalModels.Data2.ratio_scalar_descends, hg, intMatrixCast, add_comm] using hQ v

variable {p : ℕ} [Fact p.Prime] [NeZero p] {ambient : ResidueClosureModel p} {n j k : ℕ} {lam η α : ℝ}
  (S : DenseTowerRealization ambient n lam η)

theorem dist_genericFiber_le (hk : k ≤ p) (D : LocalModels.Data2 ambient.M k)
    (hg : ∀ v, D.g v = intMatrixCast _ !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : D.IsAdapted (Q, (1 : ℤ))) (x : Fin k → S.W.M.F) :
    dist (D.eval2 (Q, (1 : ℤ))) (S.shiftIncrement (hDataZ p (branchSpace k) x Q)) ≤ ∑ v, dist (D.z v) (S.shiftIncrement (x v)) := by
  have hc := branch_space_injective (PrimeFieldClosure p) p hk
  have h := fibre_interp_int_eq_generic_fiber p hc ambient.mass D (fun v => (hg v).trans (int_matrix_cast_eq_branch_chart_matrix _ v)) Q
  rw [Int.cast_one] at hQ
  rw [LocalModels.Data2.h, D.supportFiltration_eval_of_adapted hQ] at h
  rw [Int.cast_one, ← h, DenseTowerRealization.shiftIncrement, ← map_filtration_of_dim_preserving p hc]
  exact dist_fibre_interp_int_le_sum p hc _ _ Q

def component2 {W : ResidueClosureModel p} (T : TowerConstants2 W n lam η) (j : ℕ) (α : ℝ) (E E' : SampleDomain → ZMod (p ^ n)) : W.M.F :=
  loNNReal η lam • (T.interpolateGenerators j α E ⊞₂ T.G j E')

theorem dist_smul_pushforward_shifted_step_le {s : Sc} (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) {X Y : SampleDomain → ℤ} (hX : Loc X)
    (hY : Loc Y) {z : ambient.M.F} {δ : ℝ}
    (h : ∀ E E', PrimePowerApproximation s E X → PrimePowerApproximation s E' Y → dist z (S.shiftIncrement (component2 S.T j α E E')) ≤ δ) (g : RenamingGroup)
    {E E' : SampleDomain → ZMod (p ^ n)} (hE : PrimePowerApproximation s E (rename2 g X)) (hRenamed : PrimePowerApproximation s E' (rename2 g Y)) :
    dist (g • z) (S.shiftIncrement (component2 S.T j α E E')) ≤ δ := by
  have back : ∀ F : SampleDomain → ZMod (p ^ n), rename2 g (rename2 g⁻¹ F) = F := fun F => by
    simpa using rename_inv_rename g⁻¹ F
  have h₁ := (S.T.equivariant_polar_family_of_weights j hj α hα).eqv g _ (hE.1.rename2 g⁻¹)
  have h₂ := (S.T.equivariantG j hj.le).eqv g _ (hRenamed.1.rename2 g⁻¹)
  rw [back] at h₁ h₂
  have e : component2 S.T j α E E' = g • component2 S.T j α (rename2 g⁻¹ E) (rename2 g⁻¹ E') := by
    rw [component2, component2, smul_comm g, smul_box2, TowerConstants2.interpolateGenerators, TowerConstants2.interpolateGenerators, h₁, h₂]
  rw [e, DenseTowerRealization.shift_increment_renaming_smul, _root_.dist_smul]
  exact h _ _ (prime_power_approx_rename_inv hE hX) (prime_power_approx_rename_inv hRenamed hY)

theorem norm_shifted_step_le {W : ResidueClosureModel p} (T : TowerConstants2 W n lam η) (hj : j < n)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ logWindowWidth η) (hl : 0 ≤ lo η lam) {E E'} (hE : Uniform2 E)
    (hRenamed : Uniform2 E') : norm2 (component2 T j α E E') ≤ 2 * lo η lam * √(n * logWindowWidth η) := by
  rw [component2, normOf_smul, loNNReal, Real.coe_toNNReal _ hl]
  nlinarith [norm_box_le_add (T.interpolateGenerators j α E) (T.G j E'), norm_interpolated_le_sqrt T hj hα hw hE, norm_G_le_sqrt T hj.le hw hRenamed]

theorem perturbed_quadratic_bound {k l η β Z τ ν ω : ℝ} (hk : 1 ≤ k) (hl : 0 ≤ l) (hτ : 1 ≤ τ) (hν : 1 ≤ ν)
    (hω : 0 ≤ ω) (hη : η ≤ 1 / τ) (hβ₀ : 0 ≤ β) (hβ : β ≤ l * ω / (8 * ν * τ)) (hZNonneg4 : 0 ≤ Z)
    (hDataZ : Z ≤ k * (2 * l * (ν * ω))) :
    k * l * ((1 + η) * l * ω ^ 2) + 2 * β * Z + 2 * β ^ 2 ≤ (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) := by
  have hTauPos : 0 < τ := by linarith
  have hA : 0 ≤ k * l ^ 2 * ω ^ 2 := by positivity
  have hβ' : β * ν * τ * 8 ≤ l * ω := by
    rw [le_div_iff₀ (by positivity)] at hβ; linarith
  have hEtaTauLe : η * τ ≤ 1 := by rwa [le_div_iff₀ hTauPos] at hη
  rw [← mul_le_mul_iff_of_pos_left hTauPos]
  have e : τ * ((1 + 3 / τ) * (k * l ^ 2 * ω ^ 2)) = (τ + 3) * (k * l ^ 2 * ω ^ 2) := by
    field_simp
  rw [e]
  have hBetaBound : β * 8 ≤ l * ω := by nlinarith [mul_nonneg hβ₀ (by nlinarith : (0 : ℝ) ≤ ν * τ - 1)]
  nlinarith [mul_le_mul_of_nonneg_left hEtaTauLe hA, mul_le_mul_of_nonneg_left hDataZ (mul_nonneg hTauPos.le hβ₀),
    mul_le_mul_of_nonneg_left hβ' (by positivity : 0 ≤ k * l * ω),
    mul_le_mul_of_nonneg_left hβ' hβ₀, mul_le_mul_of_nonneg_left hBetaBound (by positivity : 0 ≤ l * ω),
    mul_nonneg (by positivity : 0 ≤ β ^ 2 * τ) (by linarith : 0 ≤ ν - 1),
    mul_nonneg (by positivity : 0 ≤ l ^ 2 * ω ^ 2) (by linarith : 0 ≤ k - 1)]

variable (hw : IntervalBounds2 η lam) (hl : 2 ≤ lam) (hj : j < n) (hk : 5 ≤ k) (hkp : k ≤ p) (hα : 1 / 2 ≤ α)
  (hα' : α ≤ 1) {E₁ E₂ : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E₁ E₂)) (Q : ℤ)
include hw hj hk hkp hα hα' hE

theorem shifted_step_fibre_interp_sq_gap {W : ResidueClosureModel p} (T : TowerConstants2 W n lam η) :
    let x := fun v : Fin k => component2 T j α (scaledCombination E₁ E₂ (branchSpace k v)) E₂
    (∀ v, (k * norm2 (x v)) ^ 2 - norm2 (hDataZ p (branchSpace k) x Q) ^ 2 ≤
        2 * k * lo η lam * (hi2 η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * loNNReal η lam)⁻¹ • hDataZ p (branchSpace k) x Q)
      (T.interpolateGenerators j (α - 1 / k) (scaledCombination E₁ E₂ Q) ⊞₂ T.interpolateGenerators j (1 / k) E₂) ≤ η * √(2 * logWindowWidth η) / k := by
  have h₅ : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hα₂ : 2 * Real.exp (logWindowWidth η) / k ≤ α := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [hw.mul_ninety_le_of_large_bound, hw.small]
  exact T.injective_bound j hj k (branchSpace k) Q α E₁ E₂ (by omega) (branch_space_injective _ p hkp) hα₂ hα' hE

include hl
theorem dist_rescaled_fibre_interp_le {h : ambient.M.F} {e : ℝ}
    (hh : dist h (S.shiftIncrement (hDataZ p (branchSpace k) (fun v => component2 S.T j α (scaledCombination E₁ E₂ (branchSpace k v)) E₂) Q)) ≤
      k * lo η lam * e) :
    dist (((k : ℝ≥0) * loNNReal η lam)⁻¹ • h)
      (S.shiftIncrement (S.T.interpolateGenerators j (α - 1 / k) (scaledCombination E₁ E₂ Q) ⊞₂ S.T.interpolateGenerators j (1 / k) E₂)) ≤
      e + 2 * η * √(logWindowWidth η) / k := by
  have hlo : 0 < lo η lam := by linarith [hw.halfLeLo]
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hVarPos : 0 ≤ logWindowWidth η := by linarith [hw.hLowerLe, hw.pos]
  refine (dist_triangle _ (S.shiftIncrement (((k : ℝ≥0) * loNNReal η lam)⁻¹ • hDataZ p (branchSpace k)
    (fun v => component2 S.T j α (scaledCombination E₁ E₂ (branchSpace k v)) E₂) Q)) _).trans (add_le_add ?_ ?_)
  · rw [DenseTowerRealization.shift_increment_smul, MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_mul, loNNReal,
      Real.coe_toNNReal _ hlo.le, NNReal.coe_natCast, inv_mul_le_iff₀ (by positivity)]
    exact hh
  · rw [DenseTowerRealization.dist_shift_increment]
    refine ((shifted_step_fibre_interp_sq_gap hw hj hk hkp hα hα' hE Q S.T).2).trans ?_
    have : √(2 * logWindowWidth η) ≤ 2 * √(logWindowWidth η) :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Real.sq_sqrt hVarPos]⟩
    rw [show 2 * η * √(logWindowWidth η) = η * (2 * √(logWindowWidth η)) by ring]
    have := hw.pos.le
    gcongr

theorem fibre_interp_mul_sum_sub_le {W : ResidueClosureModel p} (T : TowerConstants2 W n lam η) {t β b : ℝ} {a : Fin k → ℝ} (ht : 1 ≤ t)
    (hη : η ≤ 1 / √t) (hβ : β ≤ lo η lam * √(logWindowWidth η) / (8 * √n * √t))
    (ha : ∀ v, k * |a v - norm2 (component2 T j α (scaledCombination E₁ E₂ (branchSpace k v)) E₂)| ≤ β)
    (hb : |b - norm2 (hDataZ p (branchSpace k) (fun v => component2 T j α (scaledCombination E₁ E₂ (branchSpace k v)) E₂) Q)| ≤ β) :
    b * (∑ v, a v - b) ≤ (1 + 3 / √t) * (k * lo η lam ^ 2 * logWindowWidth η) := by
  obtain ⟨h₁, -⟩ := shifted_step_fibre_interp_sq_gap hw hj hk hkp hα hα' hE Q T
  set x := fun v : Fin k => component2 T j α (scaledCombination E₁ E₂ (branchSpace k v)) E₂
  have hk₀ : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 ≤ lo η lam := by linarith [hw.halfLeLo]
  have hVarPos : 0 ≤ logWindowWidth η := by linarith [hw.hLowerLe, hw.pos]
  have hS := norm_fibre_interp_int_le_sum p (branch_space_injective (PrimeFieldClosure p) p hkp) x Q
  have hsq := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h₁ v
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun v => norm2 (x v))
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => ha v
  simp only [Finset.sum_sub_distrib, mul_pow, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsq hcs hsum
  have hab : |∑ v, a v - ∑ v, norm2 (x v)| ≤ β := by
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (le_of_mul_le_mul_left hsum (by linarith))
  have hx : ∀ v, norm2 (x v) ≤ 2 * lo η lam * (√n * √(logWindowWidth η)) := fun v => by
    rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
    exact norm_shifted_step_le T hj ⟨by linarith, hα'⟩ hVarPos hlo (nondegenerate_line_point_pair hE _) (nondegenerate_pair_iff.1 hE).2.1
  have hDataZ := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hx v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hDataZ
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (j.zero_le.trans_lt hj)
  have key := perturbed_quadratic_bound (k := k) (l := lo η lam) (η := η) (by linarith) hlo
    (Real.one_le_sqrt.2 ht) (Real.one_le_sqrt.2 hn) (Real.sqrt_nonneg _) hη
    ((abs_nonneg _).trans hb) hβ (Finset.sum_nonneg fun v _ => normOf_nonneg _) hDataZ
  have hc := mul_sub_le_of_sq_sub_le (normOf_nonneg _) hS hab hb (m := k * lo η lam * (hi2 η lam - lo η lam))
    (by nlinarith)
  rw [Real.sq_sqrt hVarPos] at key
  nlinarith [mul_le_mul_of_nonneg_left hw.len (by positivity : (0 : ℝ) ≤ k * lo η lam)]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Branch2
