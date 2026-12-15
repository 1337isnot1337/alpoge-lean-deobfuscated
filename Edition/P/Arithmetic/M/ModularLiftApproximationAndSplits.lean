/- Reading edition
Constructs modular random variables close to integer lifts with small disagreement
probability, derives approximation and adaptation bounds, and proves independent sum
splitting and interpolation splitting for constants and lines.
-/

import P.Arithmetic.P.PreliminaryShiftAndLevelProperties
import P.PrimeCoordinates.G.GrowthLiftFibreInterpolation
import P.PrimeCoordinates.P.PrimeShiftInvariantLineInterpolation
import P.PrimeCoordinates.P.PrimePowerReductionAndLevelLifts

section

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n j Q : ℕ} [NeZero Q] {J m e : ℝ}
  {X : SampleDomain → ZMod Q} {a : W.M.F} {y : LevelFunction W j}

private theorem ratio_le_inv_pow_five (hIndexJ : 0 < J) (hQ : m * J ^ 5 ≤ Q) : m / Q ≤ J⁻¹ ^ 5 := by
  have hQPos : (0 : ℝ) < Q := Nat.cast_pos.2 (NeZero.pos Q)
  rw [div_le_iff₀ hQPos, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hQ

private theorem twice_inv_fifth_le_half_inv_fourth (hIndexJ : 16 ≤ J) : J⁻¹ ^ 5 + J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
  have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hIndexJ
  have : J⁻¹ ^ 5 = J⁻¹ ^ 4 * J⁻¹ := pow_succ _ _
  nlinarith [pow_nonneg h0 4]

omit [Fact p.Prime] in
private theorem exists_indep_prime_power_approx {Δ : Type} {Z : SampleDomain → Δ} (hX : Uniform2 X) (hi : Indep X Z) (hIndexJ : 1 ≤ J)
    (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q) :
    ∃ E : SampleDomain → ZMod (p ^ n), Uniform2 E ∧ Indep E Z ∧ prob (fun ω => E ω ≠ project2 _ (lift2 X) ω) ≤ J⁻¹ ^ 5 := by
  have hpn : (p : ℝ) ^ n * J ^ 5 ≤ Q := (mul_le_mul_of_nonneg_right hm (by positivity)).trans hQ
  have hpQ : p ^ n ≤ Q := by
    have : (p : ℝ) ^ n ≤ Q := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hIndexJ)) hpn
    exact_mod_cast this
  obtain ⟨E, hE, hIndepPair17, hpr⟩ := FiniteProbability.exists_subquotient_orderHom (m := p ^ n) hpQ hX hi
  refine ⟨E, hE, hIndepPair17, le_trans (le_of_eq (TowerApproximation.prob_congr fun ω => ?_)) (hpr.trans ?_)⟩
  · simp [project2, lift2]
  · push_cast
    exact ratio_le_inv_pow_five (by linarith) hpn

private theorem exists_eigen_shift_approximation {Γ : Type} {T : SampleDomain → Γ} {S : Γ → ℤ} (hX : Uniform2 X) (hT : Indep T X)
    (hS : ∀ ω, |(S (T ω) : ℝ)| ≤ m) (hjn : j ≤ n) (hIndexJ : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q)
    (hy : Eqv y)
    (controlled_approx_of_same_point : ∀ E : SampleDomain → ZMod (p ^ n), Uniform2 E → prob (fun ω => E ω ≠ project2 _ (lift2 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) :
    ∃ g, IsEigen X id J T S g ∧ ∃ E : SampleDomain → ZMod (p ^ n), Uniform2 E ∧ Indep E T ∧ dist a (y.up n E) ≤ e ∧
      dist (g • a) (y fun ω => reduce2 p j (E ω) + ((S (T ω) : ℤ) : ZMod (p ^ j))) ≤ e := by
  have hTSymm := hT.symm
  obtain ⟨g, hXAction, hTFixed⟩ := exists_rename_add_independent (f := fun ω => ((S (T ω) : ℤ) : ZMod Q)) hX hTSymm
    (fun ω ω' h => by simp only [h])
  obtain ⟨E₀, hNondegenerate10, hEIndep2, hMismatchBound4⟩ := exists_indep_prime_power_approx hX hTSymm (by linarith) hm hQ
  have hInvPowLeHalf2 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
    have := twice_inv_fifth_le_half_inv_fourth hIndexJ
    have : 0 ≤ J⁻¹ ^ 5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  have hRenamedIndep : Indep (rename2 g E₀) T := hTFixed ▸ hEIndep2.rename2 g
  obtain ⟨hWithin, hWithinSpec⟩ := TowerApproximation.nondegenerate_indep_sub (f := fun ω => ((S (T ω) : ℤ) : ZMod (p ^ n)))
      (hNondegenerate10.rename2 g) hRenamedIndep
    (fun ω ω' h => by simp only [h])
  refine ⟨g, ⟨hTFixed, ?_⟩, _, hWithin, hWithinSpec, controlled_approx_of_same_point _ hWithin ?_, ?_⟩
  · rw [TowerApproximation.prob_eq_zero_of_impossible fun ω h => h (congrFun hXAction ω)]
    positivity
  · have hloc : Loc fun ω => E₀ ω ≠ project2 _ (lift2 X) ω :=
      FiniteProbability.loc_comp_binary hNondegenerate10.1 (hX.1.of_determined fun ω ω' h => by simp [project2, lift2, h]) fun u v => u ≠ v
    have maskedPushforward := prob_rename g hloc
    have wrap := shift_wraparound_prob_le (V := fun ω => S (T ω)) hX
      (TowerApproximation.indep_of_determined_right hTSymm fun ω ω' h => by simp only [h]) hS
    refine (TowerApproximation.event_measure_le_add_of_imp_or (maskedPushforward.trans_le hMismatchBound4)
      (wrap.trans (ratio_le_inv_pow_five (by linarith) hQ))
      fun ω h₁ h₂ => ?_).trans (twice_inv_fifth_le_half_inv_fourth hIndexJ)
    simp only [not_not, rename2, Function.comp_apply] at h₁ h₂ ⊢
    have hx : X (g.1.symm ω) = X ω + ((S (T ω) : ℤ) : ZMod Q) := congrFun hXAction ω
    simp only [project2, lift2] at h₁ h₂ ⊢
    rw [h₁, hx]
    rw [show (((X ω + ((S (T ω) : ℤ) : ZMod Q)).val : ℕ) : ℤ) = ((X ω).val : ℤ) + S (T ω) from h₂]
    push_cast
    ring
  · have h₀ := controlled_approx_of_same_point E₀ hNondegenerate10 (hMismatchBound4.trans hInvPowLeHalf2)
    have hShiftEq : (fun ω => reduce2 p j ((fun ω => rename2 g E₀ ω - ((S (T ω) : ℤ) : ZMod (p ^ n))) ω) +
        ((S (T ω) : ℤ) : ZMod (p ^ j))) = rename2 g (reduce2 p j ∘ E₀) := funext fun ω => by
      simp only [reduce_eq_castHom hjn, map_sub, map_intCast, sub_add_cancel, rename2, Function.comp_apply]
    rw [hShiftEq, ← hy g _ (hNondegenerate10.comp (balanced_reduce hjn)), _root_.dist_smul]
    exact h₀

private theorem scaled_approx_of_controlled_approx (ρ : ℝ≥0) (hX : Uniform2 X) (hjn : j ≤ n) (hIndexJ : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q) (hy : Eqv y)
    (controlled_approx_of_same_point : ∀ E : SampleDomain → ZMod (p ^ n), Uniform2 E → prob (fun ω => E ω ≠ project2 _ (lift2 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) :
    ApproxPrimeShift X id (ρ • a) j m J (2 * ρ * e) := by
  intro Γ T S hT hS
  obtain ⟨g, hg, E, -, -, h₁, h₂⟩ := exists_eigen_shift_approximation hX hT (fun ω => (hS ω).1) hjn hIndexJ hm hQ hy controlled_approx_of_same_point
  refine ⟨g, hg, ?_⟩
  have zero : (fun ω => reduce2 p j (E ω) + ((S (T ω) : ℤ) : ZMod (p ^ j))) = reduce2 p j ∘ E :=
      funext fun ω => by
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast (hS ω).2), add_zero]
    rfl
  rw [zero] at h₂
  rw [smul_nnreal_comm W g ρ a, dist_smul_smul2]
  have := (dist_triangle (g • a) (y.up n E) a).trans (add_le_add h₂ (dist_comm a _ ▸ h₁))
  calc (ρ : ℝ) * dist (g • a) a ≤ ρ * (e + e) := by gcongr
    _ = 2 * ρ * e := by ring

private theorem upper_of_level_approximation (ρ : ℝ≥0) (hX : Uniform2 X) (hjn : j ≤ n) (hIndexJ : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q) (hy : Eqv y)
    (controlled_approx_of_same_point : ∀ E : SampleDomain → ZMod (p ^ n), Uniform2 E → prob (fun ω => E ω ≠ project2 _ (lift2 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) {q : LevelFunction W j} {b : ℝ} (hq : ApproxLe b y q) :
    approxShiftWithLevel X id (ρ • a) (fun E => ρ • q E) m J (ρ * (b + 2 * e)) := by
  intro Γ T S hT hS hB
  obtain ⟨g, hg, E, hE, hIndepPair17, h₁, h₂⟩ := exists_eigen_shift_approximation hX hT hS hjn hIndexJ hm hQ hy controlled_approx_of_same_point
  refine ⟨g, hg, ?_⟩
  have hind : Indep (reduce2 p j ∘ E) (project2 (p ^ j) (S ∘ T)) :=
    TowerApproximation.indep_of_determined_left (TowerApproximation.indep_of_determined_right hIndepPair17 fun ω ω' h => by simp [project2, h])
      fun ω ω' h => by simp [h]
  have hle := hq _ _ (TowerApproximation.nondegenerate_pair_linear_forms (hE.comp (balanced_reduce hjn)) hB hind)
  rw [smul_nnreal_comm W g ρ a, ← smul_box, ← smul_box, dist_smul_smul2]
  gcongr
  set B := project2 (p ^ j) (S ∘ T)
  calc dist (g • a ⊞₂ q B) (a ⊞₂ q B)
      ≤ dist (g • a ⊞₂ q B) (y (fun ω => (reduce2 p j ∘ E) ω + B ω) ⊞₂ q B) +
        dist (y (fun ω => (reduce2 p j ∘ E) ω + B ω) ⊞₂ q B) (y (reduce2 p j ∘ E) ⊞₂ q B) +
        dist (y (reduce2 p j ∘ E) ⊞₂ q B) (a ⊞₂ q B) := dist_triangle4 _ _ _ _
    _ ≤ e + b + e :=
        add_le_add (add_le_add ((dist_box_le_left _ _ _).trans h₂) hle)
          ((dist_box_le_left _ _ _).trans (dist_comm a _ ▸ h₁))
    _ = b + 2 * e := by ring

private theorem scaled_comparison_of_controlled_approx (hIndependentExtension2 : IndependentExtension) [W.IsDense] {l θ R ρ : ℝ≥0} {t : ℝ}
    (hN : CutParameters p n l θ R t J)
    (hX : Uniform2 X) (hjn : j ≤ n) (hIndexJ : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q)
    (controlled_approx_of_same_point : ∀ E : SampleDomain → ZMod (p ^ n), Uniform2 E → prob (fun ω => E ω ≠ project2 _ (lift2 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) {r : LevelFunction W j} {c : ℝ} (hr : Eqv r) (hLevelLe : Le r fun E => l • partitionValue W E)
    (hc : ApproxLe c r fun E => ρ • y E) : Lower X id (ρ • a) r (c + 2 * ρ * e + 1) := by
  intro E hE hDetermined
  obtain ⟨E₁, hWithin, -, hApproxBound⟩ := exists_indep_prime_power_approx hX hDetermined.symm (by linarith) hm hQ
  obtain ⟨h, hRenameSpec, hind⟩ := hIndependentExtension2 (T := X) (Z := E) (E := E₁) hDetermined.symm hWithin.1
  set E₀ := rename2 h E₁ with hShiftEq2
  have hNondegenerate10 : Uniform2 E₀ := hWithin.rename2 h
  have hMismatchBound4 : prob (fun ω => E₀ ω ≠ project2 _ (lift2 X) ω) ≤ J⁻¹ ^ 5 := by
    have hloc : Loc fun ω => E₁ ω ≠ project2 _ (lift2 X) ω :=
      FiniteProbability.loc_comp_binary hWithin.1 (hX.1.of_determined fun ω ω' h => by simp [project2, lift2, h]) fun u v => u ≠ v
    refine le_trans (le_of_eq ?_) ((prob_rename h hloc).trans_le hApproxBound)
    refine TowerApproximation.prob_congr fun ω => ?_
    have hx : X (h.1.symm ω) = X ω := congrFun hRenameSpec ω
    simp only [hShiftEq2, rename2, Function.comp_apply, project2, lift2, hx]
  have hInvPowLeHalf2 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
    have := twice_inv_fifth_le_half_inv_fourth hIndexJ
    have : 0 ≤ J⁻¹ ^ 5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  set D := reduce2 p j ∘ E₀
  have hD : Uniform2 D := hNondegenerate10.comp (balanced_reduce hjn)
  have hIndepPair17 : Indep E (pair2 E₀ X) := hind.symm
  have hShiftByX := TowerApproximation.shift (f := fun ω => (((id (X ω)).val : ZMod (p ^ j)))) hE hIndepPair17
    fun ω ω' h => by simp only [Prod.mk.injEq] at h; simp [h.2]
  have hD3 := TowerApproximation.shift (f := D) hE hIndepPair17 fun ω ω' h => by
    simp only [Prod.mk.injEq] at h; simp [D, h.1]
  have hPairValid : Uniform2 (pair2 E D) :=
    TowerApproximation.nondegenerate_pair_linear_forms hE hD (TowerApproximation.indep_of_determined_right hIndepPair17 fun ω ω' h => by
      simp only [Prod.mk.injEq] at h; simp [D, h.1])
  have hτ : (2 : ℝ) * J⁻¹ ^ 3 ≤ 1 / 2 := by
    have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hIndexJ
    have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
    nlinarith [pow_le_pow_left₀ h0 h1 3]
  have hLogCardLeJ : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    have hp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    obtain ⟨logWitness, -, hJt⟩ := hN.partitionEntropy
    calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
      _ ≤ J := logWitness.trans hJt
  have hContinuityBound : EntropyBound (ZMod (p ^ j)) (2 * J⁻¹ ^ 3)
      (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
    refine ⟨hτ, ?_⟩
    have : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
    gcongr
  have hAgree : prob (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j))) ≠ E ω + D ω) ≤
      2 * J⁻¹ ^ 3 := by
    have pt : ∀ ω, E ω + (((id (X ω)).val : ZMod (p ^ j))) ≠ E ω + D ω → E₀ ω ≠ project2 _ (lift2 X) ω := by
      intro ω hShiftNe heq
      refine hShiftNe ?_
      simp only [D, Function.comp_apply, heq, project2, lift2, reduce_eq_castHom hjn, map_intCast, id]
      push_cast
      rfl
    refine (TowerApproximation.prob_mono pt).trans (hMismatchBound4.trans ?_)
    · have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hIndexJ
      have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
      have : J⁻¹ ^ 5 = J⁻¹ ^ 3 * (J⁻¹ * J⁻¹) := by ring
      nlinarith [pow_nonneg h0 3, mul_nonneg h0 h0]
  have hF := hContinuityBound.dist_le_of_le hr hLevelLe hShiftByX.1 hD3.1 hAgree
  have hl : (l : ℝ) * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) ≤ 1 := by
    have := hN.conditionalEntropy_le_error_bound
    have : 0 ≤ (l : ℝ) * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by positivity
    nlinarith
  have ha : dist (ρ • a) (ρ • y D) ≤ ρ * e := by
    rw [dist_smul_smul2]
    exact mul_le_mul_of_nonneg_left (controlled_approx_of_same_point E₀ hNondegenerate10 (hMismatchBound4.trans hInvPowLeHalf2)) ρ.2
  have hPairEstimate := hc E D hPairValid
  calc dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a) (r E ⊞₂ ρ • a)
      ≤ dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a)
          (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D) +
        dist (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D)
          (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) +
        dist (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) (r E ⊞₂ ρ • y D) +
        dist (r E ⊞₂ ρ • y D) (r E ⊞₂ ρ • a) := by
        linarith [dist_triangle4 (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a)
          (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • y D)
          (r (fun ω => E ω + D ω) ⊞₂ ρ • y D) (r E ⊞₂ ρ • y D),
          dist_triangle (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a)
              (r E ⊞₂ ρ • y D)
            (r E ⊞₂ ρ • a)]
    _ ≤ ρ * e + 1 + c + ρ * e :=
        add_le_add (add_le_add (add_le_add ((dist_box_le_right _ _ _).trans ha)
          ((dist_box_le_left _ _ _).trans (hF.trans hl))) hPairEstimate)
          ((dist_box_le_right _ _ _).trans (dist_comm (ρ • a) _ ▸ ha))
    _ = c + 2 * ρ * e + 1 := by ring

theorem scaled_model_estimates (hIndependentExtension2 : IndependentExtension) : ApproximationShiftBounds := by
  intro p _ _ W _ n j Q _ l θ R ρ t J m e X a y hN hjn hX2 hy hApprox controlled_approx_of_same_point
  have hIndexJ : 16 ≤ J := by obtain ⟨-, h4, hIndexJ⟩ := hN.partitionEntropy; nlinarith
  have hX : Uniform2 X := hX2.exists_uniform_multiplier_of_lifts
  obtain ⟨-, hQ, -⟩ := hX2.size
  exact ⟨scaled_approx_of_controlled_approx ρ hX hjn hIndexJ hApprox hQ hy controlled_approx_of_same_point, fun r c hr hLevelLe hc =>
      scaled_comparison_of_controlled_approx hIndependentExtension2 hN hX hjn hIndexJ hApprox hQ controlled_approx_of_same_point hr hLevelLe hc,
    fun q b hq => upper_of_level_approximation ρ hX hjn hIndexJ hApprox hQ hy controlled_approx_of_same_point hq⟩

end ArithmeticCore.E.PreliminaryApproximation

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

namespace InitialChainTransfer
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} {η : ℝ}
  {l : ℝ≥0} {n : ℕ}

theorem scaled_level_polar_and_le_partition (h : PrimeCoordinates.Orthogonal2 p η l) (L : OrderedLevels D η l) (i : Fin n) :
    EquivariantPolarFamily (fun A : SampleDomain → ZMod (p ^ n) => lowerScaleNN η l • (L.G (n - i)).up n A) ∧
      Le (fun A : SampleDomain → ZMod (p ^ n) => lowerScaleNN η l • (L.G (n - i)).up n A) fun A =>
          lowerScaleNN η l • partitionValue W A := by
  obtain ⟨symmetric2, -, le, -⟩ := Good.up_properties h (L.good (n - i)) (Nat.sub_le n i)
  exact ⟨⟨fun g E hE => by rw [smul_comm, symmetric2.eqv g E hE], fun E hE => (symmetric2.outputNode E hE).smul _⟩,
      le.smul _⟩

theorem transfer_eqv (h : PrimeCoordinates.Orthogonal2 p η l) (L : OrderedLevels D η l) : Eqv (scaledLevelSum L n) :=
  fun g E hE => by
  rw [scaledLevelSum, scaledLevelSum, smul_finset_box_sum]
  exact finsetBoxSum_congr fun i _ => (scaled_level_polar_and_le_partition h L i).1.eqv g _
      (((nondegenerate_family_iff (E := fun i ω => E ω i)).1 hE).1 i)

theorem scaled_level_sum_le_partition (h : PrimeCoordinates.Orthogonal2 p η l) (L : OrderedLevels D η l) : Le (scaledLevelSum L n) fun E =>
    lowerScaleNN η l • partitionValue W E :=
    fun E E' hE => by
  have hIndep : Uniform2 fun ω (i : Fin n) => (E ω i, E' ω i) :=
    Locality.nondegenerate_comp_equiv hE (Equiv.arrowProdEquivProdArrow _ _ _).symm
  obtain ⟨exists_uniform_multiplier_of_lifts, ind⟩ := (nondegenerate_family_iff (E := fun i ω => (E ω i, E' ω i))).1 hIndep
  have one := fun i => nondegenerate_pair_iff.1 (exists_uniform_multiplier_of_lifts i)
  have maskedPushforward := fun i => TowerApproximation.shift (one i).1 (one i).2.2
      (TowerApproximation.factors_through_self (fun ω => E' ω i))
  beta_reduce
  rw [partitionElement_eq_boxSum (W := W) (e := fun i ω => E' ω i) (nondegenerate_pair_iff.1 hE).2.1 Finset.univ (Z := E')
    fun ω ω' => by simp [funext_iff]]
  have split : ∀ A : SampleDomain → Fin n → ZMod (p ^ n),
      (∀ i, Uniform2 (fun ω => A ω i) ∧ Indep (fun ω => A ω i) (fun ω => E' ω i) ∧
      determinedBy (fun ω => A ω i) fun ω => (E ω i, E' ω i)) →
      scaledLevelSum L n A ⊞₂ lowerScaleNN η l • coneSum Finset.univ (fun i => partitionValue W fun ω => E' ω i) =
        coneSum Finset.univ fun i : Fin n =>
            lowerScaleNN η l • (L.G (n - i)).up n (fun ω => A ω i) ⊞₂ lowerScaleNN η l • partitionValue W fun ω => E' ω i :=
    fun A hA => by
    have hx := fun i => (scaled_level_polar_and_le_partition h L i).1.eqv.perm_apply_eq_of_fixes_torsion (hA i).1
    have hV := fun i => partitionElement_fixedByStabilizer (W := W) (one i).2.1.1
    refine box_sum_add_smul_box_sum ind (fun i => ⟨(scaled_level_polar_and_le_partition h L i).1.outputNode _ (hA i).1, (hx i).mono (hA i).2.2⟩)
      (fun i => ⟨polar_partitionElement (one i).2.1.1, (hV i).mono (TowerApproximation.snd_factors_through_pair _ _)⟩) (fun i => ?_) _
    exact (invariantPart_and_polar_box_of_indep (hA i).2.1 ((scaled_level_polar_and_le_partition h L i).1.outputNode _ (hA i).1) (hx i) (hV i)).2
        (polar_partitionElement (one i).2.1.1)
  rw [split (fun ω => E ω + E' ω) fun i => ⟨(maskedPushforward i).1, (maskedPushforward i).2, fun _ _ e => by
      simp only [Prod.mk.injEq] at e; simp only [Pi.add_apply, e.1, e.2]⟩,
    split E fun i => ⟨(one i).1, (one i).2.2, TowerApproximation.fst_factors_through_pair _ _⟩]
  exact finsetBoxSum_congr fun i _ => shift_eq_of_le_partition (scaled_level_polar_and_le_partition h L i).1.eqv (scaled_level_polar_and_le_partition h L i).2 (one i).1
      (one i).2.2 id

end InitialChainTransfer

theorem initialize_box : InitialChainTransfer := by
  intro p _ _ W _ n l θ R t J η D L q _ ch I _ h _ _ hI E hE hind
  have names : determinedBy (fun ω (i : Fin n) => ch.X i ω) (restrictTo I) := fun ω ω' e => funext fun i => by
    have := congrFun e ⟨ch.name i, hI i i.2⟩
    show ((ω (ch.name i) : ℕ) : ZMod (q i)) = ((ω' (ch.name i) : ℕ) : ZMod (q i))
    rw [show ω (ch.name i) = ω' (ch.name i) from this]
  refine (dist_eq_zero.2 ?_).le
  exact shift_eq_of_le_partition (InitialChainTransfer.transfer_eqv h L) (InitialChainTransfer.scaled_level_sum_le_partition h L) hE
      (hind.mono (TowerApproximation.factors_through_self E) names)
    fun z i => (((z i).val : ℤ) : ZMod (p ^ n))

end ArithmeticCore.E.PreliminaryApproximation

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

theorem split_independent_sum : IndependentSumSplit := by
  intro p _ _ W _ σ Γ _ _ Z x s i hZ2 hx hi
  obtain ⟨𝒦, hFamilySpec, hmem, -⟩ := exists_flatSubcone_of_indep hZ2 hx
  rw [← finset_box_sum_insert_of_flat hFamilySpec (s.notMem_erase i) fun j _ => hmem j, Finset.insert_erase hi]

end ArithmeticCore.E.PreliminaryApproximation

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

theorem extract_constant_term : InterpolationConstantSplit := by
  intro p _ _ W _ n j k l η Δ D L c E Z y h hj hc hE hi hy α s
  have hc' : Function.Injective fun i => ((c i : ℤ) : AlgebraicClosure (ZMod p)) := fun i i' e =>
    hc ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (by simpa using e))
  have hNondegComp : Uniform2 (reduce2 p j ∘ E) := hE.comp (balanced_reduce hj)
  have hi' : Indep (reduce2 p j ∘ E) Z := hi.mono (fun _ _ e => congrArg (reduce2 p j) e) fun _ _ e => e
  obtain ⟨B, hB, hZ'⟩ := hNondegComp.exists_representative_of_blocks hi'
  have hG := L.good j
  have symmetric2 : EquivariantPolarFamily (complementDigitSum D η l j) := weighted_digit_sum_symmetric fun _ =>
      (isAdmissibleWeight.const 1).sub2 (window_indicator_admissible (p := p) η l).1
  obtain ⟨node, outputNode, on, -⟩ := composeLeft ⟨hG.symmetric2.outputNode _ hNondegComp, (hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hNondegComp).on hB.ge⟩
    ⟨symmetric2.outputNode _ hNondegComp, (symmetric2.eqv.perm_apply_eq_of_fixes_torsion hNondegComp).on hB.ge⟩ ((hG.box_complement_and_gram_zero h hNondegComp).1.trans hB.top.symm)
  have keep := eval_int_add_common_opposite p hc' node (fun v =>
      (cancellation_and_gram_of_adapted node ⟨hG.symmetric2.outputNode _ hNondegComp, (hG.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hNondegComp).on hB.ge⟩
    ⟨outputNode, on⟩ ((hy v).agreeOff hZ')).1) α s
  simp only [LevelFunction.up, box_comm (α • _), box_comm (((k : ℝ≥0) * α) • _)]
  exact keep

end ArithmeticCore.E.PreliminaryApproximation

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions AuxiliaryTheory.PrimeCoordinates.WeightedStepFiberCompatibility AuxiliaryTheory.PrimeCoordinates.RowInterpolation MetricCone

theorem line_average_distance : InterpolationLineSplit := by
  intro p _ _ W _ n j k l η Δ D L c E₁ E₂ Z y x h hj hk hc hE hi hy hx s
  obtain ⟨O, hG', -⟩ := L.step j
  have hG := L.good j
  have hj' : j + 1 ≤ n := hj
  have hUpUpEq : ((L.G j).up (j + 1)).up n = (L.G j).up n := up_up j.le_succ hj' _
  have shift : PrimeShiftInvariant (LevelFunction.mul (lowerScaleNN η l) ((L.G (j + 1)).up n))
      (LevelFunction.mul (lowerScaleNN η l) ((L.G j).up n)) := by
    refine PrimeShiftInvariant.smul (fun L₁ L₂ hL => ?_) _
    rw [← hUpUpEq]
    exact up_prime_shift_invariant hj' (fun _ _ hL' => by simpa only [one_smul] using hG'.shift h hG le_rfl hL') hL
  have label : ∀ t : ℤ, component2 (LevelFunction.mul (lowerScaleNN η l) ((L.G (j + 1)).up n))
      (LevelFunction.mul (lowerScaleNN η l) ((L.G j).up n)) E₁ E₂
      (branchSpace p t) = x t := fun t => (shift.shiftedStep_at_integer_node hE t).trans (hx t).symm
  have hShiftedStepMulEq : component2 (LevelFunction.mul (lowerScaleNN η l) ((L.G (j + 1)).up n)) (LevelFunction.mul (lowerScaleNN η l) ((L.G j).up n)) E₁ E₂ =
      component2 (LevelFunction.mul (lowerScaleNN η l) (L.G (j + 1))) (LevelFunction.mul (lowerScaleNN η l) ((L.G j).up (j + 1)))
        (reduce2 p (j + 1) ∘ E₁) (reduce2 p (j + 1) ∘ E₂) := by
    rw [← shiftedStep_up hj', ← hUpUpEq]
  have u := nondegenerate_pair_reduce hj' hj' hE
  have low : determinedBy (pair2 (reduce2 p (j + 1) ∘ E₁) (reduce2 p (j + 1) ∘ E₂)) (pair2 E₁ E₂) := fun _ _ e =>
    congrArg (fun a : ZMod (p ^ n) × ZMod (p ^ n) => (reduce2 p (j + 1) a.1, reduce2 p (j + 1) a.2)) e
  have ext := (nodeIndex_cast_injective hc).extend_apply y fun _ => 0
  have hq := hG'.smul h hG (lowerScaleNN η l)
  rw [mul_one] at hq
  refine ⟨?_, ?_⟩
  · rw [integer_interp_eq_fibre_interp (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label (c v)) (ext v),
      integer_interp_eq_fibre_interp fun v => label (c v), integer_interp_eq_fibre_interp ext, hShiftedStepMulEq]
    refine hq.fibreInterp_add_fixed h hG u _ (hi.mono low fun _ _ e => e) _ (fun v hv => ?_) _
    obtain ⟨i, rfl⟩ : ∃ i, branchSpace p (c i) = v := by simpa [threeBranchMatrices] using hv
    exact (ext i).symm ▸ hy i
  · have hk' : 2 * Real.exp (dyadicScale η) ≤ ((threeBranchMatrices p c).card : ℝ) * ((1 : ℝ≥0) : ℝ) := by
      have e := h.variance_le_two.2.2
      have hAuxBound := h.eta_lt_quarter
      have hThreeLeK : (3 : ℝ) ≤ k := by exact_mod_cast hk
      rw [card_prime_projective_line hc, NNReal.coe_one, mul_one]
      linarith
    have hGPrimeBound := (hG'.lift_levelStep_bound h hG u (threeBranchMatrices p c) le_rfl hk' (branchSpace p s)).2.1
    have hScaledShiftedStepEq : (fun v => (lo η l).toNNReal • component2 (fun E => (1 - 1 : ℝ≥0) • (L.G j).up (j + 1) E ⊞₂
        (1 : ℝ≥0) • L.G (j + 1) E) ((L.G j).up (j + 1)) (reduce2 p (j + 1) ∘ E₁)
            (reduce2 p (j + 1) ∘ E₂) v) =
        component2 (LevelFunction.mul (lowerScaleNN η l) (L.G (j + 1))) (LevelFunction.mul (lowerScaleNN η l) ((L.G j).up (j + 1)))
          (reduce2 p (j + 1) ∘ E₁) (reduce2 p (j + 1) ∘ E₂) := funext fun v => by
      simp only [component2, tsub_self, MetricCone.zero_smul2, zero_box, one_smul, smul_box, lowerScaleNN]
    rw [integer_interp_eq_fibre_interp fun v => label (c v), ← label s, hShiftedStepMulEq, ← hScaledShiftedStepEq]
    rw [card_prime_projective_line hc] at hGPrimeBound
    exact hGPrimeBound

end ArithmeticCore.E.PreliminaryApproximation

end

end
