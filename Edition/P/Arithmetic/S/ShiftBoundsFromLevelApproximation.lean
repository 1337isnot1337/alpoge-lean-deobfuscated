/- Reading edition
Assuming IndependentExtension, proves ApproximationShiftBounds from dist a (y.up n
E) ≤ e on close prime-power approximations E of X. Renamings give ApproxPrimeShift
error 2ρe, approxShiftWithLevel error ρ(b + 2e), and Lower error c + 2ρe + 1.
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciples
import P.PrimeCoordinates.M.ModularDigitCouplingsAndCenteredShears

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions MetricCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n j Q : ℕ} [NeZero Q] {J m e : ℝ}
  {X : SampleDomain → ZMod Q} {a : W.M.F} {y : LevelFunction W j}

private theorem ratio_le_inv_pow_five (hJPos : 0 < J) (hQ : m * J ^ 5 ≤ Q) : m / Q ≤ J⁻¹ ^ 5 := by
  have hQPos : (0 : ℝ) < Q := Nat.cast_pos.2 (NeZero.pos Q)
  rw [div_le_iff₀ hQPos, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hQ

private theorem twice_inv_fifth_le_half_inv_fourth (hSixteenLeJ : 16 ≤ J) : J⁻¹ ^ 5 + J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
  have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
  have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hSixteenLeJ
  have : J⁻¹ ^ 5 = J⁻¹ ^ 4 * J⁻¹ := pow_succ _ _
  nlinarith [pow_nonneg h0 4]

omit [Fact p.Prime] in
private theorem exists_indep_prime_power_approx {Δ : Type} {Z : SampleDomain → Δ} (hX : Uniform2 X) (hi : Indep X Z) (hOneLeJ : 1 ≤ J)
    (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q) :
    ∃ E : SampleDomain → ZMod (p ^ n), Uniform2 E ∧ Indep E Z ∧ prob (fun ω => E ω ≠ project2 _ (lift2 X) ω) ≤ J⁻¹ ^ 5 := by
  have hpn : (p : ℝ) ^ n * J ^ 5 ≤ Q := (mul_le_mul_of_nonneg_right hm (by positivity)).trans hQ
  have hpQ : p ^ n ≤ Q := by
    have : (p : ℝ) ^ n ≤ Q := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOneLeJ)) hpn
    exact_mod_cast this
  obtain ⟨E, hE, hIndepPair17, hpr⟩ := FiniteProbability.exists_indep_mod_approx (m := p ^ n) hpQ hX hi
  refine ⟨E, hE, hIndepPair17, le_trans (le_of_eq (TowerApproximation.prob_congr fun ω => ?_)) (hpr.trans ?_)⟩
  · simp [project2, lift2]
  · push_cast
    exact ratio_le_inv_pow_five (by linarith) hpn

private theorem exists_eigen_shift_approximation {Γ : Type} {T : SampleDomain → Γ} {S : Γ → ℤ} (hX : Uniform2 X) (hT : Indep T X)
    (hS : ∀ ω, |(S (T ω) : ℝ)| ≤ m) (hjn : j ≤ n) (hSixteenLeJ : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q)
    (hy : Eqv y)
    (controlled_approx_of_same_point : ∀ E : SampleDomain → ZMod (p ^ n), Uniform2 E → prob (fun ω => E ω ≠ project2 _ (lift2 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) :
    ∃ g, RealizesApproxShift X id J T S g ∧ ∃ E : SampleDomain → ZMod (p ^ n), Uniform2 E ∧ Indep E T ∧ dist a (y.up n E) ≤ e ∧
      dist (g • a) (y fun ω => reduce2 p j (E ω) + ((S (T ω) : ℤ) : ZMod (p ^ j))) ≤ e := by
  have hTSymm := hT.symm
  obtain ⟨g, hXAction, hTFixed⟩ := exists_rename_add_independent (f := fun ω => ((S (T ω) : ℤ) : ZMod Q)) hX hTSymm
    (fun ω ω' h => by simp only [h])
  obtain ⟨E₀, hNondegenerate10, hEIndep2, hMismatchBound4⟩ := exists_indep_prime_power_approx hX hTSymm (by linarith) hm hQ
  have hInvPowLeHalf2 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
    have := twice_inv_fifth_le_half_inv_fourth hSixteenLeJ
    have : 0 ≤ J⁻¹ ^ 5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  have hRenamedIndep : Indep (rename2 g E₀) T := hTFixed ▸ hEIndep2.rename2 g
  obtain ⟨hSubUniform, hSubIndep⟩ := TowerApproximation.nondegenerate_indep_sub (f := fun ω => ((S (T ω) : ℤ) : ZMod (p ^ n))) (hNondegenerate10.rename2 g) hRenamedIndep
    (fun ω ω' h => by simp only [h])
  refine ⟨g, ⟨hTFixed, ?_⟩, _, hSubUniform, hSubIndep, controlled_approx_of_same_point _ hSubUniform ?_, ?_⟩
  · rw [TowerApproximation.prob_eq_zero_of_impossible fun ω h => h (congrFun hXAction ω)]
    positivity
  · have hloc : Loc fun ω => E₀ ω ≠ project2 _ (lift2 X) ω :=
      FiniteProbability.loc_comp_binary hNondegenerate10.1 (hX.1.of_determined fun ω ω' h => by simp [project2, lift2, h]) fun u v => u ≠ v
    have hRenamedProb := prob_rename g hloc
    have wrap := shift_wraparound_prob_le (V := fun ω => S (T ω)) hX
      (TowerApproximation.indep_of_determined_right hTSymm fun ω ω' h => by simp only [h]) hS
    refine (TowerApproximation.event_measure_le_add_of_imp_or (hRenamedProb.trans_le hMismatchBound4)
      (wrap.trans (ratio_le_inv_pow_five (by linarith) hQ))
      fun ω h₁ h₂ => ?_).trans (twice_inv_fifth_le_half_inv_fourth hSixteenLeJ)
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

private theorem scaled_approx_of_controlled_approx (ρ : ℝ≥0) (hX : Uniform2 X) (hjn : j ≤ n) (hSixteenLeJ : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q) (hy : Eqv y)
    (controlled_approx_of_same_point : ∀ E : SampleDomain → ZMod (p ^ n), Uniform2 E → prob (fun ω => E ω ≠ project2 _ (lift2 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) :
    ApproxPrimeShift X id (ρ • a) j m J (2 * ρ * e) := by
  intro Γ T S hT hS
  obtain ⟨g, hg, E, -, -, h₁, h₂⟩ := exists_eigen_shift_approximation hX hT (fun ω => (hS ω).1) hjn hSixteenLeJ hm hQ hy controlled_approx_of_same_point
  refine ⟨g, hg, ?_⟩
  have zero : (fun ω => reduce2 p j (E ω) + ((S (T ω) : ℤ) : ZMod (p ^ j))) = reduce2 p j ∘ E := funext fun ω => by
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (by exact_mod_cast (hS ω).2), add_zero]
    rfl
  rw [zero] at h₂
  rw [smul_nnreal_comm W g ρ a, dist_smul_smul2]
  have := (dist_triangle (g • a) (y.up n E) a).trans (add_le_add h₂ (dist_comm a _ ▸ h₁))
  calc (ρ : ℝ) * dist (g • a) a ≤ ρ * (e + e) := by gcongr
    _ = 2 * ρ * e := by ring

private theorem upper_of_level_approximation (ρ : ℝ≥0) (hX : Uniform2 X) (hjn : j ≤ n) (hSixteenLeJ : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m)
    (hQ : m * J ^ 5 ≤ Q) (hy : Eqv y)
    (controlled_approx_of_same_point : ∀ E : SampleDomain → ZMod (p ^ n), Uniform2 E → prob (fun ω => E ω ≠ project2 _ (lift2 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) {q : LevelFunction W j} {b : ℝ} (hq : ApproxLe b y q) :
    approxShiftWithLevel X id (ρ • a) (fun E => ρ • q E) m J (ρ * (b + 2 * e)) := by
  intro Γ T S hT hS hB
  obtain ⟨g, hg, E, hE, hIndepPair17, h₁, h₂⟩ := exists_eigen_shift_approximation hX hT hS hjn hSixteenLeJ hm hQ hy controlled_approx_of_same_point
  refine ⟨g, hg, ?_⟩
  have hind : Indep (reduce2 p j ∘ E) (project2 (p ^ j) (S ∘ T)) :=
    TowerApproximation.indep_of_determined_left (TowerApproximation.indep_of_determined_right hIndepPair17 fun ω ω' h => by simp [project2, h])
      fun ω ω' h => by simp [h]
  have hle := hq _ _ (TowerApproximation.uniform_pair_of_indep (hE.comp (balanced_reduce hjn)) hB hind)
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

private theorem scaled_comparison_of_controlled_approx (hIndependentExtension2 : IndependentExtension) [W.IsDense] {l θ R ρ : ℝ≥0} {t : ℝ} (hN : CutParameters p n l θ R t J)
    (hX : Uniform2 X) (hjn : j ≤ n) (hSixteenLeJ : 16 ≤ J) (hm : (p : ℝ) ^ n ≤ m) (hQ : m * J ^ 5 ≤ Q)
    (controlled_approx_of_same_point : ∀ E : SampleDomain → ZMod (p ^ n), Uniform2 E → prob (fun ω => E ω ≠ project2 _ (lift2 X) ω) ≤ J⁻¹ ^ 4 / 2 →
      dist a (y.up n E) ≤ e) {r : LevelFunction W j} {c : ℝ} (hr : Eqv r) (hLevelLe : Le r fun E => l • partitionValue W E)
    (hc : ApproxLe c r fun E => ρ • y E) : Lower X id (ρ • a) r (c + 2 * ρ * e + 1) := by
  intro E hE hIndepEX
  obtain ⟨E₁, hE1Uniform, -, hApproxBound⟩ := exists_indep_prime_power_approx hX hIndepEX.symm (by linarith) hm hQ
  obtain ⟨h, hRenameSpec, hind⟩ := hIndependentExtension2 (T := X) (Z := E) (E := E₁) hIndepEX.symm hE1Uniform.1
  set E₀ := rename2 h E₁ with hE0Def
  have hNondegenerate10 : Uniform2 E₀ := hE1Uniform.rename2 h
  have hMismatchBound4 : prob (fun ω => E₀ ω ≠ project2 _ (lift2 X) ω) ≤ J⁻¹ ^ 5 := by
    have hloc : Loc fun ω => E₁ ω ≠ project2 _ (lift2 X) ω :=
      FiniteProbability.loc_comp_binary hE1Uniform.1 (hX.1.of_determined fun ω ω' h => by simp [project2, lift2, h]) fun u v => u ≠ v
    refine le_trans (le_of_eq ?_) ((prob_rename h hloc).trans_le hApproxBound)
    refine TowerApproximation.prob_congr fun ω => ?_
    have hx : X (h.1.symm ω) = X ω := congrFun hRenameSpec ω
    simp only [hE0Def, rename2, Function.comp_apply, project2, lift2, hx]
  have hInvPowLeHalf2 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 4 / 2 := by
    have := twice_inv_fifth_le_half_inv_fourth hSixteenLeJ
    have : 0 ≤ J⁻¹ ^ 5 := pow_nonneg (inv_nonneg.2 (by linarith)) 5
    linarith
  set D := reduce2 p j ∘ E₀
  have hD : Uniform2 D := hNondegenerate10.comp (balanced_reduce hjn)
  have hIndepPair17 : Indep E (pair2 E₀ X) := hind.symm
  have hShiftByX := TowerApproximation.shift (f := fun ω => (((id (X ω)).val : ZMod (p ^ j)))) hE hIndepPair17
    fun ω ω' h => by simp only [Prod.mk.injEq] at h; simp [h.2]
  have hShiftByD := TowerApproximation.shift (f := D) hE hIndepPair17 fun ω ω' h => by simp only [Prod.mk.injEq] at h; simp [D, h.1]
  have hPairValid : Uniform2 (pair2 E D) :=
    TowerApproximation.uniform_pair_of_indep hE hD (TowerApproximation.indep_of_determined_right hIndepPair17 fun ω ω' h => by
      simp only [Prod.mk.injEq] at h; simp [D, h.1])
  have hτ : (2 : ℝ) * J⁻¹ ^ 3 ≤ 1 / 2 := by
    have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hSixteenLeJ
    have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
    nlinarith [pow_le_pow_left₀ h0 h1 3]
  have hLogCardLeJ : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    have hp : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    obtain ⟨logWitness, -, hJt⟩ := hN.logModulusBounds
    calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
      _ ≤ J := logWitness.trans hJt
  have hContinuityBound : EntropyBound (ZMod (p ^ j)) (2 * J⁻¹ ^ 3)
      (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) := by
    refine ⟨hτ, ?_⟩
    have : 0 ≤ 2 * J⁻¹ ^ 3 := by positivity
    gcongr
  have hMismatchLe : prob (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j))) ≠ E ω + D ω) ≤ 2 * J⁻¹ ^ 3 := by
    have pt : ∀ ω, E ω + (((id (X ω)).val : ZMod (p ^ j))) ≠ E ω + D ω → E₀ ω ≠ project2 _ (lift2 X) ω := by
      intro ω hShiftNe heq
      refine hShiftNe ?_
      simp only [D, Function.comp_apply, heq, project2, lift2, reduce_eq_castHom hjn, map_intCast, id]
      push_cast
      rfl
    refine (TowerApproximation.prob_mono pt).trans (hMismatchBound4.trans ?_)
    · have h1 : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hSixteenLeJ
      have h0 : 0 ≤ J⁻¹ := inv_nonneg.2 (by linarith)
      have : J⁻¹ ^ 5 = J⁻¹ ^ 3 * (J⁻¹ * J⁻¹) := by ring
      nlinarith [pow_nonneg h0 3, mul_nonneg h0 h0]
  have hF := hContinuityBound.dist_le_of_le hr hLevelLe hShiftByX.1 hShiftByD.1 hMismatchLe
  have hl : (l : ℝ) * (4 * √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)) ≤ 1 := by
    have := hN.scaled_binEntropy_bound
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
          dist_triangle (r (fun ω => E ω + (((id (X ω)).val : ZMod (p ^ j)))) ⊞₂ ρ • a) (r E ⊞₂ ρ • y D)
            (r E ⊞₂ ρ • a)]
    _ ≤ ρ * e + 1 + c + ρ * e :=
        add_le_add (add_le_add (add_le_add ((dist_box_le_right _ _ _).trans ha)
          ((dist_box_le_left _ _ _).trans (hF.trans hl))) hPairEstimate)
          ((dist_box_le_right _ _ _).trans (dist_comm (ρ • a) _ ▸ ha))
    _ = c + 2 * ρ * e + 1 := by ring

theorem scaled_model_estimates (hIndependentExtension2 : IndependentExtension) : ApproximationShiftBounds := by
  intro p _ _ W _ n j Q _ l θ R ρ t J m e X a y hN hjn hX2 hy hPowLeM controlled_approx_of_same_point
  have hJLower : 16 ≤ J := by obtain ⟨-, h4, hJLower⟩ := hN.logModulusBounds; nlinarith
  have hX : Uniform2 X := hX2.uniform
  obtain ⟨-, hQ, -⟩ := hX2.size
  exact ⟨scaled_approx_of_controlled_approx ρ hX hjn hJLower hPowLeM hQ hy controlled_approx_of_same_point, fun r c hr hLevelLe hc => scaled_comparison_of_controlled_approx hIndependentExtension2 hN hX hjn hJLower hPowLeM hQ controlled_approx_of_same_point hr hLevelLe hc,
    fun q b hq => upper_of_level_approximation ρ hX hjn hJLower hPowLeM hQ hy controlled_approx_of_same_point hq⟩

end ArithmeticCore.E.PreliminaryApproximation
