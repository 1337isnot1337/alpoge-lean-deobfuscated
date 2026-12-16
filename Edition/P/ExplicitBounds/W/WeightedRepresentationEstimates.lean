/- Reading edition
Under K.ScaleInequalities, proves closure of representsWeights under renaming, frame
change, boxSum, and scaling, derives primeBlockLiftExistence, and bounds dist,
centered pairing2, norm2, and firstMoment via coefficientDistance and blockGramForm.
-/

import P.ExplicitBounds.B.BoundedFiltrationOperations
import P.ExplicitBounds.S.SymmetrizationLawsAssembly

open scoped NNReal
noncomputable section
namespace ArithBounds.PrimeFrameApproximation
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone

namespace ScaleParameters
variable {A : ArithmeticModel} {d : DegreeTheory A} {n : ℕ} {K : ScaleParameters d n}
  {σ : Type} [Fintype σ] [DecidableEq σ]


private theorem approximation_mono : TowerApproximation2.approxParameterMonotonicity := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h, -⟩ := TowerApproximation2.general_approximation_statements; exact h

private theorem approximation_rename : TowerApproximation2.approxRenaming := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      TowerApproximation2.general_approximation_statements; exact h

private theorem approximation_change_frame : TowerApproximation2.approxFamilyReplacement := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      TowerApproximation2.general_approximation_statements; exact h

private theorem weight_families_invariant : TowerApproximation2.towerFrameEquivariance := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := TowerApproximation2.general_approximation_statements; exact h

private theorem weight_rep_extend_by_zero : TowerApproximation2.towerApproxZeroExtension := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
      TowerApproximation2.general_approximation_statements
  exact h

private theorem weight_rep_box_sum : TowerApproximation2.towerApproxAddition := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    TowerApproximation2.general_approximation_statements
  exact h

private theorem weight_rep_smul : TowerApproximation2.towerApproxScaling := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    TowerApproximation2.general_approximation_statements
  exact h

private theorem weight_rep_gram_bound : TowerApproximation2.towerApproxDistanceGramBounds := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    TowerApproximation2.general_approximation_statements
  exact h

private theorem weight_rep_norm_moment_bounds : TowerApproximation2.towerApproxNormMomentBounds := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ :=
    TowerApproximation2.general_approximation_statements
  exact h

private theorem weight_rep_centered_gram_bound : TowerApproximation2.towerApproxCenteredGramBound := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    h, -⟩ := TowerApproximation2.general_approximation_statements
  exact h

private theorem frame_condition_of_product_law : TowerApproximation2.modApproxOfProductUniform :=
    TowerApproximation2.general_approximation_statements.1

private theorem frame_control_of_approximation : Symmetrization.NearFixedPullback := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := Symmetrization.symmetrization_laws_hold coupling_laws_hold height_prime_laws_hold
      TowerApproximation2.general_approximation_statements; exact h

private theorem frame_condition_mono {S : PrimeFrameData d n} {Z : σ → IntRandomVariable} {p p' m : ℝ} (hLift :
    TowerApproximation2.primeBlockLiftExistence S Z p m)
    (hp : p ≤ p') : TowerApproximation2.primeBlockLiftExistence S Z p' m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hLiftMono, -⟩ :=
    coupling_laws_hold
  obtain ⟨B, hB, hW⟩ := hLift
  exact ⟨B, hB, fun P hP hNotMem17 => (hW P hP hNotMem17).imp fun E hE => hLiftMono _ Z E p p' hE hp⟩

private theorem frame_condition_rename {S : PrimeFrameData d n} {Z : σ → IntRandomVariable} {p m : ℝ} (hLift :
    TowerApproximation2.primeBlockLiftExistence S Z p m)
    (hL : ∀ α, Loc (Z α)) (g : finiteRenamingGroup) : TowerApproximation2.primeBlockLiftExistence S (renameFamily g Z) p m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hLiftRename, -⟩ := coupling_laws_hold
  obtain ⟨B, hB, hW⟩ := hLift
  exact ⟨B, hB, fun P hP hNotMem17 => (hW P hP hNotMem17).elim fun E hE => ⟨_, hLiftRename _ Z E p hE hL g⟩⟩

private theorem frame_condition_change_frame {S : PrimeFrameData d n} {Z Z' : σ → IntRandomVariable} {p m π : ℝ} (hLift :
    TowerApproximation2.primeBlockLiftExistence S Z p m)
    (hZ' : FamilyDisagreementBound Z Z' π) : TowerApproximation2.primeBlockLiftExistence S Z' (p + π) m := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hLiftChange, -⟩ := coupling_laws_hold
  obtain ⟨B, hB, hW⟩ := hLift
  exact ⟨B, hB, fun P hP hNotMem17 => (hW P hP hNotMem17).imp fun E hE => hLiftChange _ Z Z' E p π hE hZ'⟩

private theorem weight_rep_zero (S : PrimeFrameData d n) (Z : σ → IntRandomVariable) (p m : ℝ) (hm : 0 ≤ m) :
    TowerApproximation2.towerApproximation S Z 0 0 0 p m := by
  refine ⟨∅, by simpa using hm, fun P hP _ E hE => ?_⟩
  have hζ := (S.primePowerCombinationLaws P hP).smul E 0 0 hE.1
  simp only [_root_.smul_zero, MetricCone.zero_smul'] at hζ
  have hr := ArithmeticModel.reduce_smul P (0 : ℝ≥0) (0 : A.M.F)
  simp only [MetricCone.zero_smul'] at hr
  simp [hζ, hr]

theorem representsWeights.mono (h : K.ScaleInequalities) {Z : σ → IntRandomVariable} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e e' : ℝ} {i i' c c' : ℕ} (hy : K.representsWeights Z a y e i c) (he : e ≤ e') (hi : i' ≤ i)
    (hc : c ≤ c') : K.representsWeights Z a y e' i' c' :=
  ⟨hy.1.mono h hc, approximation_mono _ _ _ _ _ _ _ _ _ _ hy.2 he
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) h.pi_lower_bounds.1.le)
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) h.mu_nonneg)⟩

theorem representsWeights.smul (h : K.ScaleInequalities) {Z : σ → IntRandomVariable} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (g : finiteRenamingGroup) (hLoc : ∀ α, Loc (Z α)) (hy : K.representsWeights Z a y e i c) :
    K.representsWeights (renameFamily g Z) a (g • y) e i c :=
  ⟨hy.1.smul h g, approximation_rename _ _ _ _ _ _ _ g hy.2 (weight_families_invariant K.level a).1 hLoc⟩

theorem representsWeights.change_frame (h : K.ScaleInequalities) {Z Z' : σ → IntRandomVariable} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} {i c : ℕ} (hDisagree : FamilyDisagreementBound Z Z' K.π) (hy : K.representsWeights Z a y e (i + 1) c) :
    K.representsWeights Z' a y e i c := by
  refine ⟨hy.1, ?_⟩
  have h' := approximation_change_frame _ _ _ _ _ _ _ Z' K.π hy.2 hDisagree
  rwa [Nat.cast_succ, add_one_mul, add_sub_cancel_right] at h'

theorem representsWeights.boxSum (h : K.ScaleInequalities) {Z : σ → IntRandomVariable} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' : ℝ} {i c c' : ℕ} (hy : K.representsWeights Z a y e i c)
    (hy' : K.representsWeights Z b y' e' i c') (hc : c + c' ≤ K.Q ^ 60) :
    K.representsWeights Z (a + b) (y ⊞₂ y') (e + e' + 1) i (c + c' + 1) := by
  have hLowY := hy.1.low h ((Nat.le_add_right c c').trans hc)
  have hLow := hy'.1.low h ((Nat.le_add_left c' c).trans hc)
  refine ⟨hy.1.boxSum h hy'.1 hc, approximation_mono _ _ _ _ _ _ _ _ _ _
    (weight_rep_box_sum _ _ _ _ _ _ _ _ _ _ _ hy.2 hy'.2 hLowY hLow) ?_ le_rfl ?_⟩
  · linarith [h.trace_error_le_one]
  · push_cast
    linarith [h.budgetBounds.2.1]

theorem representsWeights.shift_nsmul (h : K.ScaleInequalities) {Z : σ → IntRandomVariable} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (N : ℕ) (hy : K.representsWeights Z a y e i c) :
    K.representsWeights Z ((N : ℝ≥0) • a) ((N : ℝ≥0) • y) (N * e) i ((N + 1) * c) := by
  have hrep := weight_rep_smul _ _ _ _ _ _ _ (N : ℝ≥0) hy.2
  rw [NNReal.coe_natCast] at hrep
  refine ⟨(hy.1.natCast_smul h N).mono h (Nat.mul_le_mul_right c N.le_succ),
    approximation_mono _ _ _ _ _ _ _ _ _ _ hrep le_rfl le_rfl ?_⟩
  have := mul_nonneg (mul_nonneg N.cast_nonneg c.cast_nonneg) h.mu_nonneg
  push_cast
  linarith

theorem representsWeights.scale_by_k_of_small (h : K.ScaleInequalities) {Z : σ → IntRandomVariable} {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} {i : ℕ} (hs : K.smallFiltration y) (hy : K.representsWeights Z a y e i 1) :
    K.representsWeights Z ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * e) i 1 := by
  have hrep := weight_rep_smul _ _ _ _ _ _ _ (K.k : ℝ≥0) hy.2
  rw [NNReal.coe_natCast] at hrep
  exact ⟨hs.scaled_by_k_bounded h hy.1.1, hrep⟩

theorem represents_zero (h : K.ScaleInequalities) (Z : σ → IntRandomVariable) (i : ℕ) : K.representsWeights Z 0 0 0 i 0 :=
  ⟨bounded_zero2 h, weight_rep_zero _ _ _ _ (by simp)⟩

theorem representsWeights.extend_by_zero (h : K.ScaleInequalities) {τ : Type} [Fintype τ] [DecidableEq τ] {f : τ → σ}
    {Z : σ → IntRandomVariable} {a : σ × Fin n → ℝ≥0} {b : τ × Fin n → ℝ≥0} {y : A.M.F} {e : ℝ} {i c : ℕ}
    (hf : Function.Injective f) (hab : ∀ β j, a (f β, j) = b (β, j))
    (ha : ∀ x, x.1 ∉ Set.range f → a x = 0) (hy : K.representsWeights (Z ∘ f) b y e i c) :
    K.representsWeights Z a y e i c := by
  have hb : (fun x : τ × Fin n => a (f x.1, x.2)) = b := funext fun x => hab x.1 x.2
  refine ⟨hy.1, weight_rep_extend_by_zero _ ⟨f, hf⟩ _ _ _ _ _ _ ?_ ha⟩
  change TowerApproximation2.towerApproximation K.level (Z ∘ f)
      (fun x : τ × Fin n => a (f x.1, x.2)) y e _ _
  rw [hb]
  exact hy.2

theorem representsWeights.to_frame_control (h : K.ScaleInequalities) {Z : σ → IntRandomVariable} {a : σ × Fin n → ℝ≥0} {y : A.M.F}
    {e : ℝ} {i c : ℕ} (hy : K.representsWeights Z a y e i c) :
    Symmetrization.NearFixedOfApprox K.level Z y e (i * K.π) (c * K.μ) := by
  have hs := frame_control_of_approximation K.level Z Z _ y e _ _ 0 (fun _ => AddMonoidHom.id _) hy.2
    (weight_families_invariant K.level a).1 ⟨∅, by simp, fun _ _ _ => ⟨fun x => ⟨x, rfl⟩, fun _ => rfl⟩⟩
  rwa [add_zero] at hs

theorem frame_conditions_of_size_bounds (h : K.ScaleInequalities) {Z Z' : σ → IntRandomVariable} {z : σ → ℝ} (g : finiteRenamingGroup)
    (hProdUnif : ApproxProductUniform Z z 0) (hz : ∀ α, K.scaleSq ≤ z α) (hcard : Fintype.card σ ≤ K.Q ^ 15) :
    TowerApproximation2.primeBlockLiftExistence K.level Z K.π 0 ∧ TowerApproximation2.primeBlockLiftExistence K.level Z (10 * K.π) 0 ∧
      (FamilyDisagreementBound (renameFamily g Z) Z' K.π → TowerApproximation2.primeBlockLiftExistence K.level Z' (10 * K.π) 0) := by
  have hsum : ∑ α, 2 * Real.exp (n * K.level.logPrimeUpperBound - z α) ≤ K.π := calc
    _ ≤ ∑ _α : σ, 2 * Real.exp (n * K.level.logPrimeUpperBound - K.scaleSq) :=
        Finset.sum_le_sum fun α _ => by have := hz α; gcongr
    _ = Fintype.card σ * (2 * Real.exp (n * K.level.logPrimeUpperBound - K.scaleSq)) := by simp
    _ ≤ 100 * (K.Q : ℝ) ^ 15 * Real.exp (n * K.level.logPrimeUpperBound - K.scaleSq) := by
        have hc : (Fintype.card σ : ℝ) ≤ (K.Q : ℝ) ^ 15 := by exact_mod_cast hcard
        nlinarith [Real.exp_pos (n * K.level.logPrimeUpperBound - K.scaleSq), h.q_pow_pos 15]
    _ ≤ (K.Q : ℝ) ^ 60 * Real.exp (n * K.level.logPrimeUpperBound - K.scaleSq) := by
        gcongr; exact h.hundred_mul_q_pow_le_real (by norm_num)
    _ ≤ K.π := h.pi_lower_bounds.2.2
  have hπ := h.pi_lower_bounds.1
  have h₁ : TowerApproximation2.primeBlockLiftExistence K.level Z K.π 0 := frame_condition_mono (frame_condition_of_product_law K.level Z z 0
      hProdUnif) (by linarith)
  exact ⟨h₁, frame_condition_mono h₁ (by linarith),
    fun hZ' => frame_condition_mono (frame_condition_change_frame (frame_condition_rename h₁ hProdUnif.1 g) hZ') (by linarith)⟩

theorem representsWeights.distance_gram_and_norm_bounds (h : K.ScaleInequalities) {Z : σ → IntRandomVariable} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' : ℝ} {i i' c c' : ℕ} (hLift : TowerApproximation2.primeBlockLiftExistence K.level Z (10 * K.π) 0)
    (hy : K.representsWeights Z a y e i c) (hy' : K.representsWeights Z b y' e' i' c') (hi : 10 ≤ i)
    (hi' : 10 ≤ i') (hc : c + c' ≤ K.Q ^ 59) :
    |dist y y' - TowerApproximation2.coefficientDistance K.level a b| ≤ e + e' + 1 ∧
      |pairing2 y.centerByFirstMoment y'.centerByFirstMoment - TowerApproximation2.blockGramForm K.level (fun x => (a x : ℝ)) fun x => (b x : ℝ)| ≤
        e * TowerApproximation2.coefficientDistance K.level b 0 + e' * (TowerApproximation2.coefficientDistance K.level a 0 + 2 *
            e) + 1 ∧
      |norm2 y.centerByFirstMoment - TowerApproximation2.coefficientDistance K.level a 0| ≤ e ∧ |y.firstMoment| ≤ e ∧
          TowerApproximation2.coefficientDistance K.level a a = 0 := by
  have hμ := h.mu_nonneg
  have hCSumLe : c + c' ≤ K.Q ^ 60 :=
    hc.trans (Nat.pow_le_pow_right (by linarith [h.Q_lower_bound]) (by norm_num))
  have hCardBound : (c : ℝ) * K.μ + c' * K.μ + 0 + K.level.degreeErrorBudget < K.level.candidatePrimes.card := by
    refine h.lt_prime_card_of_le_budget ?_
    have hCSumReal : ((c + c' : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 59 := by exact_mod_cast hc
    have hQ := h.hundred_mul_q_pow_le_real (i := 59) (j := 60) (by norm_num)
    push_cast at hCSumReal
    nlinarith [h.budgetBounds.2.1, h.one_le_q_pow_real 59]
  have hCCardLt : (c : ℝ) * K.μ + 0 < K.level.candidatePrimes.card := by
    nlinarith [h.budgetBounds.1, c'.cast_nonneg (α := ℝ)]
  have hCPrimeCardLt : (c' : ℝ) * K.μ + 0 < K.level.candidatePrimes.card := by
    nlinarith [h.budgetBounds.1, c.cast_nonneg (α := ℝ)]
  have hLowY := hy.1.low h ((Nat.le_add_right c c').trans hCSumLe)
  have hLow := hy'.1.low h ((Nat.le_add_left c' c).trans hCSumLe)
  have hp : ∀ j : ℕ, 10 ≤ j → 10 * K.π ≤ j * K.π := fun j hj =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast hj) h.pi_lower_bounds.1.le
  have r : TowerApproximation2.towerApproximation K.level Z a y e (10 * K.π) (c * K.μ) :=
    approximation_mono _ _ _ _ _ _ _ _ _ _ hy.2 le_rfl (hp i hi) le_rfl
  have r' : TowerApproximation2.towerApproximation K.level Z b y' e' (10 * K.π) (c' * K.μ) :=
    approximation_mono _ _ _ _ _ _ _ _ _ _ hy'.2 le_rfl (hp i' hi') le_rfl
  have hD := weight_rep_gram_bound _ _ _ _ _ _ _ _ _ _ _ _ r r' hLowY hLow hLift hCardBound
  have hI := weight_rep_centered_gram_bound _ _ _ _ _ _ _ _ _ _ _ _ r r' hLowY hLow hLift hCardBound
  have hN := weight_rep_norm_moment_bounds _ _ _ _ _ _ _ _ r hLift hCCardLt
  have hN' := weight_rep_norm_moment_bounds _ _ _ _ _ _ _ _ r' hLift hCPrimeCardLt
  have hTraceErrLeOne := h.trace_error_le_one
  have hSqrtNonneg : 0 ≤ K.level.stepApproximationError := Real.sqrt_nonneg _
  have hEPrimeNonneg : 0 ≤ e' := (abs_nonneg _).trans hN'.2.2
  have hny : norm2 y ≤ TowerApproximation2.coefficientDistance K.level a 0 + e := by linarith [(abs_le.1 hN.1).2]
  refine ⟨hD.1.trans
      (by linarith), hI.trans ?_, hN.2.1, hN.2.2,
      by simp [TowerApproximation2.coefficientDistance, TowerApproximation2.blockGramForm]⟩
  nlinarith [mul_le_mul_of_nonneg_left hny hEPrimeNonneg]

end ScaleParameters

end ArithBounds.PrimeFrameApproximation
