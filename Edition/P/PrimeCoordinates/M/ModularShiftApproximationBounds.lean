/- Reading edition
Bounds errors from modular wraparound and renaming in forward and reverse line samples and
establishes eventual approximation bounds for prime powers.
-/

module

public import P.PrimeCoordinates.T.ThreePointTowerShiftEstimates

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions
open MetricCone TowerApproximation

structure TranscendenceBasisAlgSize (s : Sc) (m q q' : ℕ) [NeZero m] [NeZero q] [NeZero q'] : Prop where
  two : 2 ≤ q
  two_le_qPrime : 2 ≤ q'
  eventually_sizeParams_of_large_radius : ∀ X : SampleDomain → ZMod q, Uniform2 X → ∃ E : SampleDomain → ZMod m, Uniform2 E ∧ prob (fun ω => E ω ≠ project2 m (lift2 X) ω) ≤ 2 * s.J⁻¹ ^ 5
  approximate_Y : ∀ Y : SampleDomain → ZMod q', Uniform2 Y → ∃ E : SampleDomain → ZMod m, Uniform2 E ∧ prob (fun ω => E ω ≠ project2 m (lift2 Y) ω) ≤ 2 * s.J⁻¹ ^ 5
  wrap : (6 * q' : ℝ) / q ≤ s.J⁻¹ ^ 5
  share : 8 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4

theorem integerLift_determined {q : ℕ} (X : SampleDomain → ZMod q) : determinedBy (lift2 X) X := by prove_determined_by

section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
abbrev shiftedX (v : ℕ) : SampleDomain → ZMod q := rename2 (B.g v) B.X
omit [NeZero q] [NeZero q'] in
theorem shiftedX_determined {Δ : Type} {Z : SampleDomain → Δ} (hX : determinedBy B.X Z) (hY : determinedBy B.Y Z) (v : ℕ) : determinedBy (shiftedX B v) Z :=
  fun ω ω' e => by simp only [shiftedX, B.hRenameShift, shift2, lift2, hX ω ω' e, hY ω ω' e]
omit [NeZero q] [NeZero q'] in
theorem pair_determined_by_shifted_pair (v : ℕ) : determinedBy (pair2 B.X B.Y) (pair2 B.Y (shiftedX B v)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  simp only [shiftedX, B.hRenameShift, shift2, lift2, e₁, add_left_inj] at e₂
  exact Prod.ext e₂ e₁
omit [NeZero q] [NeZero q'] in
theorem fixedByStabilizer_shift_action {X : Type} [MulAction RenamingGroup X] {z : X} (hz : Invariant2 (pair2 B.X B.Y) z) (v : ℕ) :
    Invariant2 (pair2 B.X B.Y) (B.g v • z) := (hz.smul (B.g v)).mono
  (pair_determinedBy_restrict_union (shiftedX_determined B (fst_factors_through_pair _ _) (snd_factors_through_pair _ _) v)
    (determined_by_trans (fun ω ω' e => (congrFun (B.rename_invariant v) ω).trans (e.trans (congrFun (B.rename_invariant v) ω').symm)) (snd_factors_through_pair _ _)))
omit [NeZero q] [NeZero q'] in
theorem rename_shiftedX_add {g : RenamingGroup} {X₀ : SampleDomain → ZMod q} (hX : rename2 g B.X = fun ω => B.X ω + X₀ ω) (hY : rename2 g B.Y = B.Y)
    (v : ℕ) : rename2 g (shiftedX B v) = fun ω => shiftedX B v ω + X₀ ω := funext fun ω => by
  have e₁ : B.X (g.1.symm ω) = B.X ω + X₀ ω := congrFun hX ω
  have e₂ : B.Y (g.1.symm ω) = B.Y ω := congrFun hY ω
  rw [shiftedX, B.hRenameShift]
  simp only [rename2, Function.comp_apply, shift2, lift2, e₁, e₂]
  ring

variable (h : TranscendenceBasisAlgSize s m q q')
include h
theorem TranscendenceBasisAlgSize.nondegenerate_shifted_pair (v : ℕ) : Uniform2 (pair2 (shiftedX B v) B.Y) := by
  have := (B.exists_uniform_multiplier_of_lifts h.two h.two_le_qPrime).rename2 (B.g v)
  rwa [show rename2 (B.g v) (pair2 B.X B.Y) = pair2 (shiftedX B v) (rename2 (B.g v) B.Y) from rfl, B.rename_invariant] at this
theorem TranscendenceBasisAlgSize.error_nonneg : 0 ≤ s.J⁻¹ ^ 5 := le_trans (by positivity) h.wrap
theorem TranscendenceBasisAlgSize.shift_wraparound_prob_le {v : ℕ} (hWitness : v ≤ 6) :
    prob (fun ω => lift2 (shiftedX B v) ω ≠ lift2 B.X ω + v * lift2 B.Y ω) ≤ s.J⁻¹ ^ 5 := by
  obtain ⟨hNondeg, -, i⟩ := nondegenerate_pair_iff.1 (B.exists_uniform_multiplier_of_lifts h.two h.two_le_qPrime)
  rw [shiftedX, B.hRenameShift]
  refine (AuxiliaryTheory.PrimeCoordinates.shift_wraparound_prob_le hNondeg (indep_of_determined_right i (by prove_determined_by)) (m := 6 * q') fun ω => ?_).trans h.wrap
  rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
  exact mul_le_mul (by exact_mod_cast hWitness) (abs_integerLift_le_modulus _ ω) (abs_nonneg _) (by norm_num)
theorem TranscendenceBasisAlgSize.linePoint_shift_error_le {E₁ E₂ : SampleDomain → ZMod m} {a b : ℝ} (h₁ : prob (fun ω => E₁ ω ≠ project2 m (lift2 B.X) ω) ≤ a)
    (h₂ : prob (fun ω => E₂ ω ≠ project2 m (lift2 B.Y) ω) ≤ b) {v : ℕ} (hWitness : v ≤ 6) :
    prob (fun ω => linearCombo E₁ E₂ v ω ≠ project2 m (lift2 (shiftedX B v)) ω) ≤ a + b + s.J⁻¹ ^ 5 :=
  event_measure_le_add_of_imp_or (prob_or_le_add h₁ h₂) (h.shift_wraparound_prob_le B hWitness) fun ω e e' => by
    simp only [not_or, not_not, project2] at e e' ⊢
    simp [linearCombo, e.1, e.2, e']
theorem TranscendenceBasisAlgSize.linePoint_neg_six_error_le {E E₂ : SampleDomain → ZMod m} {a b : ℝ} (h₁ : prob (fun ω => E ω ≠ project2 m (lift2 (shiftedX B 6)) ω) ≤ a)
    (h₂ : prob (fun ω => E₂ ω ≠ project2 m (lift2 B.Y) ω) ≤ b) :
    prob (fun ω => linearCombo E E₂ (-6) ω ≠ project2 m (lift2 B.X) ω) ≤ a + b + s.J⁻¹ ^ 5 :=
  event_measure_le_add_of_imp_or (prob_or_le_add h₁ h₂) (h.shift_wraparound_prob_le B le_rfl) fun ω e e' => by
    simp only [not_or, not_not, project2] at e e' ⊢
    simp [linearCombo, e.1, e.2, e']
theorem TranscendenceBasisAlgSize.approx_shiftedX_rename_inv {E : SampleDomain → ZMod m} {v : ℕ} (hE : PrimePowerApproximation s E (lift2 (shiftedX B v))) : PrimePowerApproximation s (rename2 (B.g v)⁻¹ E) (lift2 B.X) := by
  have := hE.rename2 ((nondegenerate_pair_iff.1 (h.nondegenerate_shifted_pair B v)).1.1.of_determined (integerLift_determined _)) (B.g v)⁻¹
  rwa [show rename2 (B.g v)⁻¹ (lift2 (shiftedX B v)) = lift2 (rename2 (B.g v)⁻¹ (shiftedX B v)) from rfl, inv_rename_cancel] at this
theorem TranscendenceBasisAlgSize.loc_integerLift_Y : Loc (lift2 B.Y) := (B.exists_uniform_multiplier_of_lifts h.two h.two_le_qPrime).1.of_determined (by prove_determined_by)
theorem TranscendenceBasisAlgSize.approx_Y_rename_inv {E : SampleDomain → ZMod m} (hE : PrimePowerApproximation s E (lift2 B.Y)) (v : ℕ) : PrimePowerApproximation s (rename2 (B.g v)⁻¹ E) (lift2 B.Y) := by
  have := hE.rename2 (h.loc_integerLift_Y B) (B.g v)⁻¹
  rwa [show rename2 (B.g v)⁻¹ (lift2 B.Y) = lift2 (rename2 (B.g v)⁻¹ B.Y) from rfl,
    show rename2 (B.g v)⁻¹ B.Y = B.Y from (congrArg _ (B.rename_invariant v).symm).trans (inv_rename_cancel _ _)] at this
end Box

theorem sampleDegrees_le_six (v : Fin 3) : sampleDegrees v ≤ 6 := by revert v; decide
theorem approx_disagreement_prob_le {s : Sc} {m : ℕ} [NeZero m] {E E' : SampleDomain → ZMod m} {V : SampleDomain → ℤ} (h : PrimePowerApproximation s E V) (h' : PrimePowerApproximation s E' V) :
    prob (fun ω => E ω ≠ E' ω) ≤ 2 * s.J⁻¹ ^ 4 :=
  two_mul (s.J⁻¹ ^ 4) ▸ event_measure_le_add_of_imp_or h.2 h'.2 fun _ e e' => not_not.2 ((not_not.1 e).trans (not_not.1 e').symm)
theorem approx_rename_of_fixed {s : Sc} {m : ℕ} [NeZero m] {E : SampleDomain → ZMod m} {V : SampleDomain → ℤ} (h : PrimePowerApproximation s E V) {Δ : Type}
    {Z : SampleDomain → Δ} (hDataZ : Loc Z) (hV : determinedBy V Z) {g : RenamingGroup} (hg : rename2 g Z = Z) : PrimePowerApproximation s (rename2 g E) V :=
  rename_eq_of_factors_through hg hV ▸ h.rename2 (hDataZ.of_determined hV) g

theorem eventually_goodPrime_ge_seven2 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, ∀ p : PowerOfTwoConstraints C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [eventually_le_J 7] with s hIndexJ p
  exact_mod_cast (hIndexJ.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem eventually_primePower_withinBounds (n C₀ : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ p : PowerOfTwoConstraints C₀ s.J,
    withinBounds ((p.1 : ℕ) ^ n) s.lam s.etaOfScale (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ s.t := by
  filter_upwards [eventually_scale_pos, eventually_entropy_error_le 1, eventually_le_log (n * (C₀ + 1)), eventually_mul_log_pow_le_lambda 1 2, eventually_le_lambda 80, eventually_le_J 2] with
    s ⟨ht, hLe3, hLamPowLeJ⟩ conditionalEntropy_le_error_bound hn hl h80 hIndexJ p
  have hJPos : 0 < s.J := by linarith
  have hLamPos : 0 < s.lam := by linarith
  have hp0 : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
  have hLogPLe : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) :=
          Real.log_le_log hp0 (p.2.2.trans (by rw [pow_succ']; gcongr))
      _ = (C₀ + 1) * s.t := by rw [Real.log_pow, Sc.t]; push_cast; ring
  have hLogCardLe : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.t ^ 2 := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    calc n * Real.log (p.1 : ℕ) ≤ n * ((C₀ + 1) * s.t) := by gcongr
      _ ≤ s.t ^ 2 := by nlinarith
  have inv : s.J⁻¹ ≤ 1 / 2 := by rw [one_div]; gcongr
  have share : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by
    rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine ⟨hLamPos.le, by unfold Sc.etaOfScale; positivity, ?_, ⟨?_, ?_⟩, Real.sqrt_le_iff.2 ⟨by linarith, hLogCardLe⟩⟩
  · exact pow_le_one₀ (inv_nonneg.2 (by linarith [show Real.log s.J = s.t from rfl]))
      (inv_le_one_of_one_le₀ (by linarith [show Real.log s.J = s.t from rfl]))
  · exact share.trans ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans inv)
  · have := conditionalEntropy_le_error_bound _ _ (by positivity) share (hLogCardLe.trans (by linarith))
    rw [Sc.invLambdaPow, pow_one, pow_one, ← le_div_iff₀' hLamPos] at this
    calc _ ≤ 4 * (s.lam⁻¹ / s.lam) := by gcongr
      _ ≤ (20 * s.lam)⁻¹ := by field_simp; linarith
theorem eventually_forward_sample_bounds (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, ∀ (p : PowerOfTwoConstraints C₀ s.J) (k k' : ℕ), 1 ≤ k → k < k' →
    TranscendenceBasisAlgSize s ((p.1 : ℕ) ^ n) (s.budget n C₀ k') (s.budget n C₀ k) := by
  filter_upwards [eventually_integerLift_sizeParams n (C₀ := C₀) (by omega), eventually_size_and_log_bounds n (C₀ := C₀) (by omega), eventually_le_J 18] with
    s eventually_sizeParams_of_large_radius ⟨_, _, base⟩ hIndexJ p k k' hk hk'
  have hJ1 : 1 ≤ s.J := by linarith
  have low : 18 * s.J ^ 5 ≤ s.base_proof n C₀ :=
    calc 18 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = 1 * s.J ^ 6 := by ring
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := C₀)]), by norm_num]
      _ ≤ _ := base
  have one : (1 : ℝ) ≤ s.base_proof n C₀ := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have hLeBudget : ∀ i, 1 ≤ i → s.base_proof n C₀ ≤ s.budget n C₀ i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.two_le_budget _ _ _, s.two_le_budget _ _ _, fun X hX => (eventually_sizeParams_of_large_radius _ X (hLeBudget k' (by omega)) hX).2 p,
    fun Y hY => (eventually_sizeParams_of_large_radius _ Y (hLeBudget k hk) hY).2 p, ?_, ?_⟩
  · have pos : (0 : ℝ) < s.budget n C₀ k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.budget, Sc.budget]
    push_cast
    have pow : (1 : ℝ) ≤ s.base_proof n C₀ ^ k := one_le_pow₀ one
    calc _ ≤ 6 * (3 * (s.base_proof n C₀ : ℝ) ^ k)   * s.J ^ 5 := by gcongr; linarith
      _ = (s.base_proof n C₀ : ℝ) ^ k * (18 * s.J ^  5) := by ring
      _ ≤ (s.base_proof n C₀ : ℝ) ^ k * s.base_proof n C₀ := by gcongr
      _ ≤ (s.base_proof n C₀ : ℝ) ^ k' := by rw [←   pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)

end AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions
