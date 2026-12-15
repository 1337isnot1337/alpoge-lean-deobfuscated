/- Reading edition
Defines a constrained approximation structure for residue variables and bounds the
probability that shifted or combined variables disagree with reduced integer lifts,
holding eventually along the scale filter for prime powers.
-/

module

public import P.AuxiliaryBounds.L.LineCombinationsAndThreePointCuts

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Locality
export _root_.AuxiliaryTheory.PrimeCoordinates.Locality (fst_factors_through_pair snd_factors_through_pair nondegenerate_fst_of_pair nondegenerate_snd_of_pair)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Locality
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions
export _root_.AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions (inv_rename_cancel)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (PowerOfTwoConstraints scaleFilter eventually_mul_lambda_pow_le_J eventually_le_J eventually_entropy_error_le eventually_mul_log_pow_le_lambda)
export _root_.AuxiliaryTheory.PrimeCoordinates (eventually_le_lambda eventually_le_log eventually_integerLift_sizeParams shift_wraparound_prob_le project2)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Sc
export _root_.AuxiliaryTheory.PrimeCoordinates.Sc (t)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Sc
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates _root_.AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions
open MetricCone TowerApproximation

structure LiftApproxParams (s : Sc) (m q q' : ℕ) [NeZero m] [NeZero q] [NeZero q'] : Prop where
  two : 2 ≤ q
  hTwoLeQ3 : 2 ≤ q'
  eventually_sizeParams_of_large_radius : ∀ X : SampleDomain → ZMod q, Uniform2 X → ∃ E : SampleDomain → ZMod m, Uniform2 E ∧
    prob (fun ω => E ω ≠ project2 m (lift2 X) ω) ≤ 2 * s.J⁻¹ ^ 5
  hLiftNondeg2 : ∀ Y : SampleDomain → ZMod q', Uniform2 Y → ∃ E : SampleDomain → ZMod m, Uniform2 E ∧
    prob (fun ω => E ω ≠ project2 m (lift2 Y) ω) ≤ 2 * s.J⁻¹ ^ 5
  wrap : (6 * q' : ℝ) / q ≤ s.J⁻¹ ^ 5
  share : 8 * s.J⁻¹ ^ 5 ≤ s.J⁻¹ ^ 4

theorem integerLift_determinedBy {q : ℕ} (X : SampleDomain → ZMod q) : determinedBy (lift2 X) X :=
  fun _ _ e => congrArg (fun x : ZMod q => (x.val : ℤ)) e

theorem primePowerApprox_rename {s : Sc} {m : ℕ} [NeZero m] {E : SampleDomain → ZMod m} {V : SampleDomain → ℤ} (h : PrimePowerApproximation s E V)
    {Δ : Type} {Z : SampleDomain → Δ} (hDataZ : Loc Z) (hV : determinedBy V Z) {g : RenamingGroup} (hg : rename2 g Z = Z) :
    PrimePowerApproximation s (rename2 g E) V :=
  rename_eq_of_factors_through hg hV ▸ h.rename2 (hDataZ.of_determined hV) g

section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
abbrev shiftedX (v : ℕ) : SampleDomain → ZMod q := rename2 (B.g v) B.X
omit [NeZero q] [NeZero q'] in
theorem shiftedX_determinedBy {Δ : Type} {Z : SampleDomain → Δ} (hX : determinedBy B.X Z) (hY : determinedBy B.Y Z) (v : ℕ) :
    determinedBy (shiftedX B v) Z := by
  rw [shiftedX, B.hRenameShift v]
  exact fun ω ω' e => congrArg₂ (fun x (y : ZMod q') => x + ((v * y.val : ℤ) : ZMod q))
    (hX ω ω' e) (hY ω ω' e)

omit [NeZero q] [NeZero q'] in
theorem determinedBy_pair_Y_shiftedX (v : ℕ) : determinedBy (pair2 B.X B.Y) (pair2 B.Y (shiftedX B v)) := by
  intro ω ω' e
  have e₁ : coord2 q' B.secondIndex ω = coord2 q' B.secondIndex ω' := congrArg Prod.fst e
  have e₂ : shiftedX B v ω = shiftedX B v ω' := congrArg Prod.snd e
  rw [shiftedX, B.hRenameShift v] at e₂
  simp only [shift2, lift2, e₁] at e₂
  exact Prod.ext (add_right_cancel e₂) e₁

omit [NeZero q] [NeZero q'] in
theorem fixedByStabilizer_smul_g {X : Type} [MulAction RenamingGroup X] {z : X} (hz : Invariant2 (pair2 B.X B.Y) z) (v : ℕ) :
    Invariant2 (pair2 B.X B.Y) (B.g v • z) := by
  refine (hz.smul (B.g v)).mono fun ω ω' e => Prod.ext
    (shiftedX_determinedBy B (Locality.fst_factors_through_pair _ _) (Locality.snd_factors_through_pair _ _) v ω ω' e) ?_
  have hY := congrFun (B.rename_invariant v)
  exact (hY ω).trans ((congrArg Prod.snd e).trans (hY ω').symm)

omit [NeZero q] [NeZero q'] in
theorem rename_shiftedX_of_translate {g : RenamingGroup} {X₀ : SampleDomain → ZMod q} (hX : rename2 g B.X = fun ω => B.X ω + X₀ ω)
    (hY : rename2 g B.Y = B.Y) (v : ℕ) : rename2 g (shiftedX B v) = fun ω => shiftedX B v ω + X₀ ω := by
  funext ω
  have e := congrFun (B.hRenameShift v)
  have hY' : coord2 q' B.secondIndex (g.1.symm ω) = coord2 q' B.secondIndex ω := congrFun hY ω
  have hX' : coord2 q B.firstIndex (g.1.symm ω) = coord2 q B.firstIndex ω + X₀ ω := congrFun hX ω
  change rename2 (B.g v) (coord2 q B.firstIndex) (g.1.symm ω) = rename2 (B.g v) (coord2 q B.firstIndex) ω + X₀ ω
  rw [e, e]
  simp only [shift2, lift2, hY', hX']
  ring

variable (h : LiftApproxParams s m q q')
include h
theorem LiftApproxParams.nondegenerate_shifted_x (v : ℕ) : Uniform2 (pair2 (shiftedX B v) B.Y) := by
  have e : pair2 (shiftedX B v) B.Y = rename2 (B.g v) (pair2 B.X B.Y) :=
    funext fun ω => Prod.ext rfl (congrFun (B.rename_invariant v) ω).symm
  exact e ▸ (B.exists_uniform_multiplier_of_lifts h.two h.hTwoLeQ3).rename2 (B.g v)

theorem LiftApproxParams.error_nonneg2 : 0 ≤ s.J⁻¹ ^ 5 := le_trans (by positivity) h.wrap

theorem LiftApproxParams.shift_wraparound_prob_le {v : ℕ} (hWitness : v ≤ 6) :
    prob (fun ω => lift2 (shiftedX B v) ω ≠ lift2 B.X ω + v * lift2 B.Y ω) ≤ s.J⁻¹ ^ 5 := by
  obtain ⟨hX, -, hi⟩ := nondegenerate_pair_iff.1 (B.exists_uniform_multiplier_of_lifts h.two h.hTwoLeQ3)
  have hb : ∀ ω, |((v * lift2 B.Y ω : ℤ) : ℝ)| ≤ 6 * q' := fun ω => by
    push_cast; rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (by exact_mod_cast hWitness) (abs_integerLift_le_modulus _ _) (abs_nonneg _) (by norm_num)
  rw [shiftedX, B.hRenameShift v]
  exact (PrimeCoordinates.shift_wraparound_prob_le hX (indep_of_determined_right hi fun _ _ e => by simp only [lift2, e]) hb).trans h.wrap

theorem LiftApproxParams.combine_approx_shiftedX {E₁ E₂ : SampleDomain → ZMod m} {a b : ℝ} (h₁ : prob (fun ω => E₁ ω ≠ project2 m (lift2 B.X) ω) ≤ a)
    (h₂ : prob (fun ω => E₂ ω ≠ project2 m (lift2 B.Y) ω) ≤ b) {v : ℕ} (hWitness : v ≤ 6) :
    prob (fun ω => scaledCombination E₁ E₂ v ω ≠ project2 m (lift2 (shiftedX B v)) ω) ≤ a + b + s.J⁻¹ ^ 5 := by
  refine event_measure_le_add_of_imp_or (prob_or_le_add h₁ h₂) (h.shift_wraparound_prob_le B hWitness) fun ω n₁ n₂ => ?_
  push Not at n₁ n₂ ⊢
  simp only [scaledCombination, n₁.1, n₁.2, project2, n₂]; push_cast; ring

theorem LiftApproxParams.approx_X_of_combine_neg_six {E E₂ : SampleDomain → ZMod m} {a b : ℝ}
    (h₁ : prob (fun ω => E ω ≠ project2 m (lift2 (shiftedX B 6)) ω) ≤ a)
    (h₂ : prob (fun ω => E₂ ω ≠ project2 m (lift2 B.Y) ω) ≤ b) :
    prob (fun ω => scaledCombination E E₂ (-6) ω ≠ project2 m (lift2 B.X) ω) ≤ a + b + s.J⁻¹ ^ 5 := by
  refine event_measure_le_add_of_imp_or (prob_or_le_add h₁ h₂) (h.shift_wraparound_prob_le B le_rfl) fun ω n₁ n₂ => ?_
  push Not at n₁ n₂ ⊢
  simp only [scaledCombination, n₁.1, n₁.2, project2, n₂]; push_cast; ring

theorem LiftApproxParams.primePowerApprox_rename_inv_shiftedX {E : SampleDomain → ZMod m} {v : ℕ} (hE : PrimePowerApproximation s E (lift2 (shiftedX B v))) :
    PrimePowerApproximation s (rename2 (B.g v)⁻¹ E) (lift2 B.X) := by
  have := hE.rename2 ((Locality.nondegenerate_fst_of_pair (h.nondegenerate_shifted_x B v)).1.comp fun x => (x.val : ℤ)) (B.g v)⁻¹
  rwa [show rename2 (B.g v)⁻¹ (lift2 (shiftedX B v)) = lift2 (rename2 (B.g v)⁻¹ (shiftedX B v)) from rfl, inv_rename_cancel] at this

theorem LiftApproxParams.locality_integerLift_Y : Loc (lift2 B.Y) :=
  (Locality.nondegenerate_snd_of_pair (B.exists_uniform_multiplier_of_lifts h.two h.hTwoLeQ3)).1.comp fun x => (x.val : ℤ)

theorem LiftApproxParams.primePowerApprox_rename_inv_Y {E : SampleDomain → ZMod m} (hE : PrimePowerApproximation s E (lift2 B.Y)) (v : ℕ) :
    PrimePowerApproximation s (rename2 (B.g v)⁻¹ E) (lift2 B.Y) :=
  primePowerApprox_rename hE (Locality.nondegenerate_snd_of_pair (B.exists_uniform_multiplier_of_lifts h.two h.hTwoLeQ3)).1 (integerLift_determinedBy _)
    ((congrArg (rename2 (B.g v)⁻¹) (B.rename_invariant v).symm).trans (inv_rename_cancel _ _))

end Box

theorem sampleDegrees_le_six (v : Fin 3) : interpolationNodes v ≤ 6 := by
  fin_cases v <;> simp [interpolationNodes]

theorem primePowerApprox_disagree_le {s : Sc} {m : ℕ} [NeZero m] {E E' : SampleDomain → ZMod m} {V : SampleDomain → ℤ} (h : PrimePowerApproximation s E V)
    (h' : PrimePowerApproximation s E' V) : prob (fun ω => E ω ≠ E' ω) ≤ 2 * s.J⁻¹ ^ 4 := by
  refine (event_measure_le_add_of_imp_or h.2 h'.2 fun ω n₁ n₂ (n : E ω ≠ E' ω) => ?_).trans_eq (by ring)
  exact n ((not_not.1 n₁).trans (not_not.1 n₂).symm)

theorem eventually_seven_le_prime {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, ∀ p : PowerOfTwoConstraints C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [eventually_le_J 7] with s hIndexJ p
  exact_mod_cast hIndexJ.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1)

private theorem four_mul_le_inv_twenty_mul {l S : ℝ} (hl : 5 ≤ l) (hS0 : 0 ≤ S) (h : l ^ 2 * S ≤ l⁻¹ ^ 2) :
    4 * S ≤ (20 * l)⁻¹ := by
  have h4 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ l ^ 2)
  rw [← mul_assoc, ← pow_add, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow] at h4
  rw [← one_div, le_div_iff₀ (by positivity)]
  have hSMulLNonneg := mul_nonneg hS0 (by linarith : 0 ≤ l)
  have hCubeMulSLLe := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hl 3) hSMulLNonneg
  norm_num at hCubeMulSLLe h4
  nlinarith

theorem eventually_withinBounds2 (n C₀ : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ p : PowerOfTwoConstraints C₀ s.J,
    withinBounds ((p.1 : ℕ) ^ n) s.lam s.etaOfScale (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ s.t := by
  filter_upwards [eventually_entropy_error_le 2, eventually_le_J 2, eventually_le_lambda 5, eventually_le_log (n * (C₀ + 1) + 1), eventually_mul_log_pow_le_lambda 1 2,
    eventually_mul_lambda_pow_le_J 1 1] with s hF hIndexJ hl ht hlt hLambdaPowLeJ2 p
  have hi : 2 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one (by linarith)]; exact hIndexJ
  have hJInvNonneg : 0 ≤ s.J⁻¹ := by positivity
  have hτ : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by nlinarith [pow_nonneg hJInvNonneg 3]
  have hNMulSuccCNonneg : (0 : ℝ) ≤ n * (C₀ + 1) := by positivity
  have h1 : 1 ≤ Real.log s.J := by unfold Sc.t at ht; linarith
  have hN : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.t ^ 2 := by
    have := Real.log_le_log (by exact_mod_cast p.1.2.pos)
      (p.2.2.trans (by rw [pow_succ']; gcongr) : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1))
    rw [Real.log_pow] at this
    rw [ZMod.card, Nat.cast_pow, Real.log_pow, sq]; unfold Sc.t at *
    push_cast at this ⊢
    nlinarith [mul_le_mul_of_nonneg_left this (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  refine ⟨by linarith, sq_nonneg _,
    pow_le_one₀ (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ h1),
    ⟨by nlinarith [pow_le_of_le_one hJInvNonneg (by linarith) (show 3 ≠ 0 by norm_num)], four_mul_le_inv_twenty_mul hl
    (Real.sqrt_nonneg _) (hF _ _ (by positivity) hτ (hN.trans (by linarith)))⟩,
    Real.sqrt_le_iff.2 ⟨by linarith, hN⟩⟩

theorem eventually_liftApproxParams_budget (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, ∀ (p : PowerOfTwoConstraints C₀ s.J) (k k' : ℕ),
    1 ≤ k → k < k' → LiftApproxParams s ((p.1 : ℕ) ^ n) (s.basePowAddTwo n C₀ k') (s.basePowAddTwo n C₀ k) := by
  filter_upwards [eventually_integerLift_sizeParams n (by omega : 1 ≤ C₀), eventually_le_J 8] with s hs hIndexJ p k k' hk hk'
  have hJPos : 0 < s.J := by linarith
  have hb : ∀ j, j ≠ 0 → s.base_proof n C₀ ≤ s.basePowAddTwo n C₀ j := fun j hj =>
    (Nat.le_self_pow hj _).trans (Nat.le_add_right _ 2)
  have hB : s.J ^ 20 ≤ (s.base_proof n C₀ : ℝ) :=
    (pow_le_pow_right₀ (by linarith) (by nlinarith)).trans (Nat.le_ceil _)
  have hB1 : (1 : ℝ) ≤ s.base_proof n C₀ := (one_le_pow₀ (by linarith)).trans hB
  have hq : (s.base_proof n C₀ : ℝ) * (s.base_proof n C₀ : ℝ) ^ k ≤ (s.base_proof n C₀ : ℝ) ^ k' := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hB1 hk'
  have hc : 18 ≤ s.J⁻¹ ^ 5 * s.base_proof n C₀ := by
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 8) hIndexJ 15, pow_pos hJPos 5]
  refine ⟨s.two_le_base_pow_add_two _ _ _, s.two_le_base_pow_add_two _ _ _, fun X hX => (hs _ X (hb k' (by omega)) hX).2 p,
    fun Y hY => (hs _ Y (hb k (by omega)) hY).2 p, ?_, ?_⟩
  · simp only [Sc.basePowAddTwo]; push_cast
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ s.J⁻¹ ^ 5),
      mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ (s.base_proof n C₀ : ℝ) ^ k),
      one_le_pow₀ (n := k) hB1, (by positivity : 0 ≤ s.J⁻¹ ^ 5)]
  · have hEightMulJInvLeOne : 8 * s.J⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hJPos]; exact hIndexJ
    rw [pow_succ]; nlinarith [pow_nonneg (inv_nonneg.2 hJPos.le) 4]

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions
