/- Reading edition
Approximates scaled integral step filtrations and bounds heights of sums by individual
heights plus a quadratic defect. Packages finite sums into certificates controlling mean,
height and reduction distances.
-/

module

public import P.Auxiliary.A.AdjustedHeightAndLocalDefectBounds
public import P.Auxiliary.F.FiltrationTruncationAndDefectBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly
open MetricCone

variable {A : ArithmeticModel} (d : DegreeTheory A) {y z : A.M.F}

theorem exists_scaled_step_approx (compatibility_of_successive_data : A.isFiniteBasic y) {r : ℝ} (hy : y.SupportedIn r) (t : ℝ≥0) :
    ∃ y', A.isFiniteBasic y' ∧ LocalModels.IsIntegerStep y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ d.D y' ≤ t * d.D y ∧ dist y' (t • y) ≤ 2 := by
  obtain ⟨θ, hθ, hD⟩ := d.exists_dyadic_approx (compatibility_of_successive_data.smul t) one_pos
  refine ⟨((t • y).discretize 1 θ one_pos).translate2 (-θ), ((compatibility_of_successive_data.smul t).discretize θ one_pos).translate2 _,
    FiltrationApproximation.integer_step_discretize_translate (hy.smul t) hθ, ?_, ?_⟩
  · rw [FiltrationApproximation.defect_translate, ← d.D_smul_translate t 0 y, Filtration2.translate_zero]
    exact hD
  · have shift := Filtration2.dist_translate_self (FiltrationApproximation.mass_eq_one A) ((t • y).discretize 1 θ one_pos) (-θ)
    have round := Filtration2.dist_discretize_le (θ := θ) one_pos (t • y)
    rw [FiltrationApproximation.mass_eq_one, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).discretize 1 θ one_pos).translate2 (-θ)) ((t • y).discretize 1 θ one_pos) (t • y), hθ.2]

theorem height_add_le {C : ℝ} (hA : d.DegreeEstimates C) {r : ℕ} (hr : 1 ≤ r) (compatibility_of_successive_data : A.isFiniteBasic y) (hFixedPair : A.isFiniteBasic z)
    (hy : LocalModels.IsIntegerStep y r) (hz : LocalModels.IsIntegerStep z r) (T : Finset Nat.Primes) :
    d.D (y ⊞₂ z) + ∑ P ∈ T, A.mapVector P y z * Real.log P ≤ d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have my := grid_bounded_one_iff_integer_step.2 hy
  have hZMem := grid_bounded_one_iff_integer_step.2 hz
  have box := hA.box y z 1 r one_pos hr' compatibility_of_successive_data hFixedPair my hZMem
  have part := (d.summable_log_mul_map_vector one_pos compatibility_of_successive_data hFixedPair my hZMem).sum_le_tsum T fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (ArithmeticModel.map_vector_nonneg ℓ y z)
  have log : Real.log (2 * r) ≤ 2 * r := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hScaledLog := mul_le_mul_of_nonneg_left log (mul_nonneg hA.nonneg (by linarith : (0 : ℝ) ≤ r))
  simp only [DegreeTheory.boxDegreeDefect, div_one] at box
  simp only [mul_comm (A.mapVector _ y z)]
  linarith

variable {ι : Type} (y : ι → A.M.F)

structure SumCertificate (C : ℝ) (ρ : ℕ) (s : Finset ι) (Y : A.M.F) (err : Nat.Primes → ℝ) : Prop where
  fin : A.isFiniteBasic Y
  mean : Y.mean2 = ∑ l ∈ s, (y l).mean2
  low_digit_sum_nonneg : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes,
    d.D Y + ∑ P ∈ T, err P * Real.log P ≤ ∑ l ∈ s, d.D (y l) + s.card * (2 * C * (ρ : ℝ) ^ 2)
  red : ∀ (P : Nat.Primes) {W : Type} [AddCommMonoid W] (f : W → (A.res P).M.F) (a : ι → W), f 0 = 0 →
    (∀ u v, f (u + v) = f u ⊞₂ f v) →
    dist (A.restrictValue P Y) (f (∑ l ∈ s, a l)) ≤ ∑ l ∈ s, dist (A.restrictValue P (y l)) (f (a l)) + s.card * √(8 * ρ * err P)

theorem exists_sum_certificate {C : ℝ} (hA : d.DegreeEstimates C) {r ρ : ℕ} (hρ : 1 ≤ ρ) (fin : ∀ l, A.isFiniteBasic (y l))
    (component2 : ∀ l, LocalModels.IsIntegerStep (y l) r) (s : Finset ι) (hs : s.card * r ≤ ρ) :
    ∃ Y err, LocalModels.IsIntegerStep Y (s.card * r) ∧ SumCertificate d y C ρ s Y err := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨0, 0, LocalModels.IsIntegerStep.topPath.of_le2 (Nat.zero_le _), .topPath, by simp [Filtration2.first_moment_eq_zero2], fun _ => le_rfl,
      fun T => by simp [d.D_zero], fun P W _ f a f₀ _ => ?_⟩
    have : A.restrictValue P 0 = 0 := by simpa using ArithmeticModel.reduce_smul P 0 (0 : A.M.F)
    simp [this, f₀]
  | cons l s hl ih =>
    rw [Finset.card_cons, add_one_mul] at hs
    obtain ⟨Y, err, hYStep, h⟩ := ih (by omega)
    have hYlStep : LocalModels.IsIntegerStep (y l) ρ := (component2 l).of_le2 (by omega)
    have hIntStepFam : LocalModels.IsIntegerStep Y ρ := hYStep.of_le2 (by omega)
    have col := fun P => ArithmeticModel.map_vector_nonneg P (y l) Y
    refine ⟨y l ⊞₂ Y, fun P => A.mapVector P (y l) Y + err P, ((component2 l).box3 hYStep).of_le2 ?_, (fin l).box h.fin, ?_,
      fun P => add_nonneg (col P) (h.low_digit_sum_nonneg P), fun T => ?_, fun P W _ f a f₀ add => ?_⟩
    · rw [Finset.card_cons, add_one_mul, add_comm]
    · rw [Filtration2.degree_box, h.mean, Finset.sum_cons]
    · have step := height_add_le d hA hρ (fin l) h.fin hYlStep hIntStepFam T
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one]
      linarith [h.height T]
    · have step := (d.reduce_dist_sq_and_inner_le one_pos (fin l) h.fin (grid_bounded_one_iff_integer_step.2 hYlStep) (grid_bounded_one_iff_integer_step.2 hIntStepFam) P).1
      have mono : ∀ {e : ℝ}, e ≤ A.mapVector P (y l) Y + err P → √(8 * ρ * e) ≤ √(8 * ρ * (A.mapVector P (y l) Y + err P)) :=
        fun he => Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left he (by positivity))
      have new := (Real.le_sqrt_of_sq_le step).trans (mono (le_add_of_nonneg_right (h.low_digit_sum_nonneg P)))
      have hCardMulMono := mul_le_mul_of_nonneg_left (mono (le_add_of_nonneg_left (col P))) (Nat.cast_nonneg (α := ℝ) s.card)
      have both := dist_box_eq_of_compatible (A.restrictValue P (y l)) (A.restrictValue P Y) (f (a l)) (f (∑ l ∈ s, a l))
      have hDistTriangle := dist_triangle (A.restrictValue P (y l ⊞₂ Y)) (A.restrictValue P (y l) ⊞₂ A.restrictValue P Y) (f (a l) ⊞₂ f (∑ l ∈ s, a l))
      simp only [Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one, add]
      linarith [h.red P f a f₀ add]

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly
