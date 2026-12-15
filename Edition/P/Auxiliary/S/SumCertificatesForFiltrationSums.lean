/- Reading edition
Bounds heights of sums of bounded integer step filtrations and packages finite sums of
approximations into certificates controlling mean, height plus error terms, and reduction
distances.
-/

module

public import P.Auxiliary.A.AdjustedDegreeDefectEstimates
public import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart3

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly
open MetricCone

variable {A : ArithmeticModel} (d : DegreeTheory A) {y z : A.M.F}

theorem exists_scaled_step_approx (compatibility_of_successive_data : A.isFiniteBasic y) {r : ℝ} (hy : y.SupportedIn r) (t : ℝ≥0) :
    ∃ y', A.isFiniteBasic y' ∧ LocalModels.IsIntegerStep y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ d.D y' ≤ t * d.D y ∧
      dist y' (t • y) ≤ 2 := by
  obtain ⟨θ, hθ, hD⟩ := d.exists_dyadic_approx (compatibility_of_successive_data.smul t) one_pos
  set w := (t • y).discretize 1 θ one_pos
  refine ⟨w.translate2 (-θ), ((compatibility_of_successive_data.smul t).discretize θ one_pos).translate2 _,
    FiltrationApproximation.integer_step_discretize_translate (hy.smul t) hθ, ?_, ?_⟩
  · rw [FiltrationApproximation.defect_translate, ← d.D_smul_translate t 0 y, Filtration2.translate_zero]
    exact hD
  · have hm := FiltrationApproximation.mass_eq_one A
    have e₁ : dist (w.translate2 (-θ)) w ≤ 1 := by
      rw [Filtration2.dist_translate_self hm, abs_neg, abs_of_nonneg hθ.1]
      exact hθ.2.le
    have e₂ : dist w (t • y) ≤ 1 := by
      simpa [hm, dist_comm] using Filtration2.dist_discretize_le (θ := θ) one_pos (t • y)
    linarith [dist_triangle (w.translate2 (-θ)) w (t • y)]

theorem height_add_le {C : ℝ} (hA : d.DegreeEstimates C) {r : ℕ} (hr : 1 ≤ r) (compatibility_of_successive_data : A.isFiniteBasic y)
    (hFixedPair : A.isFiniteBasic z) (hy : LocalModels.IsIntegerStep y r) (hz : LocalModels.IsIntegerStep z r) (T : Finset Nat.Primes) :
    d.D (y ⊞₂ z) + ∑ P ∈ T, A.mapVector P y z * Real.log P ≤
      d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have my := grid_bounded_one_iff_integer_step.2 hy
  have hZMem := grid_bounded_one_iff_integer_step.2 hz
  have box := hA.box y z 1 r one_pos hr' compatibility_of_successive_data hFixedPair my hZMem
  have part := (d.summable_log_mul_map_vector one_pos compatibility_of_successive_data hFixedPair my hZMem).sum_le_tsum T fun P _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (ArithmeticModel.map_vector_nonneg P y z)
  have hLogLeTwoR : Real.log (2 * r / 1) ≤ 2 * r := by
    rw [div_one]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hC := mul_le_mul_of_nonneg_left hLogLeTwoR (mul_nonneg hA.nonneg (by linarith : (0 : ℝ) ≤ r))
  simp only [DegreeTheory.boxDegreeDefect] at box
  simp only [mul_comm (A.mapVector _ y z)]
  linarith

variable {ι : Type} (y : ι → A.M.F)

structure SumCertificate (C : ℝ) (ρ : ℕ) (s : Finset ι) (Y : A.M.F) (err : Nat.Primes → ℝ) : Prop where
  fin : A.isFiniteBasic Y
  mean : Y.mean2 = ∑ l ∈ s, (y l).mean2
  low_digit_sum_nonneg : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes,
    d.D Y + ∑ P ∈ T, err P * Real.log P ≤
      ∑ l ∈ s, d.D (y l) + s.card * (2 * C * (ρ : ℝ) ^ 2)
  red : ∀ (P : Nat.Primes) {W : Type} [AddCommMonoid W] (f : W → (A.res P).M.F) (a : ι → W),
    f 0 = 0 →
    (∀ u v, f (u + v) = f u ⊞₂ f v) →
    dist (A.restrictValue P Y) (f (∑ l ∈ s, a l)) ≤
      ∑ l ∈ s, dist (A.restrictValue P (y l)) (f (a l)) + s.card * √(8 * ρ * err P)

theorem exists_sum_certificate {C : ℝ} (hA : d.DegreeEstimates C) {r ρ : ℕ} (hρ : 1 ≤ ρ)
    (fin : ∀ l, A.isFiniteBasic (y l)) (component2 : ∀ l, LocalModels.IsIntegerStep (y l) r) (s : Finset ι)
    (hs : s.card * r ≤ ρ) :
    ∃ Y err, LocalModels.IsIntegerStep Y (s.card * r) ∧ SumCertificate d y C ρ s Y err := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, by simpa using LocalModels.IsIntegerStep.topPath,
      ⟨ArithmeticModel.isFiniteBasic.topPath, by simp [Filtration2.first_moment_eq_zero2], fun _ => le_rfl, fun T => by simp [d.D_zero], ?_⟩⟩
    intro P W _ f a h0 _
    have h : A.restrictValue P 0 = 0 := Filtration2.map_zero3 _ _ _
    simp [h, h0]
  | @insert l s hl ih =>
    rw [Finset.card_insert_of_notMem hl] at hs ⊢
    have hs' : s.card * r ≤ ρ := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) hs
    obtain ⟨Y, err, hErr, hY⟩ := ih hs'
    have ly : LocalModels.IsIntegerStep (y l) ρ := (component2 l).mono (le_trans (by nlinarith) hs)
    have hYIntegerStep : LocalModels.IsIntegerStep Y ρ := hErr.mono hs'
    refine ⟨y l ⊞₂ Y, fun P => A.mapVector P (y l) Y + err P, ?_,
      ⟨(fin l).box hY.fin, ?_, fun P => add_nonneg (ArithmeticModel.map_vector_nonneg P _ _) (hY.low_digit_sum_nonneg P),
        ?_, ?_⟩⟩
    · simpa [add_mul, add_comm] using (component2 l).box hErr
    · rw [Filtration2.degree_box, hY.mean, Finset.sum_insert hl]
    · intro T
      have k := height_add_le d hA hρ (fin l) hY.fin ly hYIntegerStep T
      have h := hY.height T
      rw [Finset.sum_insert hl, Finset.card_insert_of_notMem hl]
      push_cast
      simp only [add_mul, one_mul, Finset.sum_add_distrib]
      linarith
    · intro P W _ f a h0 hf
      simp only [Finset.sum_insert hl, Finset.card_insert_of_notMem hl]
      rw [hf]
      have c0 := ArithmeticModel.map_vector_nonneg P (y l) Y
      have e0 := hY.low_digit_sum_nonneg P
      have s1 := Real.abs_le_sqrt ((d.reduce_dist_sq_and_inner_le one_pos (fin l) hY.fin (grid_bounded_one_iff_integer_step.2 ly)
        (grid_bounded_one_iff_integer_step.2 hYIntegerStep) P).1.trans
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity) :
            _ ≤ 8 * (ρ : ℝ) * (A.mapVector P (y l) Y + err P)))
      have s2 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) (by positivity) :
        8 * (ρ : ℝ) * err P ≤ 8 * ρ * (A.mapVector P (y l) Y + err P))
      rw [abs_of_nonneg dist_nonneg] at s1
      have := mul_le_mul_of_nonneg_left s2 s.card.cast_nonneg
      push_cast
      linarith [hY.red P f a h0 hf,
        dist_box_eq_of_compatible (A.restrictValue P (y l)) (A.restrictValue P Y) (f (a l)) (f (∑ l ∈ s, a l)),
        dist_triangle (A.restrictValue P (y l ⊞₂ Y)) (A.restrictValue P (y l) ⊞₂ A.restrictValue P Y)
          (f (a l) ⊞₂ f (∑ l ∈ s, a l))]
end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleAssembly
