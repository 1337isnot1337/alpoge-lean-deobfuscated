import RationalAbc.SizeLifts

/-!
# Rounding a level and accumulating its reduction error

Reading edition of Alpöge–Anonymous–Claude, project 11, P.M61577.
The arithmetic data in the size proof hides the filtration operations.
Here we state the specific laws needed of them. Given these laws we
prove the finite sum estimate by adjoining one level at a time. Both
the global height cost and the local square-root bound use the same
nonnegative error at each prime.
-/

open scoped NNReal BigOperators
noncomputable section
namespace RationalAbcReading.Preliminary.Levels

/-- The filtration operations used at unit spacing. No sum estimate is assumed.
The global operation need only be used with a specified parenthesization. -/
structure Geometry (A : ArithmeticData) where
  origin : A.Global
  combine : A.Global → A.Global → A.Global
  localAdd : ∀ P, A.Fibre P → A.Fibre P → A.Fibre P
  localScale : ∀ P, ℝ≥0 → A.Fibre P → A.Fibre P
  mean : A.Global → ℝ
  defect : Nat.Primes → A.Global → A.Global → ℝ
  dist : A.Global → A.Global → ℝ
  bounded : A.Global → ℝ → Prop
  scale : ℝ≥0 → A.Global → A.Global
  roundAt : A.Global → ℝ → A.Global
  shift : A.Global → ℝ → A.Global
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z
  mean_lipschitz : ∀ x y, |mean x - mean y| ≤ dist x y
  mean_scale : ∀ a x, mean (scale a x) = a * mean x
  regular_scale : ∀ a x, A.regular x → A.regular (scale a x)
  bounded_scale : ∀ a x r, bounded x r → bounded (scale a x) (a * r)
  -- P.M45441:39–48, P.M11882:59–69, specialized to rounds of spacing one.
  degree_scale : ∀ a x, A.degree (scale a x) = a * A.degree x
  degree_shift : ∀ x θ, A.degree (shift x θ) = A.degree x
  pick_offset : ∀ x, A.regular x → ∃ θ ∈ Set.Ico (0 : ℝ) 1, A.degree (roundAt x θ) ≤ A.degree x
  regular_round : ∀ x θ, A.regular x → A.regular (shift (roundAt x θ) (-θ))
  steps_round : ∀ x r θ, bounded x r → θ ∈ Set.Ico (0 : ℝ) 1 →
    A.stepBound (shift (roundAt x θ) (-θ)) (⌈r⌉₊ + 1)
  shift_dist : ∀ x θ, dist (shift x θ) x ≤ |θ|
  round_dist : ∀ x θ, dist (roundAt x θ) x ≤ 1
  regular_origin : A.regular origin
  mean_origin : mean origin = 0
  degree_origin : A.degree origin = 0
  origin_steps : A.stepBound origin 0
  steps_mono : ∀ {x r s}, A.stepBound x r → r ≤ s → A.stepBound x s
  regular_combine : ∀ {x y}, A.regular x → A.regular y → A.regular (combine x y)
  steps_combine : ∀ {x y r s}, A.stepBound x r → A.stepBound y s → A.stepBound (combine x y) (r + s)
  mean_combine : ∀ x y, mean (combine x y) = mean x + mean y
  defect_nonneg : ∀ P x y, 0 ≤ defect P x y
  -- P.M69642:71–72, 79–80 and P.M73340:144–147 at δ = 1.
  defect_summable : ∀ {x y r}, A.regular x → A.regular y → A.stepBound x r → A.stepBound y r →
    Summable fun P : Nat.Primes => Real.log P * defect P x y
  height_combine : ∀ {c x y r}, A.heightBound c → 1 ≤ r → A.regular x → A.regular y →
    A.stepBound x r → A.stepBound y r →
    -(c * r * Real.log (2 * r)) ≤ A.degree x + A.degree y - A.degree (combine x y) -
      ∑' P : Nat.Primes, Real.log P * defect P x y
  local_self : ∀ P x, A.distance P x x = 0
  local_nonneg : ∀ P x y, 0 ≤ A.distance P x y
  local_triangle : ∀ P x y z, A.distance P x z ≤ A.distance P x y + A.distance P y z
  local_scale_dist : ∀ P a x y, A.distance P (localScale P a x) (localScale P a y) = a * A.distance P x y
  local_add_dist : ∀ P x y z w, A.distance P (localAdd P x y) (localAdd P z w) ≤
    A.distance P x z + A.distance P y w
  reduce_dist : ∀ P x y, A.distance P (A.reduce P x) (A.reduce P y) ≤ dist x y
  reduce_scale : ∀ P a x, A.reduce P (scale a x) = localScale P a (A.reduce P x)
  -- The quadratic defect in P.M61577:78 is applied at the common radius.
  reduce_defect : ∀ {x y r}, A.regular x → A.regular y → A.stepBound x r → A.stepBound y r →
    ∀ P, A.distance P (A.reduce P (combine x y)) (localAdd P (A.reduce P x) (A.reduce P y)) ^ 2 ≤
      8 * r * defect P x y

variable {A : ArithmeticData} (G : Geometry A)

-- P.M61577:16–27. A good offset keeps the degree from increasing.
theorem round_level {x : A.Global} (hx : A.regular x) {r : ℝ} (hr : G.bounded x r) (a : ℝ≥0) :
    ∃ y, A.regular y ∧ A.stepBound y (⌈(a : ℝ) * r⌉₊ + 1) ∧
      A.degree y ≤ a * A.degree x ∧ G.dist y (G.scale a x) ≤ 2 := by
  have hs := G.regular_scale a x hx
  obtain ⟨θ, hθ, hD⟩ := G.pick_offset _ hs
  refine ⟨G.shift (G.roundAt (G.scale a x) θ) (-θ), G.regular_round _ _ hs,
    G.steps_round _ _ _ (G.bounded_scale _ _ _ hr) hθ, ?_, ?_⟩
  · rw [G.degree_shift, ← G.degree_scale]
    exact hD
  · have shift := G.shift_dist (G.roundAt (G.scale a x) θ) (-θ)
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    exact (G.triangle _ (G.roundAt (G.scale a x) θ) _).trans
      ((add_le_add shift (G.round_dist _ _)).trans (by linarith [hθ.2]))

-- P.M61577:29–42. Restrict the absolutely summable cost to any finite test set.
theorem binary_height {c : ℝ} (hc : A.heightBound c) {r : ℕ} (hr : 1 ≤ r)
    {x y : A.Global} (hx : A.regular x) (hy : A.regular y)
    (bx : A.stepBound x r) (by' : A.stepBound y r) (T : Finset Nat.Primes) :
    A.degree (G.combine x y) + ∑ P ∈ T, G.defect P x y * Real.log P ≤
      A.degree x + A.degree y + 2 * c * (r : ℝ) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have cost := G.height_combine hc hr hx hy bx by'
  have part := (G.defect_summable hx hy bx by').sum_le_tsum T fun P _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (G.defect_nonneg P x y)
  have hlog : Real.log (2 * r) ≤ 2 * r :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hlog
    (mul_nonneg (A.height_nonneg hc) (Nat.cast_nonneg (α := ℝ) r))
  simp only [mul_comm (G.defect _ x y)]
  linarith

variable {ι : Type} (x : ι → A.Global)

-- P.M61577:46–54. The test map f is additive with respect to the local
-- operation. In particular we do not assume additivity of reduction.
structure SumBound (c : ℝ) (ρ : ℕ) (s : Finset ι) (y : A.Global) (err : Nat.Primes → ℝ) : Prop where
  regular : A.regular y
  mean : G.mean y = ∑ l ∈ s, G.mean (x l)
  nonneg : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes,
    A.degree y + ∑ P ∈ T, err P * Real.log P ≤ ∑ l ∈ s, A.degree (x l) + s.card * (2 * c * (ρ : ℝ) ^ 2)
  red : ∀ (P : Nat.Primes) {W : Type} [AddCommMonoid W] (f : W → A.Fibre P) (a : ι → W),
    f 0 = A.reduce P G.origin → (∀ u v, f (u + v) = G.localAdd P (f u) (f v)) →
    A.distance P (A.reduce P y) (f (∑ l ∈ s, a l)) ≤
      ∑ l ∈ s, A.distance P (A.reduce P (x l)) (f (a l)) + s.card * √(8 * ρ * err P)

-- P.M61577:56–86. Enlarge the radius for the local defect, while keeping
-- the sharper accumulated step count for the next induction step.
theorem add_levels {c : ℝ} (hc : A.heightBound c) {r ρ : ℕ} (hρ : 1 ≤ ρ)
    (fin : ∀ l, A.regular (x l)) (bounded : ∀ l, A.stepBound (x l) r)
    (s : Finset ι) (hs : s.card * r ≤ ρ) :
    ∃ y err, A.stepBound y (s.card * r) ∧ SumBound G x c ρ s y err := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨G.origin, 0, G.steps_mono G.origin_steps (Nat.zero_le _), G.regular_origin, ?_,
      fun _ => le_rfl, fun T => ?_, fun P W _ f a f₀ _ => ?_⟩
    · simp [G.mean_origin]
    · simp [G.degree_origin]
    · simp [f₀, G.local_self]
  | cons l s hl ih =>
    rw [Finset.card_cons, add_one_mul] at hs
    obtain ⟨y, err, by', h⟩ := ih (by omega)
    have bx : A.stepBound (x l) ρ := G.steps_mono (bounded l) (by omega)
    have byρ : A.stepBound y ρ := G.steps_mono by' (by omega)
    have col := fun P => G.defect_nonneg P (x l) y
    refine ⟨G.combine (x l) y, fun P => G.defect P (x l) y + err P,
      G.steps_mono (G.steps_combine (bounded l) by') ?_, G.regular_combine (fin l) h.regular, ?_,
      fun P => add_nonneg (col P) (h.nonneg P), fun T => ?_, fun P W _ f a f₀ add => ?_⟩
    · rw [Finset.card_cons, add_one_mul, add_comm]
    · rw [G.mean_combine, h.mean, Finset.sum_cons]
    · have step := binary_height G hc hρ (fin l) h.regular bx byρ T
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one]
      linarith [h.height T]
    · have step := G.reduce_defect (fin l) h.regular bx byρ P
      have mono : ∀ {e : ℝ}, e ≤ G.defect P (x l) y + err P →
          √(8 * ρ * e) ≤ √(8 * ρ * (G.defect P (x l) y + err P)) :=
        fun he => Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left he (by positivity))
      have new := (Real.le_sqrt_of_sq_le step).trans (mono (le_add_of_nonneg_right (h.nonneg P)))
      have old := mul_le_mul_of_nonneg_left (mono (le_add_of_nonneg_left (col P))) (Nat.cast_nonneg (α := ℝ) s.card)
      have both := G.local_add_dist P (A.reduce P (x l)) (A.reduce P y) (f (a l)) (f (∑ l ∈ s, a l))
      have tri := G.local_triangle P (A.reduce P (G.combine (x l) y))
        (G.localAdd P (A.reduce P (x l)) (A.reduce P y)) (G.localAdd P (f (a l)) (f (∑ l ∈ s, a l)))
      simp only [Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one, add]
      linarith [h.red P f a f₀ add]

end RationalAbcReading.Preliminary.Levels
