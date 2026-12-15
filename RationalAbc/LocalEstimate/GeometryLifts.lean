import RationalAbc.LocalEstimate.GeometryModel

/-!
# Length errors under a concrete lift

Each subspace has a one-sided length error in [0, η]. For two subspaces
in the permitted interval, subtract the estimates for their intersection
to bound the change in relative length. The modular identity in each
space bounds the join defect by 2η. For nested subspaces below the ceiling, monotonicity at the base bounds the increase in relative length by η.

The second proof uses that estimate once per binary join and no error at
a meet. It keeps a reserve of 2η at every node. At a join, the two child
reserves pay for both the new error and the parent reserve. The final
bound is 5b/σ per leaf, where b counts the retained Witt coordinates.

The word theorem takes the source's four inputs, including the scale
estimate even though the proof does not use it. The length input is
proved here. The point and weight estimates are separate arguments.
-/

open scoped NNReal BigOperators
noncomputable section
namespace RationalAbcReading.LocalGeometry.PrimeGeometry.Estimates

open LinearSystems LinearSystems.ValuedSpace
open LinearSystems.ValuedLattice
open LinearSystems.Coordinates renaming LatticeExpression → Word
open LinearSystems.Coordinates.GaussianGrid (leafCount)
open LinearSystems.Coordinates.WittCoordinates (Coordinate)

-- Project 11 · P.M45432 · lines 6–36
theorem liftLengthBounds : LiftLengthInput := by
  intro p _ B _ _ j Ω N κ η r X P G τ L S S' hS
  exact RationalAbcReading.LocalEstimate.lift_length_bounds
    subspaceLength subspaceLength length_modular length_modular length_strictMono.monotone
    (X.liftBase P) (X.M P) L.lift η L.mono L.lift_inf L.length S S' hS

-- Project 11 · P.M83716 · lines 11–29
section LatticeDistance
variable {L : Type} [CompleteValuedLattice L]

private theorem distance_sup_le (a a' b b' : L) :
    latticeDistance (a ⊔ b) (a' ⊔ b') ≤ latticeDistance a a' + latticeDistance b b' := by
  have h := distance_sup_right b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [distance_triangle (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), distance_sup_right a a' b]

private theorem distance_inf_le (a a' b b' : L) :
    latticeDistance (a ⊓ b) (a' ⊓ b') ≤ latticeDistance a a' + latticeDistance b b' := by
  have h := distance_inf_right b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [distance_triangle (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), distance_inf_right a a' b]

private theorem distance_eq_relative_of_le {a b : L} (h : b ≤ a) : latticeDistance a b = ValuedLattice.rel a b := by
  rw [distance_eq_sum, relative_zero h, add_zero]

end LatticeDistance

-- Project 11 · P.M83716 · lines 31–123
theorem liftWordBounds : WordBoundInput := by
  intro _ len weightBounds thresholdBounds p _ ι _ _ dep n a e σ S K hK
  obtain ⟨hK0, hUpper, -⟩ := weightBounds p ι dep n a e σ S
  have hb : (1 : ℝ) ≤ Fintype.card (Coordinate dep) := by exact_mod_cast S.sizes.blocks
  have hσ : 0 < σ := by
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
    have ha : (3 : ℝ) ≤ a := S.sizes.tail.1
    have he : 0 < e := S.sizes.tolerance.1
    refine lt_of_lt_of_le ?_ S.sizes.large
    have : (0 : ℝ) < Fintype.card (Coordinate dep) := by linarith
    have : (0 : ℝ) < n := by linarith
    have : (0 : ℝ) < a := by linarith
    positivity
  set P := boxParameters (Fintype.card (Coordinate dep)) n a e σ
  set b : ℝ := (Fintype.card (Coordinate dep) : ℝ)
  set η : ℝ := 1 / (4 * σ)
  set e₀ : ℝ := (18 / 5 * b + 3 / 4) / σ
  have hη : 0 ≤ η := by positivity
  have he₀ : 0 ≤ e₀ := by positivity
  have hJoin : ∀ U V, S.X.boundarySpace P ≤ U → S.X.boundarySpace P ≤ V → U ≤ S.X.M P → V ≤ S.X.M P →
      ValuedLattice.rel (S.Z.L.lift (U ⊔ V)) (S.Z.L.lift U ⊔ S.Z.L.lift V) ≤ 2 * η :=
    fun U V hx hy hxUpper hyUpper =>
    ((len p (Coordinate dep) _ S.Ω S.Z.N _ η _ S.X.toGaussianModel P S.Z.G (coordinateWeight p) S.Z.L U V hxUpper).1
      (hK0.trans hx) (hK0.trans hy) hyUpper).2
  -- The error budget counts leaves, so the two child budgets add exactly.
  have key : ∀ x : Word (Constraint ι (ι → ℤ)), x.everyAtom admissible →
      (S.X.boundarySpace P ≤ x.eval (originalAtom S.X.toGaussianModel P) ∧ x.eval (originalAtom S.X.toGaussianModel P) ≤ S.X.M P) ∧
      x.eval S.Z.liftedAtom ≤ S.Z.L.lift (x.eval (originalAtom S.X.toGaussianModel P)) ∧
      latticeDistance (S.Z.L.lift (x.eval (originalAtom S.X.toGaussianModel P))) (x.eval S.Z.liftedAtom) + 2 * η ≤
        (e₀ + 2 * η) * leafCount x := by
    intro x hx
    induction x with
    | atom l =>
      have hl : S.X.boundarySpace P ≤ originalAtom S.X.toGaussianModel P l ∧ originalAtom S.X.toGaussianModel P l ≤ S.X.M P := by
        cases l <;> exact ⟨le_sup_right, sup_le inf_le_left hUpper⟩
      refine ⟨hl, ?_⟩
      cases l with
      | t z T θ =>
        obtain ⟨hle, hrel⟩ := thresholdBounds p ι dep n a e σ S z T θ hx
        refine ⟨hle, ?_⟩
        simp only [Word.eval, leafCount, Nat.cast_one, mul_one]
        rw [distance_eq_relative_of_le hle]
        linarith
      | c ω γ =>
        refine ⟨le_rfl, ?_⟩
        simp only [Word.eval, leafCount, Nat.cast_one, mul_one]
        rw [show S.Z.liftedAtom (.c ω γ) = S.Z.L.lift (originalAtom S.X.toGaussianModel P (.c ω γ)) from rfl,
          distance_eq_relative_of_le le_rfl, relative_zero le_rfl]
        linarith
    | sup x y ihx ihy =>
      obtain ⟨⟨hxLower, hxUpper⟩, hxLift, hxError⟩ := ihx hx.1
      obtain ⟨⟨hyLower, hyUpper⟩, hyLift, hyError⟩ := ihy hx.2
      have hmono : S.Z.L.lift (x.eval (originalAtom S.X.toGaussianModel P)) ⊔
          S.Z.L.lift (y.eval (originalAtom S.X.toGaussianModel P)) ≤
          S.Z.L.lift (x.eval (originalAtom S.X.toGaussianModel P) ⊔ y.eval (originalAtom S.X.toGaussianModel P)) :=
        sup_le (S.Z.L.mono le_sup_left) (S.Z.L.mono le_sup_right)
      refine ⟨⟨hxLower.trans le_sup_left, sup_le hxUpper hyUpper⟩, (sup_le_sup hxLift hyLift).trans hmono, ?_⟩
      have h₁ := hJoin _ _ hxLower hyLower hxUpper hyUpper
      rw [← distance_eq_relative_of_le hmono] at h₁
      have h₂ := distance_sup_le (S.Z.L.lift (x.eval (originalAtom S.X.toGaussianModel P))) (x.eval S.Z.liftedAtom)
        (S.Z.L.lift (y.eval (originalAtom S.X.toGaussianModel P))) (y.eval S.Z.liftedAtom)
      have h₃ := distance_triangle
        (S.Z.L.lift (x.eval (originalAtom S.X.toGaussianModel P) ⊔ y.eval (originalAtom S.X.toGaussianModel P)))
        (S.Z.L.lift (x.eval (originalAtom S.X.toGaussianModel P)) ⊔ S.Z.L.lift (y.eval (originalAtom S.X.toGaussianModel P)))
        (x.eval S.Z.liftedAtom ⊔ y.eval S.Z.liftedAtom)
      simp only [Word.eval, leafCount, Nat.cast_add]
      linarith
    | inf x y ihx ihy =>
      obtain ⟨⟨hxLower, hxUpper⟩, hxLift, hxError⟩ := ihx hx.1
      obtain ⟨⟨hyLower, hyUpper⟩, hyLift, hyError⟩ := ihy hx.2
      have hinf := S.Z.L.lift_inf (x.eval (originalAtom S.X.toGaussianModel P)) (y.eval (originalAtom S.X.toGaussianModel P))
        (hK0.trans hyLower)
      refine ⟨⟨le_inf hxLower hyLower, inf_le_left.trans hxUpper⟩, ?_, ?_⟩
      · simp only [Word.eval]
        rw [hinf]
        exact inf_le_inf hxLift hyLift
      · have h₂ := distance_inf_le (S.Z.L.lift (x.eval (originalAtom S.X.toGaussianModel P))) (x.eval S.Z.liftedAtom)
          (S.Z.L.lift (y.eval (originalAtom S.X.toGaussianModel P))) (y.eval S.Z.liftedAtom)
        simp only [Word.eval, leafCount, Nat.cast_add]
        rw [hinf]
        linarith
  obtain ⟨hmem, hle, hd⟩ := key K hK
  refine ⟨hmem, hle, ?_⟩
  -- Absorb the reserve into the coefficient 5b/σ, using b ≥ 1.
  have hw : (e₀ + 2 * η) * leafCount K ≤ leafCount K * (5 * b / σ) := by
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h : (18 / 5 * b + 3 / 4) / σ + 2 * (1 / (4 * σ)) = (18 / 5 * b + 5 / 4) / σ := by
      field_simp
      ring
    simp only [e₀, η]
    rw [h]
    exact (div_le_div_iff_of_pos_right hσ).2 (by linarith)
  rw [← distance_eq_relative_of_le hle]
  linarith

end RationalAbcReading.LocalGeometry.PrimeGeometry.Estimates
