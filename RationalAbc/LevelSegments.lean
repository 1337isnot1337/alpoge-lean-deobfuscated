import RationalAbc.ProjectiveRows

/-!
# Getting the projective pair formula from one level

The varying-parameter interpolation estimates at a single level control
a segment between successive operators on the first row. At parameter
one this segment reaches its upper endpoint. The second row remains at
the lower endpoint. This is exactly the pair of successive unit spikes.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open Function RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange

section Segment

variable {Ω X : Type} [MetricSpace X] [MetricCone X] [HadamardSpace X] {p n : ℕ}

-- Project 11 · P.M26719 · line 16
def segment (x y : LevelOperator Ω X p n) (α : ℝ≥0) : LevelOperator Ω X p n :=
  fun E => (1 - α) • x E ⊞₂ α • y E

-- Project 11 · P.M16159 · lines 20–21
def linePair (x y : LevelOperator Ω X p n) (E₁ E₂ : Ω → ZMod (p ^ n))
    (s : OnePoint (ZMod p)) : X :=
  x (firstRow E₁ E₂ s) ⊞₂ y (secondRow E₁ E₂ s)

-- Project 11 · P.M99009 · line 89
theorem segment_one (x y : LevelOperator Ω X p n) : segment x y 1 = y := by
  funext E
  rw [segment, tsub_self, MetricCone.zero_smul', one_smul, zero_box]

end Segment

namespace ProjectiveInterpolation

variable {A : ArithmeticData} {P : Nat.Primes} [Fact (P : ℕ).Prime] {G : Geometry A P}
  [MetricSpace (A.Fibre P)] [MetricCone (A.Fibre P)] [HadamardSpace (A.Fibre P)]
  {Y : Type} [MetricSpace Y] [MetricCone Y]
  (J : ProjectiveInterpolation (AlgebraicClosure (ZMod (P : ℕ))) (A.Fibre P) Y)
  {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

-- Project 11 · P.M13756 · lines 23–25
def atPrimeField (C : Finset (OnePoint (ZMod (P : ℕ)))) (z : OnePoint (ZMod (P : ℕ)) → A.Fibre P)
    (s : OnePoint (ZMod (P : ℕ))) : A.Fibre P :=
  J.interpolate (C.map (projectiveEmbedding P)) (fun v => z (invFun (projectiveEmbedding P) v))
    (projectiveEmbedding P s)

-- Project 11 · P.M26719 · lines 68–77
/-- The first two conclusions of the per-level interpolation law, for
the full range of segment parameters. Below we assume these laws for
U's unit values. The third, error-bound conjunct is unused. -/
def SegmentEstimates (η l : ℝ) (T : ℕ → LevelOperator A.Ω (A.Fibre P) P n) : Prop :=
  ∀ j < n, ∀ α : ℝ≥0, α ≤ 1 → ∀ (C : Finset (OnePoint (ZMod (P : ℕ))))
    (E₁ E₂ : A.Ω → ZMod ((P : ℕ) ^ n)) (s : OnePoint (ZMod (P : ℕ))),
    A.uniform (fun ω => (E₁ ω, E₂ ω)) → 2 * Real.exp (logRatio η) ≤ C.card * (α : ℝ) →
    let c : ℝ≥0 := (levelLo η l).toNNReal
    let x := fun v => c • linePair (segment (T j) (T (j + 1)) α) (T j) E₁ E₂ v
    coneNorm (J.atPrimeField C x s) ^ 2 =
      C.card ^ 2 * coneNorm (x s) ^ 2 - 2 * C.card * α * levelLo η l * (levelHi η l - levelLo η l) +
      (levelHi η l ^ 2 - levelLo η l ^ 2) ∧
    dist (J.atPrimeField C x s) ((C.card : ℝ≥0) • x s) ^ 2 = levelHi η l ^ 2 - levelLo η l ^ 2

variable (U : LevelSystem G n η Λ) (cone : ConeOperations G) (add_eq : ∀ x y, G.add x y = x ⊞₂ y)
  (h : ResidueSampling.fromArithmetic A = ResidueSampling.Coordinates.experiment)

-- Project 11 · P.M99009 · lines 82–100
include cone add_eq h in
theorem pair_identity_of_segments (hη : 0 < η) (hη' : η < 1 / 4) (hl : ∀ l ∈ Λ, 0 < l)
    (laws : ∀ l : Λ, J.SegmentEstimates η l (U.unitValue l)) : J.ProjectivePairIdentity U := by
  intro l j E₁ E₂ N s hE hN
  have threshold : 2 * Real.exp (logRatio η) ≤ N.card * ((1 : ℝ≥0) : ℝ) := by
    have card : (3 : ℝ) ≤ N.card := by exact_mod_cast hN
    rw [NNReal.coe_one]
    linarith [exp_logRatio_le hη hη']
  have estimates := laws l j j.2 1 le_rfl N E₁ E₂ s hE threshold
  have eq (v : OnePoint (ZMod (P : ℕ))) :
      linePair (U.unitValue l (j + 1)) (U.unitValue l j) E₁ E₂ v =
        shiftedPairCombination U l j E₁ E₂ v :=
    (U.split_pair h add_eq l j hE v).symm
  simp only [segment_one, eq, coneNorm_smul, mul_pow, U.pair_norm_sq h cone l j hE,
    levelLo_coe hη' hl, NNReal.coe_one, mul_one, ← mul_smul] at estimates
  simp only [cone.scale_eq, cone.norm_eq, cone.distance_eq]
  exact ⟨estimates.1.trans (by ring), estimates.2⟩

/-- A sufficient per-level hypothesis for one elementary exchange. -/
theorem single_exchange_of_segments (hη : 0 < η) (hη' : η < 1 / 4) (hl : ∀ l ∈ Λ, 0 < l)
    (laws : ∀ l : Λ, J.SegmentEstimates η l (U.unitValue l)) :
    SingleExchange (J.restrictToResidues cone add_eq (Selection.localComposition_of_coordinates h)) U :=
  J.single_exchange cone add_eq U h (J.pair_identity_of_segments U cone add_eq h hη hη' hl laws)

end ProjectiveInterpolation

end RationalAbcReading.Preliminary.Exchange
