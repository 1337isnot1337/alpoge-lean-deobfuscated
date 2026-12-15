import RationalAbc.ProfilePlane

/-!
# Identifying the operators of an external level family

The archive identifies the supplied operators with unit spikes only on
uniform inputs and only at positive indices. Uniformity of the two
transformed rows supplies the first condition. At index zero the spike
vanishes, and homogeneity gives zero in the fibre. This transfers the
segment estimates to single exchange, given a compatible external family.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open RationalAbcReading.Lifts RationalAbcReading.Lifts.MetricCone
noncomputable section

namespace RationalAbcReading.Preliminary.Exchange

open ResidueSampling

variable {A : ArithmeticData} {P : Nat.Primes} {n : ℕ} {η : ℝ} {Λ : Finset ℝ} {G : Geometry A P}
  [MetricSpace (A.Fibre P)] [MetricCone (A.Fibre P)] [HadamardSpace (A.Fibre P)]
  (U : LevelSystem G n η Λ) (h : fromArithmetic A = Coordinates.experiment) (cone : ConeOperations G)

-- Project 11 · P.M99009 · lines 61–65
include h in
private theorem uniform_rows {R : Type} [CommRing R] [Fintype R] {p : ℕ}
    {E₁ E₂ : A.Ω → R} (hE : A.uniform fun ω => (E₁ ω, E₂ ω)) (s : OnePoint (ZMod p)) :
    A.uniform (firstRow E₁ E₂ s) ∧ A.uniform (secondRow E₁ E₂ s) := by
  have project : ∀ {E : (fromArithmetic A).Ω → Fin 2 → R}, (fromArithmetic A).uniform E →
      ∀ i, (fromArithmetic A).uniform fun ω => E ω i := by
    rw [h]
    intro E hu i
    exact Coordinates.laws.uniform_addHom hu (Pi.evalAddMonoidHom (fun _ : Fin 2 => R) i)
      fun r => ⟨fun _ => r, rfl⟩
  have hu := uniform_projective_rows h hE s
  exact ⟨project hu 0, project hu 1⟩

namespace LevelSystem

-- Project 11 · P.M26719 · line 23
-- Project 11 · P.M99009 · lines 104–106
/-- Exactly the base condition and the singleton agreement needed from
the externally given operators. No agreement on nonuniform rows is used. -/
def Represents (l : Λ) (T : ℕ → LevelOperator A.Ω (A.Fibre P) P n) : Prop :=
  (∀ E, T 0 E = 0) ∧ ∀ (j : Fin n) E, A.uniform E →
    U.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = T (j + 1) E

-- Project 11 · P.M99009 · lines 73–76
-- The archive uses P.M68587 line 182. For a uniform input the same
-- conclusion follows by scaling all the weights by zero.
include h cone in
omit [HadamardSpace (A.Fibre P)] in
theorem unitValue_zero (l : Λ) {E : A.Ω → ZMod ((P : ℕ) ^ n)} (hE : A.uniform E) :
    U.unitValue l 0 E = 0 := by
  have singleton : ∀ {R : Type} [Fintype R] {F : (fromArithmetic A).Ω → R},
      (fromArithmetic A).uniform F → (fromArithmetic A).uniform (fun ω (_ : Unit) => F ω) := by
    rw [h]
    intro R _ F hu
    let e : R ≃ (Unit → R) := ⟨fun r _ => r, fun f => f (), fun _ => rfl, fun f => by
      funext u
      cases u
      rfl⟩
    exact Coordinates.Uniform.equiv hu e
  have scaled := U.smul (fun _ : Unit => E) 0 0 (singleton hE)
  rw [_root_.smul_zero, cone.scale_eq, MetricCone.zero_smul'] at scaled
  have gen : (generator () l 0 : Unit × Λ × Fin n → ℝ≥0) = 0 := by
    funext q
    simp [generator, spike]
  rw [unitValue, gen, scaled]

include h cone in
omit [HadamardSpace (A.Fibre P)] in
theorem unitValue_eq {l : Λ} {T : ℕ → LevelOperator A.Ω (A.Fibre P) P n}
    (rep : U.Represents l T) {m : ℕ} (hm : m ≤ n)
    {E : A.Ω → ZMod ((P : ℕ) ^ n)} (hE : A.uniform E) : U.unitValue l m E = T m E := by
  cases m with
  | zero => rw [U.unitValue_zero h cone l hE, rep.1]
  | succ j =>
    let i : Fin n := ⟨j, hm⟩
    exact (U.unitValue_succ l i E).trans (rep.2 i E hE)

-- Project 11 · P.M99009 · lines 57–79
include h cone in
theorem split_pair_external (add_eq : ∀ x y, G.add x y = x ⊞₂ y) {l : Λ}
    {T : ℕ → LevelOperator A.Ω (A.Fibre P) P n} (rep : U.Represents l T)
    (j : Fin n) {E₁ E₂ : A.Ω → ZMod ((P : ℕ) ^ n)}
    (hE : A.uniform fun ω => (E₁ ω, E₂ ω)) (s : OnePoint (ZMod (P : ℕ))) :
    shiftedPairCombination U l j E₁ E₂ s = linePair (T (j + 1)) (T j) E₁ E₂ s := by
  obtain ⟨h₁, h₂⟩ := uniform_rows h hE s
  rw [U.split_pair h add_eq l j hE, U.unitValue_eq h cone rep (Nat.succ_le_of_lt j.2) h₁,
    U.unitValue_eq h cone rep j.2.le h₂, linePair]

end LevelSystem

namespace ProjectiveInterpolation

variable [Fact (P : ℕ).Prime] {Y : Type} [MetricSpace Y] [MetricCone Y]
  (J : ProjectiveInterpolation (AlgebraicClosure (ZMod (P : ℕ))) (A.Fibre P) Y)

include h cone in
theorem segment_estimates_of_represents {l : Λ} {T : ℕ → LevelOperator A.Ω (A.Fibre P) P n}
    (rep : U.Represents l T) (laws : J.SegmentEstimates η l T) :
    J.SegmentEstimates η l (U.unitValue l) := by
  intro j hj α hα C E₁ E₂ s hE hk
  have eq : linePair (segment (U.unitValue l j) (U.unitValue l (j + 1)) α) (U.unitValue l j) E₁ E₂ =
      linePair (segment (T j) (T (j + 1)) α) (T j) E₁ E₂ := by
    funext v
    obtain ⟨h₁, h₂⟩ := uniform_rows h hE v
    rw [linePair, segment, U.unitValue_eq h cone rep hj.le h₁,
      U.unitValue_eq h cone rep (Nat.succ_le_of_lt hj) h₁, U.unitValue_eq h cone rep hj.le h₂]
    rfl
  simpa only [eq] using laws j hj α hα C E₁ E₂ s hE hk

/-- For each level, supply a family with its zero value, singleton
agreement and the geometric decomposition. The moment and segment
calculations then give one elementary exchange. -/
theorem single_exchange_of_profile_geometry (add_eq : ∀ x y, G.add x y = x ⊞₂ y)
    (hη : 0 < η) (hη' : η < 1 / 4) (hl : ∀ l ∈ Λ, 0 < l)
    (hw : ∀ l ∈ Λ, levelInterval η l ⊆ Set.Ico 1 ((P : ℕ) : ℝ))
    (model : ∀ l : Λ, ∃ T, U.Represents l T ∧ J.SegmentGeometry η l T) :
    SingleExchange (J.restrictToResidues cone add_eq (Selection.localComposition_of_coordinates h)) U := by
  apply J.single_exchange_of_segments U cone add_eq h hη hη' hl
  intro l
  obtain ⟨T, rep, geometry⟩ := model l
  exact J.segment_estimates_of_represents U h cone rep
    (J.segment_estimates_of_geometry T hη hη' (hl l l.2) (hw l l.2) geometry)

end ProjectiveInterpolation

end RationalAbcReading.Preliminary.Exchange
