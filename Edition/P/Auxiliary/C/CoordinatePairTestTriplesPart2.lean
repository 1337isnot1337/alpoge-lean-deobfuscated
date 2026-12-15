/- Reading edition
Defines triples of filtrations built from two coordinates modulo q and their sum, together
with a pair point. Computes their norms and pairings in terms of l² log q, and bounds
rounding and interpolation errors.
-/

module

public import P.Auxiliary.G.GluedFiberChartPropertiesPart2
public import P.Auxiliary.F.FourPointTripleNormInequality
public import P.Analytic.N.NineModuleAggregateImport
public import P.Auxiliary.S.StandardThreePointsAndReductionPart2
import P.Auxiliary.T.TripleFiltrationShiftedStepsPart2
import P.Auxiliary.G.GeneratedSubobjectsAndReduction

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone

def natCoordinate (q l : ℕ) : SampleDomain → ℕ := fun ω => ω (PrimeCoordinates.digitIndex q l)
def coordinateSumTriple {K : Type} [Field K] (W : EquivariantModel K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : Fin 3 → W.M.F :=
  ![component2 W l (natCoordinate q l₁), component2 W l fun ω => (natCoordinate q l₁ ω + natCoordinate q l₂ ω) % q, component2 W l (natCoordinate q l₂)]
def scaledPairFiltration {K : Type} [Field K] (W : EquivariantModel K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : W.M.F :=
  component2 W (3 / 2 * l) (PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂))

def modularSumTriple (q l₁ l₂ : ℕ) : Fin 3 → SampleDomain → ℕ := ![natCoordinate q l₁, fun ω => (natCoordinate q l₁ ω + natCoordinate q l₂ ω) % q, natCoordinate q l₂]
def coordinatePairSupport (q l₁ l₂ : ℕ) : Finset CoordSlot := {PrimeCoordinates.digitIndex q l₁, PrimeCoordinates.digitIndex q l₂}
section EncodesPermutation
variable {q l₁ l₂ : ℕ} {l : ℝ≥0}
theorem triple_eq_shiftedStep {K : Type} [Field K] (W : EquivariantModel K) (v : Fin 3) :
    coordinateSumTriple W l q l₁ l₂ v = component2 W l (modularSumTriple q l₁ l₂ v) := by
  fin_cases v <;> rfl
theorem pair_dependsOn_support : DependsOn (PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂)) (coordinatePairSupport q l₁ l₂ : Set CoordSlot) :=
  fun _ _ h => by
    simp [coordinatePairSupport] at h
    simp [PrimeCoordinates.pair2, natCoordinate, h]
theorem triple_dependsOn_support (v : Fin 3) : DependsOn (modularSumTriple q l₁ l₂ v) (coordinatePairSupport q l₁ l₂ : Set CoordSlot) :=
  fun _ _ h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (pair_dependsOn_support h)
    fin_cases v <;> simp [modularSumTriple, h₁, h₂]
theorem reduce_triple_filtration {A : ArithmeticModel} (P : Nat.Primes) (v : Fin 3) :
    A.restrictValue P (coordinateSumTriple A.toEquivariantModel l q l₁ l₂ v) = coordinateSumTriple (A.res P) l q l₁ l₂ v := by
  simp only [triple_eq_shiftedStep]
  exact reduceFiltration_rvFiltration P ⟨_, triple_dependsOn_support v⟩
theorem reduce_scaledPairFiltration {A : ArithmeticModel} (P : Nat.Primes) :
    A.restrictValue P (scaledPairFiltration A.toEquivariantModel l q l₁ l₂) = scaledPairFiltration (A.res P) l q l₁ l₂ :=
  reduceFiltration_rvFiltration P ⟨_, pair_dependsOn_support⟩
private theorem natCoordinate_eq_val (hq : 2 ≤ q) (a : ℕ) : natCoordinate q a = fun ω => (PrimeCoordinates.coord2 q a ω).val := by
  funext ω
  simp only [natCoordinate, PrimeCoordinates.coord2, ZMod.val_natCast]
  exact (Nat.mod_eq_of_lt ((ω _).2.trans_eq (Nat.sub_add_cancel hq))).symm
private theorem nondegenerate_coord_pair [NeZero q] (hq : 2 ≤ q) (h : l₁ ≠ l₂) :
    Uniform2 (PrimeCoordinates.pair2 (PrimeCoordinates.coord2 q l₁) (PrimeCoordinates.coord2 q l₂)) :=
  HenselLift.nondegenerate_surjective_add_map (PrimeCoordinates.nondegenerate_coord_family hq ⟨![l₁, l₂], fun a b e => by
    fin_cases a <;> fin_cases b <;> simp_all⟩) (fun w => (w 0, w 1)) (fun _ _ => rfl)
    fun c => ⟨![c.1, c.2], rfl⟩
private theorem nondegenerate_and_determined_by_pair [NeZero q] {U V : SampleDomain → ZMod q} (h : Uniform2 (PrimeCoordinates.pair2 U V))
    (v : Fin 3) :
    Uniform2 (![U, U + V, V] v) ∧ PrimeCoordinates.determinedBy (![U, U + V, V] v) (PrimeCoordinates.pair2 U V) := by
  refine ⟨?_, fun a b e => ?_⟩
  · obtain ⟨hU, hV, -⟩ := PrimeCoordinates.nondegenerate_pair_iff.1 h
    fin_cases v
    exacts [hU, HenselLift.nondegenerate_pair_add_left h, hV]
  · fin_cases v <;> simp_all
variable {K : Type} [Field K] (W : EquivariantModel K)
private theorem shiftedStep_comp_injective {Γ Δ : Type} (Z : SampleDomain → Γ) {f : Γ → Δ} (hf : Function.Injective f) :
    component2 W l (fun ω => f (Z ω)) = component2 W l Z :=
  congrArg (fun s => l • W.F (PartitionPath.F s)) (Setoid.ext fun _ _ => ⟨fun e => hf e, congrArg f⟩)
private theorem map_sum_triple_apply {U V : SampleDomain → ZMod q} (v : Fin 3) :
    ![component2 W l U, component2 W l (U + V), component2 W l V] v = component2 W l (![U, U + V, V] v) := by
  fin_cases v <;> rfl
private theorem triple_eq_zmod_steps [NeZero q] (hq : 2 ≤ q) : coordinateSumTriple W l q l₁ l₂ =
    ![component2 W l (PrimeCoordinates.coord2 q l₁), component2 W l (PrimeCoordinates.coord2 q l₁ + PrimeCoordinates.coord2 q l₂),
      component2 W l (PrimeCoordinates.coord2 q l₂)] := by
  funext v
  fin_cases v <;>
  · refine (congrArg (component2 W l) ?_).trans (shiftedStep_comp_injective W _ (ZMod.val_injective q))
    funext ω
    simp [natCoordinate_eq_val hq, ZMod.val_add]
private theorem scaledPairFiltration_eq_zmod_step [NeZero q] (hq : 2 ≤ q) :
    scaledPairFiltration W l q l₁ l₂ =
      component2 W (3 / 2 * l) (PrimeCoordinates.pair2 (PrimeCoordinates.coord2 q l₁) (PrimeCoordinates.coord2 q l₂)) := by
  refine Eq.trans ?_ (shiftedStep_comp_injective W _ ((ZMod.val_injective q).prodMap (ZMod.val_injective q)))
  rw [scaledPairFiltration, natCoordinate_eq_val hq, natCoordinate_eq_val hq]
  rfl
end EncodesPermutation

theorem triple_pair_norms_and_gram {K : Type} [Field K] (W : EquivariantModel K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 2 ≤ q)
    (h : l₁ ≠ l₂) :
    MetricCone.norm2 (scaledPairFiltration W l q l₁ l₂) ^ 2 = 9 / 2 * (l ^ 2 * Real.log q) ∧
    ∀ v, MetricCone.norm2 (coordinateSumTriple W l q l₁ l₂ v) ^ 2 = l ^ 2 * Real.log q ∧
      MetricCone.pairing2 (coordinateSumTriple W l q l₁ l₂ v) (scaledPairFiltration W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := by
  haveI : NeZero q := ⟨by omega⟩
  have h2 := nondegenerate_coord_pair hq h
  rw [scaledPairFiltration_eq_zmod_step W hq, triple_eq_zmod_steps W hq]
  refine ⟨?_, fun v => ?_⟩
  · rw [norm_sq_rvFiltration W _ h2.1, h2.H, Fintype.card_prod, ZMod.card, ← sq, Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  obtain ⟨u, f⟩ := nondegenerate_and_determined_by_pair h2 v
  rw [map_sum_triple_apply, norm_sq_rvFiltration W _ u.1, MetricCone.inner_comm, gram_rvFiltration_of_factors W _ _ h2.1 f, u.H, ZMod.card]
  exact ⟨rfl, by push_cast; ring⟩
theorem dist_approx_triple_le {K : Type} [Field K] (W : EquivariantModel K) {l : ℝ≥0} {q l₁ l₂ ρ : ℕ} (hq : 2 ≤ q)
    (h : l₁ ≠ l₂) (hρ : 0 < ρ) (v : Fin 3) :
    dist (adjustFiltration ρ (coordinateSumTriple W l q l₁ l₂ v)) (coordinateSumTriple W l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ := by
  haveI : NeZero q := ⟨by omega⟩
  have u := (nondegenerate_and_determined_by_pair (nondegenerate_coord_pair hq h) v).1
  rw [triple_eq_zmod_steps W hq, map_sum_triple_apply, dist_comm]
  simpa [u.H] using dist_rvFiltration_discretize_le W l u.1 hρ
theorem triple_norm_sq_le_of_odd {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2]
    (W : EquivariantModel K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (s : OnePoint K) :
    MetricCone.norm2 (perfectFieldFiltration 2 (zeroOneInfinity K) (coordinateSumTriple W l q l₁ l₂) s) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  haveI : NeZero q := ⟨by omega⟩
  rw [triple_eq_zmod_steps W (by omega), HenselLift.norm_eval_eq_norm_triple 2 W.mass]
  exact HenselLift.triple_norm_sq_le_nine_halves W l (by omega) ho (nondegenerate_coord_pair (by omega) h)
theorem approx_triple_norm_le_of_odd {A : ArithmeticModel} {d : DegreeTheory A} {C} (hA : d.DegreeEstimates C) (l : ℝ≥0) {q l₁ l₂ ρ : ℕ}
    (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) :
    MetricCone.norm2 (genericFiberOrZero A.mass (zeroOneInfinity ℚ) (fun v => adjustFiltration ρ (coordinateSumTriple A.toEquivariantModel l q l₁ l₂ v)) (0, 1)) ≤
      √(9 / 2 * (l ^ 2 * Real.log q)) + 3 * (2 + 2 * (l ^ 2 * Real.log q) / ρ) := by
  refine (norm_gluedFiber_le_charP hA (fun v => by simp only [triple_eq_shiftedStep]; exact isFiniteBasic_discretize_rvFiltration hA ⟨_, triple_dependsOn_support v⟩)
    (fun v => isIntegerStep_discretize ρ _) ⟨2, Nat.prime_two⟩).trans
    ((dist_triangle _ (perfectFieldFiltration 2 (zeroOneInfinity _) (coordinateSumTriple (A.res ⟨2, Nat.prime_two⟩) l q l₁ l₂) (.some 0)) 0).trans ?_)
  rw [add_comm]
  refine add_le_add ((le_abs_self _).trans (Real.abs_le_sqrt (triple_norm_sq_le_of_odd _ l hq ho h _)))
    ((dist_and_norm_charPGlued_le (A.res ⟨2, Nat.prime_two⟩).mass 2 standardThreePoints_injective _ _ _).1.trans
      ((Finset.sum_le_sum fun v _ => (congrArg (dist · _) ((reduceFiltration_discretize _ _).trans
        (congrArg (adjustFiltration ρ) (reduce_triple_filtration _ v)))).trans_le (dist_approx_triple_le _ (by omega) h hρ v)).trans_eq ?_))
  simp
  ring
end AuxiliaryTheory.EffectiveMixedShimuraModelForm
