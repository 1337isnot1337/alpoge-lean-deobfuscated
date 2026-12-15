/- Reading edition
Constructs filtrations from two coordinates and their modular sum, computes norms and Gram
pairings, and bounds the associated approximated generic fiber for odd moduli.
-/

module

public import P.AuxiliaryBounds.G.GenericFiberInterpolationProperties
public import P.Auxiliary.F.FourPointTripleNormInequality
public import P.Analytic.N.NineModuleAggregateImport
public import P.AuxiliaryBounds.S.StandardThreeMatricesAndLocalRules
import P.AuxiliaryBounds.T.TripleFiltrationShiftedStepLemmas
import P.Auxiliary.G.GeneratedSubobjectsAndReduction

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EffectiveMixedShimuraModelForm
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone

def digitCoord (q l : ℕ) : SampleDomain → ℕ := fun ω => ω (PrimeCoordinates.digitIndex q l)
def tripleSteps {K : Type} [Field K] (W : EquivariantModel K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : Fin 3 → W.M.F :=
  ![component2 W l (digitCoord q l₁), component2 W l fun ω => (digitCoord q l₁ ω + digitCoord q l₂ ω) % q, component2 W l (digitCoord q l₂)]
def sumStep {K : Type} [Field K] (W : EquivariantModel K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : W.M.F :=
  component2 W (3 / 2 * l) (PrimeCoordinates.pair2 (digitCoord q l₁) (digitCoord q l₂))

def tripleDigitCoords (q l₁ l₂ : ℕ) : Fin 3 → SampleDomain → ℕ := ![digitCoord q l₁, fun ω => (digitCoord q l₁ ω + digitCoord q l₂ ω) % q, digitCoord q l₂]
def digitPairIndex (q l₁ l₂ : ℕ) : Finset CoordSlot := {PrimeCoordinates.digitIndex q l₁, PrimeCoordinates.digitIndex q l₂}
section EncodesPermutation
variable {q l₁ l₂ : ℕ} {l : ℝ≥0}
theorem tripleSteps_apply {K : Type} [Field K] (W : EquivariantModel K) (v : Fin 3) :
    tripleSteps W l q l₁ l₂ v = component2 W l (tripleDigitCoords q l₁ l₂ v) := by
  fin_cases v <;> rfl
theorem pair_dependsOn_support : DependsOn (PrimeCoordinates.pair2 (digitCoord q l₁) (digitCoord q l₂)) (digitPairIndex q l₁ l₂ : Set CoordSlot) :=
  fun _ _ h => by
    simp [digitPairIndex] at h
    simp [PrimeCoordinates.pair2, digitCoord, h]
theorem dependsOn_tripleCoords (v : Fin 3) : DependsOn (tripleDigitCoords q l₁ l₂ v) (digitPairIndex q l₁ l₂ : Set CoordSlot) :=
  fun _ _ h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj (pair_dependsOn_support h)
    fin_cases v <;> simp [tripleDigitCoords, h₁, h₂]
theorem reduceFiltration_tripleSteps {A : ArithmeticModel} (P : Nat.Primes) (v : Fin 3) :
    A.restrictValue P (tripleSteps A.toEquivariantModel l q l₁ l₂ v) = tripleSteps (A.res P) l q l₁ l₂ v := by
  simp only [tripleSteps_apply]
  exact reduceFiltration_shiftedStep P ⟨_, dependsOn_tripleCoords v⟩
theorem reduceFiltration_sumStep {A : ArithmeticModel} (P : Nat.Primes) :
    A.restrictValue P (sumStep A.toEquivariantModel l q l₁ l₂) = sumStep (A.res P) l q l₁ l₂ :=
  reduceFiltration_shiftedStep P ⟨_, pair_dependsOn_support⟩
private theorem digitCoord_eq_val (hq : 2 ≤ q) (a : ℕ) : digitCoord q a = fun ω => (PrimeCoordinates.coord2 q a ω).val := by
  funext ω
  simp only [digitCoord, PrimeCoordinates.coord2, ZMod.val_natCast]
  exact (Nat.mod_eq_of_lt ((ω _).2.trans_eq (Nat.sub_add_cancel hq))).symm
private theorem nondegenerate_digitPair [NeZero q] (hq : 2 ≤ q) (h : l₁ ≠ l₂) :
    Uniform2 (PrimeCoordinates.pair2 (PrimeCoordinates.coord2 q l₁) (PrimeCoordinates.coord2 q l₂)) :=
  TripleFiltration.nondegenerate_map_surjective (PrimeCoordinates.nondegenerate_coord_family hq ⟨![l₁, l₂], fun a b e => by
    fin_cases a <;> fin_cases b <;> simp_all⟩) (fun w => (w 0, w 1)) (fun _ _ => rfl)
    fun c => ⟨![c.1, c.2], rfl⟩
private theorem nondegenerate_triple [NeZero q] {U V : SampleDomain → ZMod q} (h : Uniform2 (PrimeCoordinates.pair2 U V))
    (v : Fin 3) :
    Uniform2 (![U, U + V, V] v) ∧ PrimeCoordinates.determinedBy (![U, U + V, V] v) (PrimeCoordinates.pair2 U V) := by
  refine ⟨?_, fun a b e => ?_⟩
  · obtain ⟨hU, hV, -⟩ := PrimeCoordinates.nondegenerate_pair_iff.1 h
    fin_cases v
    exacts [hU, TripleFiltration.nondegenerate_add h, hV]
  · fin_cases v <;> simp_all
variable {K : Type} [Field K] (W : EquivariantModel K)
private theorem shiftedStep_comp_injective {Γ Δ : Type} (Z : SampleDomain → Γ) {f : Γ → Δ} (hf : Function.Injective f) :
    component2 W l (fun ω => f (Z ω)) = component2 W l Z :=
  congrArg (fun s => l • W.F (PartitionPath.F s)) (Setoid.ext fun _ _ => ⟨fun e => hf e, congrArg f⟩)
private theorem triple_shiftedStep_apply {U V : SampleDomain → ZMod q} (v : Fin 3) :
    ![component2 W l U, component2 W l (U + V), component2 W l V] v = component2 W l (![U, U + V, V] v) := by
  fin_cases v <;> rfl
private theorem tripleSteps_eq [NeZero q] (hq : 2 ≤ q) : tripleSteps W l q l₁ l₂ =
    ![component2 W l (PrimeCoordinates.coord2 q l₁), component2 W l (PrimeCoordinates.coord2 q l₁ + PrimeCoordinates.coord2 q l₂),
      component2 W l (PrimeCoordinates.coord2 q l₂)] := by
  funext v
  fin_cases v <;>
  · refine (congrArg (component2 W l) ?_).trans (shiftedStep_comp_injective W _ (ZMod.val_injective q))
    funext ω
    simp [digitCoord_eq_val hq, ZMod.val_add]
private theorem sumStep_eq_shifted_pair [NeZero q] (hq : 2 ≤ q) :
    sumStep W l q l₁ l₂ =
      component2 W (3 / 2 * l) (PrimeCoordinates.pair2 (PrimeCoordinates.coord2 q l₁) (PrimeCoordinates.coord2 q l₂)) := by
  refine Eq.trans ?_ (shiftedStep_comp_injective W _ ((ZMod.val_injective q).prodMap (ZMod.val_injective q)))
  rw [sumStep, digitCoord_eq_val hq, digitCoord_eq_val hq]
  rfl
end EncodesPermutation

theorem norm_sq_sumStep_tripleSteps {K : Type} [Field K] (W : EquivariantModel K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 2 ≤ q)
    (h : l₁ ≠ l₂) :
    MetricCone.norm2 (sumStep W l q l₁ l₂) ^ 2 = 9 / 2 * (l ^ 2 * Real.log q) ∧
    ∀ v, MetricCone.norm2 (tripleSteps W l q l₁ l₂ v) ^ 2 = l ^ 2 * Real.log q ∧
      MetricCone.pairing2 (tripleSteps W l q l₁ l₂ v) (sumStep W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := by
  haveI : NeZero q := ⟨by omega⟩
  have h2 := nondegenerate_digitPair hq h
  rw [sumStep_eq_shifted_pair W hq, tripleSteps_eq W hq]
  refine ⟨?_, fun v => ?_⟩
  · rw [norm_sq_shiftedStep W _ h2.1, h2.H, Fintype.card_prod, ZMod.card, ← sq, Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  obtain ⟨u, f⟩ := nondegenerate_triple h2 v
  rw [triple_shiftedStep_apply, norm_sq_shiftedStep W _ u.1, MetricCone.inner_comm, gram_shiftedStep_of_determinedBy W _ _ h2.1 f, u.H, ZMod.card]
  exact ⟨rfl, by push_cast; ring⟩
theorem dist_localRules_triple_le {K : Type} [Field K] (W : EquivariantModel K) {l : ℝ≥0} {q l₁ l₂ ρ : ℕ} (hq : 2 ≤ q)
    (h : l₁ ≠ l₂) (hρ : 0 < ρ) (v : Fin 3) :
    dist (normalizedFiltration ρ (tripleSteps W l q l₁ l₂ v)) (tripleSteps W l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ := by
  haveI : NeZero q := ⟨by omega⟩
  have u := (nondegenerate_triple (nondegenerate_digitPair hq h) v).1
  rw [tripleSteps_eq W hq, triple_shiftedStep_apply, dist_comm]
  simpa [u.H] using dist_shiftedStep_localRules_le W l u.1 hρ
theorem norm_sq_interp_tripleSteps_le {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2]
    (W : EquivariantModel K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂)
    (s : OnePoint K) :
    MetricCone.norm2 (projectiveInterp 2 (zeroOneInfinity K) (tripleSteps W l q l₁ l₂) s) ^ 2 ≤ 9 / 2 * (l ^ 2 * Real.log q) := by
  haveI : NeZero q := ⟨by omega⟩
  rw [tripleSteps_eq W (by omega), TripleFiltration.norm_interp_eq_blockSum 2 W.mass]
  exact TripleFiltration.norm_sq_blockSum_le W l (by omega) ho (nondegenerate_digitPair (by omega) h)
theorem norm_genericFiber_tripleSteps_le {A : ArithmeticModel} {d : DegreeTheory A} {C} (hA : d.DegreeEstimates C) (l : ℝ≥0) {q l₁ l₂ ρ : ℕ}
    (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) :
    MetricCone.norm2 (genericFiberInterp A.mass (zeroOneInfinity ℚ) (fun v => normalizedFiltration ρ (tripleSteps A.toEquivariantModel l q l₁ l₂ v)) (0, 1)) ≤
      √(9 / 2 * (l ^ 2 * Real.log q)) + 3 * (2 + 2 * (l ^ 2 * Real.log q) / ρ) := by
  refine (norm_genericFiber_le_projectiveInterp hA (fun v => by simp only [tripleSteps_apply]; exact isFiniteBasic_localRules_shiftedStep hA ⟨_, dependsOn_tripleCoords v⟩)
    (fun v => isIntegerStep_localRules ρ _) ⟨2, Nat.prime_two⟩).trans
    ((dist_triangle _ (projectiveInterp 2 (zeroOneInfinity _) (tripleSteps (A.res ⟨2, Nat.prime_two⟩) l q l₁ l₂) (.some 0)) 0).trans ?_)
  rw [add_comm]
  refine add_le_add ((le_abs_self _).trans (Real.abs_le_sqrt (norm_sq_interp_tripleSteps_le _ l hq ho h _)))
    ((projectiveInterp_lipschitz (A.res ⟨2, Nat.prime_two⟩).mass 2 zeroOneInfinity_injective _ _ _).1.trans
      ((Finset.sum_le_sum fun v _ => (congrArg (dist · _) ((reduceFiltration_localRules _ _).trans
        (congrArg (normalizedFiltration ρ) (reduceFiltration_tripleSteps _ v)))).trans_le (dist_localRules_triple_le _ (by omega) h hρ v)).trans_eq ?_))
  simp
  ring
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.EffectiveMixedShimuraModelForm
