/- Reading edition
Finds odd moduli just above any positive real and coordinate pairs avoiding any finite
index set. It derives box laws for sums of jointly distributed integer processes and
builds the associated triple of points.
-/

module
public import P.Auxiliary.S.ScaleRootFiltrationBounds
public import P.Auxiliary.P.PrimePowerShiftInequality
public import P.Auxiliary.F.FinitePlaceCombinationProperties

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone

theorem exists_odd_nat_near (x : ℝ) : ∃ q : ℕ, Odd q ∧ (0 < x → 3 ≤ q ∧ x ≤ q ∧ (q : ℝ) ≤ x + 3) := by
  by_cases hx : 0 < x
  · have h1 : 0 < ⌈x / 2⌉₊ := Nat.ceil_pos.2 (by positivity)
    have h2 := Nat.le_ceil (x / 2)
    have h3 := Nat.ceil_lt_add_one (by positivity : 0 ≤ x / 2)
    refine ⟨2 * ⌈x / 2⌉₊ + 1, odd_two_mul_add_one _, fun _ => ⟨by omega, ?_, ?_⟩⟩ <;> push_cast <;> linarith
  · exact ⟨1, odd_one, fun h => absurd h hx⟩

theorem exists_injective_variable_code (q : ℕ) (I : Finset CoordSlot) : ∃ l₁ l₂, l₁ ≠ l₂ ∧ Disjoint I (coordinatePairSupport q l₁ l₂) := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ a ∈ I, (a : ℕ × ℕ).2 < M :=
    ⟨I.sup (fun a => (a : ℕ × ℕ).2) + 1, fun a ha =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun a => (a : ℕ × ℕ).2) ha)⟩
  refine ⟨M, M + 1, by omega, ?_⟩
  simp only [coordinatePairSupport, Finset.disjoint_insert_right, Finset.disjoint_singleton_right]
  exact ⟨fun h => absurd (hM _ h) (by simp [PrimeCoordinates.digitIndex]),
    fun h => absurd (hM _ h) (by simp [PrimeCoordinates.digitIndex])⟩

namespace GrowthScale
variable {R : GrowthScale}
theorem eventually_log_q_le_log_J_mul {q : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) :
    ∀ᶠ i in (R.U : Filter ℕ), Real.log (q i) ≤ (11 * R.n + 2) * Real.log (R.J i) := by
  filter_upwards [h, tendsto_scale_atTop.eventually_ge_atTop 4] with i hq hIndexJ
  have ht : 1 ≤ R.J i ^ 10 := one_le_pow₀ (by linarith)
  have hc : (R.P₀ i : ℝ) < R.J i ^ 10 + 1 := Nat.ceil_lt_add_one (pow_nonneg (by linarith) _)
  have hP : (2 * R.P₀ i : ℝ) ≤ R.J i ^ 11 := by
    rw [show R.J i ^ 11 = R.J i * R.J i ^ 10 by ring]
    nlinarith
  have hA : 1 ≤ R.J i ^ (11 * R.n + 1) := one_le_pow₀ (by linarith)
  have hq' : (q i : ℝ) ≤ R.J i ^ (11 * R.n + 2) := by
    have := pow_le_pow_left₀ (by positivity) hP R.n
    rw [← pow_mul] at this
    rw [pow_succ, pow_succ] at *
    nlinarith
  rcases (q i).eq_zero_or_pos with h0 | h0
  · simp only [h0, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
  · calc Real.log (q i) ≤ Real.log (R.J i ^ (11 * R.n + 2)) := Real.log_le_log (by exact_mod_cast h0) hq'
      _ = _ := by rw [Real.log_pow]; push_cast; ring

theorem PrimePowerApproximation.exists_injective_variable_code {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → IntegerProcess} {E} (h : R.PrimePowerApproximation Z E) :
    ∃ I : ℕ → Finset CoordSlot, ∀ᶠ p in R.indexedPrimeFilter, DependsOn (fun ω α => E p α ω) (I p.1 : Set CoordSlot) := by
  classical
  let I₀ : ℕ × Nat.Primes → Finset CoordSlot := fun p =>
    if hp : Loc (fun ω α => E p α ω) then hp.choose else ∅
  refine ⟨fun i => (R.joinShiftedUnit i).biUnion fun P => if hP : P.Prime then I₀ (i, ⟨P, hP⟩) else ∅, ?_⟩
  filter_upwards [h.1, tendsto_comap.eventually R.eventually_mem_primeWindow] with p hp hw
  have hl : Loc (fun ω α => E p α ω) := hp.1
  refine (hl.choose_spec).mono ?_
  intro a ha
  refine Finset.mem_biUnion.2 ⟨p.2, hw, ?_⟩
  simp only [show (p.2 : ℕ).Prime from p.2.2, ↓reduceDIte]
  change a ∈ I₀ p
  simpa only [I₀, hl, ↓reduceDIte, Finset.mem_coe] using ha

variable {Z : Fin 2 → IntegerProcess} {z : Fin 2 → ℕ → ℝ}
theorem JointBoxLaw.sum_law_of_log_width_gap (hDataZ : R.JointBoxLaw Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) : R.BoxLaw (Z 0 + Z 1) (z 0) := by
  have hb : R.ImportedBelow (Z 1) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine IsInverseScaleError.mono' (hDataZ.coordinate2 1).le_ack_five_factorial_add (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [hz, tendsto_scale_atTop.eventually_ge_atTop 1] with i hi hIndexJ
    refine measureReal_mono (fun ω (hω : _ < _) => show _ < _ from lt_of_le_of_lt ?_ hω)
    have hl : 0 ≤ Real.log (R.J i) := Real.log_nonneg hIndexJ
    rw [one_mul, le_div_iff₀ (by linarith), ← Real.exp_log (by linarith : 0 < R.J i), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have := (box_update_add_small_shift hDataZ 0 (fun _ v => v 1) (fun _ x y hxy => hxy 1 (by simp)) ⟨1, hb⟩).1.coordinate2 0
  simp only [Function.update_self] at this
  exact this

def forms2 (Z : Fin 2 → IntegerProcess) : Fin 3 → IntegerProcess := ![Z 0, Z 0 + Z 1, Z 1]
theorem JointBoxLaw.exists_boxLaw_forms (hDataZ : R.JointBoxLaw Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) (v : Fin 3) :
    ∃ y, R.BoxLaw (forms2 Z v) y := by
  fin_cases v
  exacts [⟨_, hDataZ.coordinate2 0⟩, ⟨_, hDataZ.sum_law_of_log_width_gap hz⟩, ⟨_, hDataZ.coordinate2 1⟩]
theorem PrimePowerApproximation.forms2 {E} (h : R.PrimePowerApproximation Z E) (v : Fin 3) :
    R.PrimePowerApproximation (fun _ : Unit => forms2 Z v) fun p _ => ![E p 0, E p 0 + E p 1, E p 1] v := by
  let L : ∀ m : ℕ, (Fin 2 → ZMod m) →+ (Unit → ZMod m) := fun m =>
    AddMonoidHom.mk' (fun x _ => ![x 0, x 0 + x 1, x 1] v) fun x y => by
      funext; fin_cases v <;> simp [add_add_add_comm]
  have hL : ∀ m, Function.Surjective (L m) := fun m y => by
    fin_cases v
    exacts [⟨![y (), 0], by funext; simp [L]⟩, ⟨![y (), 0], by funext; simp [L]⟩, ⟨![0, y ()], by funext; simp [L]⟩]
  refine ⟨h.1.mono fun p hp => ?_, (isBigO_of_le _ fun p => ?_).trans h.2⟩
  · convert hp.comp (PrimeCoordinates.uniform_fibers_surjective_add_hom (L _) (hL _)) using 1
    funext ω u; fin_cases v <;> rfl
  · unfold PrimeCoordinates.prob
    rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg]
    refine measureReal_mono fun ω hω => ?_
    by_contra hc
    simp only [Set.mem_ofPred_eq, not_exists, not_not] at hc
    obtain ⟨_, hu⟩ := hω
    apply hu
    fin_cases v <;> simp [GrowthScale.forms2, hc]
end GrowthScale

namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R) {Z : Fin 2 → IntegerProcess} {z : Fin 2 → ℕ → ℝ}
def processSumTriple (Z : Fin 2 → IntegerProcess) (v : Fin 3) : S.X := S.K (fun _ : Unit => GrowthScale.forms2 Z v) fun p => top R.n 1 p.2
theorem controlledApprox_form_reduction (hDataZ : R.JointBoxLaw Z z) (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E}
    (hE : R.PrimePowerApproximation Z E) (v : Fin 3) :
    S.ControlledApprox (fun p => S.A.restrictValue p.2 (S.rep (S.processSumTriple Z v) p.1)) fun p => zetaSumTriple (S.ζ p) (E p) v :=
  IntegralChangeOfBasis.controlled_approx_of_same_point (reduction_rep_of_representative (S.rep_spec2 _)) (S.combination_integralChange (fun _ => hDataZ.exists_boxLaw_forms hz v) (hE.forms2 v) _)
end FinitePlace2

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
