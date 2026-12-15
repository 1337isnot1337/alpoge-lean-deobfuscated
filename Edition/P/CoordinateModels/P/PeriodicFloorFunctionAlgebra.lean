/- Reading edition
Shows that periodic functions of scaled floors are closed under multiplication, expand in
a finite basis, approximate reals, and make the fractional remainder measurable for the
generated σ-algebra.
-/

module

public import P.CoordinateModels.I.IndicatorSpanAndScaledFloor
public import P.PrimeCoordinates.G.GradedSL2ModelData
import P.PrimeCoordinates.P.PrimePowerBinomialReduction

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.ScaledFloor
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {K : Type} [Field K]

theorem periodic_eq_sum_binomialSequence (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) {g : ℤ → K}
    (hg : Function.Periodic g (p ^ k : ℕ)) :
    ∃ co : ℕ → K, ∀ H, g H = ∑ i ∈ Finset.range (p ^ k), co i * binomialSequence K (-1) (-1) i H := by
  have hq : (0 : ℤ) < (p ^ k : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos k
  refine ⟨fun i => (fwdDiff 1)^[i] (fun r : ℕ => g (-(r : ℤ) - 1)) 0, fun H => ?_⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = (-H - 1) % (p ^ k : ℕ) :=
    ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')⟩
  have e := Int.emod_add_mul_ediv (-H - 1) (p ^ k : ℕ)
  have hrk : r < p ^ k := by have := Int.emod_lt_of_pos (-H - 1) hq; rw [← hr] at this; omega
  have h1 := hg.int_mul (-((-H - 1) / (p ^ k : ℕ))) (-(r : ℤ) - 1)
  rw [Int.cast_id, show -(r : ℤ) - 1 + _ = H by rw [hr]; linear_combination -e] at h1
  have h2 := shift_eq_sum_fwdDiff_iter (1 : ℕ) (fun r : ℕ => g (-(r : ℤ) - 1)) r 0
  simp only [zero_add, smul_eq_mul, mul_one] at h2
  rw [h1, h2, Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ p ^ k))]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have := Function.Periodic.int_mul (f := fun m : ℤ => ((Ring.choose m i : ℤ) : K))
      (fun m => FiltrationSteps.cast_choose_add_prime_pow K p m (Finset.mem_range.1 hi))
      ((-H - 1) / (p ^ k : ℕ)) r
    simp only [binomialSequence, nsmul_eq_mul, zero_add, smul_eq_mul, mul_one, Int.cast_id] at this ⊢
    rw [show -1 * H + -1 = r + (-H - 1) / (p ^ k : ℕ) * (p ^ k : ℕ) by
      rw [hr]; linear_combination -e, this, Ring.choose_natCast, Int.cast_natCast, mul_comm]
  · intro i _ hi
    rw [Nat.choose_eq_zero_of_lt (by simp at hi; omega), zero_smul]

variable {p : ℕ}

theorem scaledFloor_eq_finer_div (hp : p ≠ 0) (j l : ℕ) (a : ℝ) : scaledFloor p j a = scaledFloor p (j + l) a / (p ^ l : ℕ) := by
  rw [scaledFloor, scaledFloor, ← Int.floor_div_natCast]
  congr 1
  field_simp
  push_cast
  ring

def periodicFloorFunctions (K : Type) (p D : ℕ) : Set (ℝ → K) :=
  {f | ∃ (k : ℕ) (g : ℤ → K), Function.Periodic g (p ^ k : ℕ) ∧ f = g ∘ scaledFloor p (D + k)}

theorem periodic_div_prime_pow {β : Type} (hp : p ≠ 0) {k : ℕ} (l : ℕ) {g : ℤ → β}
    (hg : Function.Periodic g (p ^ k : ℕ)) :
    Function.Periodic (fun n : ℤ => g (n / (p ^ l : ℕ))) (p ^ (k + l) : ℕ) := fun n => by
  dsimp only
  rw [pow_add, Nat.cast_mul, Int.add_mul_ediv_right _ _ (by exact_mod_cast pow_ne_zero l hp), hg]

theorem periodicFloorFunctions_mul (hp : p ≠ 0) (D : ℕ) :
    ∀ f ∈ periodicFloorFunctions K p D, ∀ f' ∈ periodicFloorFunctions K p D, f * f' ∈ periodicFloorFunctions K p D := by
  rintro _ ⟨k, g, hg, rfl⟩ _ ⟨l, g', hg', rfl⟩
  refine ⟨k + l, _, (periodic_div_prime_pow hp l hg).mul (add_comm l k ▸ periodic_div_prime_pow hp k hg'), ?_⟩
  ext a
  simp only [Pi.mul_apply, Function.comp, scaledFloor_eq_finer_div hp (D + k) l, scaledFloor_eq_finer_div hp (D + l) k]
  ring_nf

theorem scaledFloor_reduction_eq_mod (hp : p ≠ 0) (D k : ℕ) (a : ℝ) :
    scaledFloor p (D + k) (reduce2 p D a) = scaledFloor p (D + k) a % (p ^ k : ℕ) := by
  rw [Int.emod_def, ← scaledFloor_eq_finer_div hp D k, reduce2, scaledFloor, scaledFloor, scaledFloor, ← Int.floor_sub_intCast]
  congr 1
  field_simp [pow_add]
  push_cast
  ring

theorem tendsto_scaledFloor_div_pow (hp : 1 < p) (D : ℕ) (a : ℝ) :
    Tendsto (fun k => (scaledFloor p (D + k) a : ℝ) / (p : ℝ) ^ (D + k)) atTop (𝓝 a) := by
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp
  refine (tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => a - ((p : ℝ) ^ n)⁻¹)
    (f := fun n => (scaledFloor p n a : ℝ) / (p : ℝ) ^ n)
    (by simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt h1)).const_sub a) tendsto_const_nhds
    (fun n => ?_) fun n => ?_).comp (tendsto_atTop_mono (fun k => Nat.le_add_left k D) tendsto_id)
  all_goals
    dsimp only [scaledFloor]
    have := pow_pos (by positivity : (0 : ℝ) < p) n
  · rw [le_div_iff₀ this, sub_mul, inv_mul_cancel₀ this.ne']
    linarith [Int.sub_one_lt_floor (a * (p : ℝ) ^ n)]
  · exact (div_le_iff₀ this).2 (Int.floor_le _)

theorem measurable_reduction_generated (hp : 1 < p) (D : ℕ) :
    Measurable[.generateFrom (indicatorSpanSets (periodicFloorFunctions K p D))] (reduce2 p D) := by
  refine @measurable_of_tendsto_metrizable _ _ (.generateFrom _) _ _ _ _
    (fun k a => (scaledFloor p (D + k) (reduce2 p D a) : ℝ) / (p : ℝ) ^ (D + k)) _ (fun k => ?_)
    (tendsto_pi_nhds.2 fun a => tendsto_scaledFloor_div_pow hp D _)
  refine measurable_of_preimage_indicators fun T _ => ⟨k, fun n => T.indicator 1
    (((n % (p ^ k : ℕ) : ℤ) : ℝ) / (p : ℝ) ^ (D + k)), fun n => by simp, ?_⟩
  ext a
  simp only [Set.indicator, Function.comp, Pi.one_apply]
  rw [← scaledFloor_reduction_eq_mod (by omega : p ≠ 0)]
  rfl

end AuxiliaryTheory.CoordinateModels.ScaledFloor
