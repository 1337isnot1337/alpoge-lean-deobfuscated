/- Reading edition
Shows nondegeneracy and approximation bounds transfer to families indexed by Unit or Unit
⊕ Unit. It also bounds the norm of a weighted support term by the square root of log P.
-/

module
public import P.AuxiliaryBounds.S.SingleLayerResidueApproximation
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
public import P.AuxiliaryBounds.S.SingleLayerConeIdentities
public import P.AuxiliaryBounds.T.ThresholdSubtractionAndGramIdentity

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone

variable {Γ : Type} [Fintype Γ]

theorem nondegenerate_unit_family3 {E : SampleDomain → Γ} (h : Uniform2 E) : Uniform2 fun o (_ : Unit) => E o :=
  nondegenerate_comp_equiv h (Equiv.funUnique Unit Γ).symm

theorem nondegenerate_sum_elim {E E' : SampleDomain → Γ} (h : Uniform2 (pair2 E E')) :
    Uniform2 fun o (α : Unit ⊕ Unit) => Sum.elim (fun _ => E) (fun _ => E') α o := by
  have := nondegenerate_comp_equiv h (((Equiv.funUnique Unit Γ).symm.prodCongr (Equiv.funUnique Unit Γ).symm).trans
      (Equiv.sumArrowEquivProdArrow Unit Unit Γ).symm)
  convert this using 1
  funext o α
  cases α <;> rfl

theorem bounds_unit {m : ℕ} [NeZero m] {τ : ℝ} {E : SampleDomain → ZMod m} {V : SampleDomain → ℤ} (h : IsApproximateReduction τ E V) :
    Bounds5 τ (fun _ : Unit => E) (fun _ => V) :=
  ⟨nondegenerate_unit_family3 h.1, fun _ => h.2⟩

theorem bounds_pair {m : ℕ} [NeZero m] {τ : ℝ} {E E' : SampleDomain → ZMod m} {V V' : SampleDomain → ℤ} (h : IsApproximateReduction τ E V)
    (h' : IsApproximateReduction τ E' V') (hp : Uniform2 (pair2 E E')) :
    Bounds5 τ (Sum.elim (fun _ : Unit => E) (fun _ : Unit => E')) (Sum.elim (fun _ => V) (fun _ => V')) := by
  refine ⟨nondegenerate_sum_elim hp, fun α => ?_⟩
  cases α with
  | inl _ => exact h.2
  | inr _ => exact h'.2

theorem Setup2.norm_weightedSupport_le_sqrt_log (w : Setup2) (P : Nat.Primes) {γ : ℝ → ℝ≥0} (hGammaMeasurable2 : Measurable γ)
    (hγ : ∀ μ, γ μ ≤ 1) {e : SampleDomain → ZMod (P : ℕ)} (he : Uniform2 e) :
    norm2 (w.digitCone P γ e) ≤ Real.sqrt (Real.log P) := by
  have hb : ∃ B : ℝ≥0, ∀ μ, γ μ ≤ B := ⟨1, hγ⟩
  have hCutWeightAdmissible : isAdmissibleWeight (P : ℕ) (cut2 P γ) := by
    have := Cone.Threshold.admissible_cut_out (p := (P : ℕ)) (isDecreasingProfile_singleLayer hGammaMeasurable2 hb) 0
    simpa [singleLayerProfile] using this
  have hCutWeightLeOne : ∀ μ, (cut2 P γ μ : ℝ) ≤ 1 := by
    intro μ
    unfold cut2
    by_cases hμ : μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval (P : ℕ)
    · rw [Set.indicator_of_mem hμ]
      exact_mod_cast hγ μ
    · rw [Set.indicator_of_notMem hμ]
      simp
  unfold Setup2.digitCone
  rw [((w.core P).pushforward_gram_and_norm_from_zero ((w.digits P).digitCone (cut2 P γ) e) ((w.digits P).digitCone (cut2 P γ) e)).2]
  have hip := (w.digits P).inner_eq_integral_mul hCutWeightAdmissible hCutWeightAdmissible he
  have hsq : norm2 ((w.digits P).digitCone (cut2 P γ) e) ^ 2 = pairing2 ((w.digits P).digitCone (cut2 P γ) e) ((w.digits P).digitCone (cut2 P γ) e) := by
    unfold pairing2
    rw [dist_self]
    ring
  obtain ⟨hfin, -, hDigitsMass⟩ := (w.digits P).measure_finite_support_and_mass
  have hle : ∫ μ, ((cut2 P γ μ : ℝ) * (cut2 P γ μ : ℝ)) ∂(w.digits P).m ≤ Real.log P := by
    rw [← hDigitsMass]
    have : ∫ μ, ((cut2 P γ μ : ℝ) * (cut2 P γ μ : ℝ)) ∂(w.digits P).m ≤ ∫ _μ, (1 : ℝ) ∂(w.digits P).m := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
      · exact integrable_const 1
      · exact Filter.Eventually.of_forall fun μ => by
          have h1 := hCutWeightLeOne μ
          have h0 : (0 : ℝ) ≤ cut2 P γ μ := NNReal.coe_nonneg _
          nlinarith
    simpa [Measure.real] using this
  rw [← Real.sqrt_sq (normOf_nonneg _)]
  exact Real.sqrt_le_sqrt (by rw [hsq, hip]; exact hle)

end ZeroEstimates
