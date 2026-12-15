/- Reading edition
Studies the ramp function min t (x − j·t), proving halving identities, a rescaled formula,
measurability, monotonicity and zero value, and shows decreasing profiles are stable under
such operations.
-/

module
public import P.AuxiliaryBounds.W.WeightedRationalApproximationConditions
public import P.AuxiliaryBounds.U.UniformPrimeProfileBounds

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def tensorPowBinomTerm (t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : ℝ≥0 := min t (x - j * t)

theorem ramp_double_min_eq (θ : ℝ≥0) (j : ℕ) (x : ℝ≥0) : min (tensorPowBinomTerm (2 * θ) j x) θ = tensorPowBinomTerm θ (2 * j) x := by
  unfold tensorPowBinomTerm
  apply NNReal.eq
  have := θ.2
  have := x.2
  simp only [NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat, Nat.cast_mul,
    Nat.cast_ofNat]
  simp only [min_def, max_def]
  split_ifs <;> nlinarith

theorem ramp_double_sub_eq (θ : ℝ≥0) (j : ℕ) (x : ℝ≥0) : tensorPowBinomTerm (2 * θ) j x - θ = tensorPowBinomTerm θ (2 * j + 1) x := by
  unfold tensorPowBinomTerm
  apply NNReal.eq
  have := θ.2
  have := x.2
  simp only [NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_one]
  simp only [min_def, max_def]
  split_ifs <;> nlinarith

theorem scaled_ramp_eq_min_one {Θ : ℝ} (hΘ : 0 < Θ) (h β : ℕ) (x : ℝ≥0) :
    ((2 : ℝ) ^ h / Θ).toNNReal * tensorPowBinomTerm (Θ.toNNReal / 2 ^ h) β x =
      min 1 (Real.toNNReal ((2 : ℝ) ^ h * x / Θ - β)) := by
  unfold tensorPowBinomTerm
  apply NNReal.eq
  simp only [NNReal.coe_mul, NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_natCast, NNReal.coe_one, Real.coe_toNNReal']
  have h2 : (0 : ℝ) < 2 ^ h := by positivity
  rw [max_eq_left hΘ.le, max_eq_left (by positivity : (0 : ℝ) ≤ 2 ^ h / Θ),
    mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 ^ h / Θ),
    mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 ^ h / Θ)]
  congr 1
  · field_simp
  · congr 1
    · field_simp
    · simp

theorem tensor_pow_binom_term_le (t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : tensorPowBinomTerm t j x ≤ t := min_le_left _ _

theorem monotone_tensor_pow_binom_term (t : ℝ≥0) (j : ℕ) : Monotone (tensorPowBinomTerm t j) := fun _ _ hxy =>
  min_le_min le_rfl (tsub_le_tsub_right hxy _)

theorem ramp_zero (t : ℝ≥0) (j : ℕ) : tensorPowBinomTerm t j 0 = 0 := by simp [tensorPowBinomTerm]

theorem measurable_ramp (t : ℝ≥0) (j : ℕ) : Measurable (tensorPowBinomTerm t j) := by
  unfold tensorPowBinomTerm
  exact (measurable_const.min ((continuous_id.sub continuous_const).measurable))

theorem IsDecreasingProfile.comp {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) {g : ℝ≥0 → ℝ≥0} (hg : Monotone g)
    (hgm : Measurable g) (hg0 : g 0 = 0) : IsDecreasingProfile n fun m μ => g (a m μ) := by
  obtain ⟨hm, ⟨B, hB⟩, hPointwiseLe, hz⟩ := ha
  refine ⟨fun m => hgm.comp (hm m), ⟨g B, fun m μ => hg (hB m μ)⟩, fun m μ => hg (hPointwiseLe m μ), fun m hm' => ?_⟩
  funext μ
  simp [hz m hm', hg0]

theorem IsDecreasingProfile.min_const2 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (θ : ℝ≥0) :
    IsDecreasingProfile n fun m μ => min (a m μ) θ :=
  ha.comp (g := fun x => min x θ) (fun _ _ h => min_le_min h le_rfl) (measurable_id.min measurable_const)
    (by simp)

theorem IsDecreasingProfile.sub_const3 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (θ : ℝ≥0) :
    IsDecreasingProfile n fun m μ => a m μ - θ :=
  ha.comp (g := fun x => x - θ) (fun _ _ h => tsub_le_tsub_right h _)
    ((continuous_id.sub continuous_const).measurable) (by simp)

theorem IsDecreasingProfile.tensorPowBinomTerm {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (t : ℝ≥0) (j : ℕ) :
    IsDecreasingProfile n fun m μ => tensorPowBinomTerm t j (a m μ) :=
  ha.comp (monotone_tensor_pow_binom_term t j) (measurable_ramp t j) (ramp_zero t j)

theorem IsDecreasingProfile.const_mul2 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : IsDecreasingProfile n a) (c : ℝ≥0) :
    IsDecreasingProfile n fun m μ => c * a m μ :=
  ha.comp (g := fun x => c * x) (fun _ _ h => by dsimp only; gcongr) (measurable_const.mul measurable_id)
    (by simp)

section EncodesPermutation
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem Setup2.Has2.congr_on_primes {w : Setup2} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ} (h : w.Has2 ω S n a q B e) (hab : ∀ P ∈ ω.S, a P = b P) :
    w.Has2 ω S n b q B e := by
  intro X hX
  obtain ⟨y, f, hy, hErrorNonneg19, hfe, hf⟩ := h X hX
  refine ⟨y, f, hy, hErrorNonneg19, hfe, fun P hP E hE => ?_⟩
  rw [← hab P hP]
  exact hf P hP E hE

theorem Setup2.Has2.mono {w : Setup2} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.Has2 ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') :
    w.Has2 ω S n a q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, hErrorNonneg19, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, hErrorNonneg19, hfe.trans he, hf⟩

theorem Setup2.Has2.of_levels_eq {w : Setup2} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ} (h : w.Has2 ω S n a q B e) (hq : q = q') :
    w.Has2 ω S n a q' B e := by
  subst hq
  exact h

end EncodesPermutation

end ZeroEstimates
