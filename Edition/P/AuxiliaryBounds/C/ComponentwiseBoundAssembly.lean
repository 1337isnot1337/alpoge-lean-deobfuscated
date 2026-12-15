/- Reading edition
Builds the equivalence splitting an index type into a chosen element and its complement,
and combines per-component bounds into a joint bound with summed constants plus small
extra losses.
-/

module
public import P.AuxiliaryBounds.I.IntegerApproximantCombination
public import P.AuxiliaryBounds.I.IntegerApproximationClosure
public import P.AuxiliaryBounds.I.IntegerApproximationMonotonicity
public import P.AuxiliaryBounds.L.LiftPropertyStability

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

def unitSumComplEquiv {σ : Type} [DecidableEq σ] (α : σ) : Unit ⊕ {β : σ // β ≠ α} ≃ σ where
  toFun := Sum.elim (fun _ => α) Subtype.val
  invFun β := if h : β = α then Sum.inl () else Sum.inr ⟨β, h⟩
  left_inv y := by
    rcases y with u | ⟨β, hβ⟩
    · simp
    · simp [hβ]
  right_inv β := by
    by_cases h : β = α
    · subst h
      simp
    · simp [h]

theorem nondegenerate_unit_coordinate {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ} [∀ β, NeZero (Q β)]
    {X : (β : σ) → SampleDomain → ZMod (Q β)} (hX : Uniform2 fun o β => X β o) (α : σ) :
    Uniform2 fun o (_ : Unit) => X α o := by
  let f : ((β : σ) → ZMod (Q β)) →+ (Unit → ZMod (Q α)) :=
    { toFun := fun g _ => g α, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro c
    refine ⟨Function.update (0 : (β : σ) → ZMod (Q β)) α (c ()), ?_⟩
    funext u
    simp [f]
  exact Uniform2.comp hX (uniform_fibers_surjective_add_hom f hf)

theorem Setup2.Has2.of_components2 {w : Setup2} {ω : PrimeWeights2} {S G : ℝ} (hreg : GrowthScale ω S G) {n : ℕ} {σ : Type}
    [Fintype σ] [DecidableEq σ] (hσ : (Fintype.card σ : ℝ) ≤ S) {s : σ → Nat.Primes → ℕ → ℝ → ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : σ → ℝ} (hB : ∀ α, B α ≤ G) (hBs : ∑ α, B α ≤ G)
    (he : ∀ α, e α ≤ 1) (hst : ∀ α, ∀ P ∈ ω.S, IsDecreasingProfile n (s α P)) (hle : ∀ α P m μ, (s α P m μ : ℝ) ≤ 1)
    (hConstantCase2 : SizeParams ω S n q) (h : ∀ α, w.Has2 ω S n (fun P (_ : Unit) => s α P) (fun _ => q α) (B α) (e α)) :
    w.Has2 ω S n (fun P α => s α P) q (∑ α, B α + S ^ 31) (∑ α, e α + 1 / S) := by
  have hS1 : (1 : ℝ) ≤ S := by linarith [hreg.1]
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have hSPowThirtyLeNext : S ^ 30 ≤ S ^ 31 := pow_le_pow_right₀ hS1 (by norm_num)
  have hZeroAdmissible : IsDecreasingProfile n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  rcases isEmpty_or_nonempty σ with hSigmaEmpty | ⟨⟨α₀⟩⟩
  · intro X _
    have h0 : (fun P (α : σ) => s α P) = 0 := by
      funext P α
      exact (IsEmpty.false α).elim
    rw [h0]
    refine (w.approx_zero_weights ω hS0 n _).mono ?_ ?_
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      positivity
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      positivity
  have hnLogPLeS : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S := by
    intro P hP
    obtain ⟨hQAux, hq⟩ := hConstantCase2 α₀
    have h4 := hq P hP
    have hpos : (0 : ℝ) < (P : ℝ) ^ n := by
      have : (0 : ℝ) < (P : ℝ) := by exact_mod_cast P.2.pos
      positivity
    have hOneLeSPow : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS1
    have hle' : (P : ℝ) ^ n ≤ (q α₀ : ℝ) := by nlinarith
    calc (n : ℝ) * Real.log P = Real.log ((P : ℝ) ^ n) := by rw [Real.log_pow]
      _ ≤ Real.log (q α₀ : ℝ) := Real.log_le_log hpos hle'
      _ ≤ S := hQAux
  set t : σ → Nat.Primes → σ → ℕ → ℝ → ℝ≥0 :=
    fun α P β => if β = α then s α P else 0 with ht
  have hTValid : ∀ α, HasUniformProfileBounds ω S n (t α) := by
    intro α
    refine ⟨fun P hP => ⟨fun β => ?_, fun β m μ => ?_⟩, hσ, hnLogPLeS⟩
    · by_cases hβ : β = α
      · simp only [ht, hβ, if_true]
        exact hst α P hP
      · simp only [ht, hβ, if_false]
        exact hZeroAdmissible
    · by_cases hβ : β = α
      · simp only [ht, hβ, if_true]
        exact (hle α P m μ).trans hS1
      · simp only [ht, hβ, if_false, Pi.zero_apply, NNReal.coe_zero]
        exact hS0
  have hsum : ∑ α, t α = fun P (β : σ) => s β P := by
    funext P β
    simp [ht, Finset.sum_apply]
  have hFamilyValid : HasUniformProfileBounds ω S n (fun P (α : σ) => s α P) :=
    ⟨fun P hP => ⟨fun α => hst α P hP, fun α m μ => (hle α P m μ).trans hS1⟩, hσ, hnLogPLeS⟩
  have hTApprox : ∀ α, w.Has2 ω S n (t α) q (B α) (e α) := by
    intro α X hX
    have h1 := h α (fun _ => X α) (nondegenerate_unit_coordinate hX α)
    have hsa : HasUniformProfileBounds ω S n (fun P (_ : Unit) => s α P) :=
      ⟨fun P hP => ⟨fun _ => hst α P hP, fun _ m μ => (hle α P m μ).trans hS1⟩, by simpa using hS1, hnLogPLeS⟩
    have h2 := h1.sum_elim_zero_weights hsa (fun y : {β : σ // β ≠ α} => lift2 (X y.1))
    have hSumFamilyValid : HasUniformProfileBounds ω S n
        (fun P => Sum.elim (fun _ : Unit => s α P) (0 : {β : σ // β ≠ α} → ℕ → ℝ → ℝ≥0)) := by
      refine ⟨fun P hP => ⟨?_, ?_⟩, ?_, hnLogPLeS⟩
      · rintro (u | y)
        · exact hst α P hP
        · exact hZeroAdmissible
      · rintro (u | y) m μ
        · exact (hle α P m μ).trans hS1
        · simpa using hS0
      · rw [Fintype.card_congr (unitSumComplEquiv α)]
        exact hσ
    have h3 := h2.reindex3 hSumFamilyValid (unitSumComplEquiv α)
    have e1 : t α = fun P => Sum.elim (fun _ : Unit => s α P) (0 : {β : σ // β ≠ α} → ℕ → ℝ → ℝ≥0) ∘
        (unitSumComplEquiv α).symm := by
      funext P β
      by_cases hβ : β = α
      · subst hβ
        simp [ht, unitSumComplEquiv]
      · simp [ht, unitSumComplEquiv, hβ]
    have e2 : (fun β : σ => lift2 (X β)) = Sum.elim (fun _ : Unit => lift2 (X α))
        (fun y : {β : σ // β ≠ α} => lift2 (X y.1)) ∘ (unitSumComplEquiv α).symm := by
      funext β
      by_cases hβ : β = α
      · subst hβ
        simp [unitSumComplEquiv]
      · simp [unitSumComplEquiv, hβ]
    rw [e1, e2]
    exact h3
  have hS := Setup2.Has2.sum2 hreg Finset.univ (by simpa using hσ) (fun α _ => hTValid α) (by rw [hsum]; exact hFamilyValid)
    hConstantCase2 (fun α _ => hB α) hBs (fun α _ => he α) (fun α _ => hTApprox α)
  rw [hsum] at hS
  intro X hX
  exact (hS X hX).mono (by linarith) le_rfl

end ZeroEstimates
