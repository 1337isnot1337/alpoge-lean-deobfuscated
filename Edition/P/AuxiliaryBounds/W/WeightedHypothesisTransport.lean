/- Reading edition
Shows that the weighted prime hypothesis is monotone in its bound and error, invariant
under changing weights off the prime set, and transported along equivalences of index
types.
-/

module
public import P.AuxiliaryBounds.W.WeightedRationalApproximationConditions
public import P.AuxiliaryBounds.H.HasPropertySplitting
public import P.AuxiliaryBounds.I.IntegerWeightedApproxDrop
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

namespace HypothesisTransport

def tensorPowBinomTerm (t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : ℝ≥0 := min t (x - j * t)

theorem sizeParams_of_card_le {σ τ τ' : Type} {ω : PrimeWeights2} {S : ℝ} {n q Q Q₁ : ℕ} (x : τ) (y : τ')
    (h₁ : SizeParams ω S n fun _ : τ => q) (h₂ : SizeParams ω S n fun _ : τ' => Q₁) (hq : q ≤ Q) (hQ : Q ≤ Q₁) (hQPos16 : 0 < Q) :
    SizeParams ω S n fun _ : σ => Q := by
  intro _
  refine ⟨le_trans (Real.log_le_log (by exact_mod_cast hQPos16) (by exact_mod_cast hQ)) (h₂ y).1, fun P hP => ?_⟩
  exact le_trans ((h₁ x).2 P hP) (by exact_mod_cast hq)

theorem has_mono2 {σ : Type} [Fintype σ] [DecidableEq σ] {w : Setup2} {ω : PrimeWeights2} {S : ℝ} {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ}
    (h : w.Has2 ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') : w.Has2 ω S n a q B' e' :=
  fun X hX => (h X hX).mono hB he

theorem congr_weights_on_primes {σ : Type} [Fintype σ] [DecidableEq σ] {w : Setup2} {ω : PrimeWeights2} {S : ℝ} {n : ℕ}
    {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → SampleDomain → ℤ} {B e : ℝ} (h : w.HasWeightedApprox ω S n a V B e)
    (hab : ∀ P ∈ ω.S, a P = b P) : w.HasWeightedApprox ω S n b V B e := by
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

theorem has_of_equiv {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {w : Setup2}
    {ω : PrimeWeights2} {S : ℝ} {n : ℕ} (eq : σ ≃ σ') {q : σ' → ℕ} [∀ β, NeZero (q β)] {p : σ → ℕ}
    [∀ α, NeZero (p α)] (hp : ∀ α, p α = q (eq α)) {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' → ℕ → ℝ → ℝ≥0} (hst : HasUniformProfileBounds ω S n a) (haEq2 : ∀ P ∈ ω.S, ∀ α, a P α = a' P (eq α))
    {B e : ℝ} (h : w.Has2 ω S n a p B e) : w.Has2 ω S n a' q B e := by
  obtain rfl : p = fun α => q (eq α) := funext hp
  intro X hX
  have hX' : Uniform2 fun o (α : σ) => X (eq α) o := by
    have := Locality.nondegenerate_comp_equiv hX (Equiv.piCongrLeft (fun β => ZMod (q β)) eq).symm
    convert this using 1
    funext o
    funext α
    simp [Equiv.piCongrLeft_symm_apply]
  have h1 := (h (fun α => X (eq α)) hX').reindex3 hst eq
  have key : ∀ β₁ β₂ : σ', β₁ = β₂ → lift2 (X β₁) = lift2 (X β₂) := by rintro _ _ rfl; rfl
  have e1 : ((fun α => lift2 (X (eq α))) ∘ eq.symm) = fun β => lift2 (X β) := by
    funext β
    exact key _ _ (eq.apply_symm_apply β)
  rw [e1] at h1
  refine congr_weights_on_primes h1 fun P hP => ?_
  funext β
  simp [haEq2 P hP]

end HypothesisTransport

end ZeroEstimates
