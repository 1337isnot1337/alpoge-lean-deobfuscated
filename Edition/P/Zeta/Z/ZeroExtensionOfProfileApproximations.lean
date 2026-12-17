/- Reading edition
Proves injective coordinate restriction preserves uniformity and that extending
profiles by zero preserves uniform profile bounds and the weighted approximation
property under compatible moduli. Warning: `nondegenerate_of_injective_reindex`
proves uniformity. `PrimeWeights2`, `Has2`, `lift2` and `reindex3` carry archive
suffixes.
-/

module

public import P.ZeroEstimates.P.PlainLimitProfileOperations
public import P.ZeroEstimates.A.ApproximationStabilityUnderWeightChanges
public import P.ZeroEstimates.P.PlainLimitApproximationBasics
public import P.ZeroEstimates.P.PrimePowerReductionOfRandomDigits

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation.ProfileZeroExtension

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {σ₀ σ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ] [DecidableEq σ]

theorem nondegenerate_of_injective_reindex (q : σ → ℕ) [∀ β, NeZero (q β)] (pos : σ₀ → σ) (hpos : Function.Injective pos)
    (X : (β : σ) → SampleDomain → ZMod (q β)) (h : Uniform2 (fun o β => X β o)) : Uniform2 (fun o α => X (pos α) o) := by
  let f : ((β : σ) → ZMod (q β)) →+ ((α : σ₀) → ZMod (q (pos α))) :=
    { toFun := fun x α => x (pos α)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    intro y
    refine ⟨fun β => if hβ : ∃ a, pos a = β then
      cast (congrArg (fun β => ZMod (q β)) hβ.choose_spec) (y hβ.choose) else 0, ?_⟩
    funext α
    have key : ∀ (a : σ₀) (e : pos a = pos α),
        cast (congrArg (fun β => ZMod (q β)) e) (y a) = y α := by
      intro a e
      obtain rfl := hpos e
      rfl
    show (if hβ : ∃ a, pos a = pos α then
      cast (congrArg (fun β => ZMod (q β)) hβ.choose_spec) (y hβ.choose) else 0) = y α
    have hα : ∃ a, pos a = pos α := ⟨α, rfl⟩
    rw [dif_pos hα]
    exact key _ hα.choose_spec
  exact Uniform2.comp h (uniform_fibers_surjective_add_hom f hf)

theorem uniform_profile_bounds_extend_zero {ω : PrimeWeights2} {S : ℝ} {n : ℕ} (hS : 0 ≤ S) (emb : σ₀ ↪ σ)
    {a : Nat.Primes → σ₀ → ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.HasUniformProfileBounds ω S n a) (hσ : (Fintype.card σ : ℝ) ≤ S) :
    ZeroEstimates.HasUniformProfileBounds ω S n fun P => Function.extend emb (a P) 0 := by
  refine ⟨fun P hP => ⟨fun β => ?_, fun β m μ => ?_⟩, hσ, ha.2.2⟩ <;> beta_reduce
  · by_cases hβ : ∃ α, emb α = β
    · obtain ⟨α, rfl⟩ := hβ
      rw [emb.injective.extend_apply]
      exact (ha.1 P hP).1 α
    · rw [Function.extend_apply' _ _ _ hβ]
      exact ZeroEstimates.isDecreasingProfile_zero n
  · by_cases hβ : ∃ α, emb α = β
    · obtain ⟨α, rfl⟩ := hβ
      rw [emb.injective.extend_apply]
      exact (ha.1 P hP).2 α m μ
    · rw [Function.extend_apply' _ _ _ hβ]
      simpa using hS

theorem has_of_extend_zero {w : ZeroEstimates.Setup2} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} (emb : σ₀ ↪ σ) {q₀ : σ₀ → ℕ} {q : σ → ℕ}
    [∀ α, NeZero (q₀ α)] [∀ β, NeZero (q β)] (hEmbEq : ∀ α, q (emb α) = q₀ α)
    {a : Nat.Primes → σ₀ → ℕ → ℝ → ℝ≥0} (ha : ZeroEstimates.HasUniformProfileBounds ω S n a) (hσ : (Fintype.card σ : ℝ) ≤ S) {B e : ℝ}
    (h : w.Has2 ω S n a q₀ B e) : w.Has2 ω S n (fun P => Function.extend emb (a P) 0) q B e := by
  classical
  obtain rfl : q₀ = fun α => q (emb α) := funext fun α => (hEmbEq α).symm
  intro X hX
  have hX' : Uniform2 (fun o α => X (emb α) o) := nondegenerate_of_injective_reindex q emb emb.injective X hX
  have h1 := h (fun α => X (emb α)) hX'
  let τ := {b : σ // b ∈ (Set.range emb)ᶜ}
  have h2 := Setup2.HasWeightedApprox.sum_elim_zero_weights ha h1 (fun x : τ => lift2 (X x.1))
  let eq : σ₀ ⊕ τ ≃ σ :=
    (Equiv.sumCongr (Equiv.ofInjective emb emb.injective) (Equiv.refl τ)).trans (Equiv.Set.sumCompl _)
  have hEqInl : ∀ α, eq (Sum.inl α) = emb α := fun α => rfl
  have hEqInr : ∀ x : τ, eq (Sum.inr x) = x.1 := fun x => rfl
  have hcard : (Fintype.card (σ₀ ⊕ τ) : ℝ) ≤ S := by rw [Fintype.card_congr eq]; exact hσ
  have hst : ZeroEstimates.HasUniformProfileBounds ω S n (fun P => Sum.elim (a P) (0 : τ → ℕ → ℝ → ℝ≥0)) := by
    refine ⟨fun P hP => ⟨?_, ?_⟩, hcard, ha.2.2⟩
    · rintro (α | x)
      · exact (ha.1 P hP).1 α
      · exact ZeroEstimates.isDecreasingProfile_zero n
    · rintro (α | x) m μ
      · exact (ha.1 P hP).2 α m μ
      · have : (0 : ℝ) ≤ S := le_trans (Nat.cast_nonneg _) hcard
        simpa using this
  have h3 := Setup2.HasWeightedApprox.reindex3 hst h2 eq
  have e1 : (fun P => Sum.elim (a P) (0 : τ → ℕ → ℝ → ℝ≥0) ∘ eq.symm) =
      fun P => Function.extend emb (a P) 0 := by
    funext P β
    obtain ⟨x, rfl⟩ := eq.surjective β
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    rcases x with α | x
    · rw [hEqInl, emb.injective.extend_apply]; rfl
    · rw [hEqInr, Function.extend_apply']
      · rfl
      · rintro ⟨α, hα⟩
        exact x.2 ⟨α, hα⟩
  have e2 : (Sum.elim (fun α => lift2 (X (emb α))) (fun x : τ => lift2 (X x.1))) ∘ eq.symm = fun β => lift2 (X β) := by
    funext β
    obtain ⟨x, rfl⟩ := eq.surjective β
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    rcases x with α | x
    · rw [hEqInl]; rfl
    · rw [hEqInr]; rfl
  rw [e1, e2] at h3
  exact h3

end ZetaTheory.GridApproximation.ProfileZeroExtension
