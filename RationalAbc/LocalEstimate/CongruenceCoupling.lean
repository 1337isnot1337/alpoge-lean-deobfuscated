import RationalAbc.LocalEstimate.CongruencePath
import RationalAbc.SingleExchange

/-!
# Transporting a coupling along the path shear

Project 11, P.M66921:128–164 at first multiplier one.
The update adds a multiple of row γ to the distinct row α. The inverse
update subtracts that multiple. Both preserve uniformity and retain
agreement of all labels at every outcome where they already agreed.
-/

noncomputable section
namespace RationalAbcReading.LocalGeometry.PrimeCosts.Congruence
open Preliminary Preliminary.Selection Preliminary.ResidueSampling

variable {A : ArithmeticData} {σ : Type} [Fintype σ] [DecidableEq σ]
  {α γ : σ} {Z : σ → A.Ω → ℤ} {p : ℝ} {q : ℕ} [NeZero q]
  {E : σ → A.Ω → ZMod q}

-- P.M55885:42–43. Casting x modulo ℓⁿ then reducing modulo ℓ gives x modulo ℓ.
theorem residue_integer {ℓ : ℕ} [NeZero ℓ] {n : ℕ} (hn : 0 < n) (x : ℤ) :
    Exchange.residue ℓ (x : ZMod (ℓ ^ n)) = (x : ZMod ℓ) := by
  rw [Exchange.residue, ZMod.natCast_val, ZMod.cast_intCast (dvd_pow_self ℓ hn.ne')]

/-- The updated integer tuple is written as `undo Z α γ (-m)`
because `undo` subtracts its argument times row γ. -/
theorem coupled_add (h : fromArithmetic A = Coordinates.experiment) (ne : α ≠ γ)
    (m : ℤ) (hE : A.coupled q Z E p) :
    A.coupled q (undo Z α γ (-m))
      (Function.update E α fun ω => E α ω + (m : ZMod q) * E γ ω) p := by
  have mono : ∀ U V : A.Ω → Prop, (∀ ω, U ω → V ω) → A.probability U ≤ A.probability V := by
    change ∀ U V : (fromArithmetic A).Ω → Prop, (∀ ω, U ω → V ω) →
      (fromArithmetic A).probability U ≤ (fromArithmetic A).probability V
    rw [h]
    exact fun _ _ => Coordinates.probability_mono
  refine ⟨?_, le_trans (mono _ _ ?_) hE.2⟩
  · simpa only [one_mul] using
      Exchange.uniform_update (localComposition_of_coordinates h) hE.1 ne isUnit_one (m : ZMod q)
  · rintro ω ⟨δ, bad⟩
    by_contra good
    have same : ∀ i, E i ω = (Z i ω : ZMod q) := fun i => of_not_not fun hi => good ⟨i, hi⟩
    apply bad
    by_cases hδ : δ = α <;> simp [undo, hδ, same]

/-- After subtracting m times row γ, every coupling comes from
a coupling of the original tuple with the same failure threshold.
This is the inverse used for the exchange estimate. -/
theorem coupled_preimage (h : fromArithmetic A = Coordinates.experiment) (ne : α ≠ γ)
    (m : ℤ) (hE : A.coupled q (undo Z α γ m) E p) :
    ∃ E₀, A.coupled q Z E₀ p ∧
      E = Function.update E₀ α fun ω => E₀ α ω + ((-m : ℤ) : ZMod q) * E₀ γ ω := by
  have inv : undo (undo Z α γ m) α γ (-m) = Z := by
    funext δ ω
    by_cases hδ : δ = α
    · subst δ
      simp [undo, ne.symm]
    · simp [undo, hδ]
  have prior := coupled_add h ne m hE
  rw [inv] at prior
  refine ⟨_, prior, ?_⟩
  funext δ ω
  by_cases hδ : δ = α
  · subst δ
    simp [ne.symm]
  · simp [hδ]

end RationalAbcReading.LocalGeometry.PrimeCosts.Congruence
