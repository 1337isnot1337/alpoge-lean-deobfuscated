import RationalAbc.LocalEstimate.WittSymbols
import RationalAbc.LocalEstimate.StepErrors
import RationalAbc.LocalEstimate.EmbeddedBlocks
import Mathlib.Algebra.CharP.Pi
/-!
# From symbols to a uniform defect bound and a bound for each integer

This is a conditional reduction of archive P.M62968:217–231 and
P.M90351:128–166. It uses the actual Witt vectors, block filtrations,
slot operators and scale C / p^D. The hypotheses below are the remaining
word and subspace calculations. We need them for just two index sets,
the set of pairs of Witt vectors and the one-point type.

The key observation is that symbols acting trivially up to uniform step
error form an additive subgroup. Thus testing products of m+1 defects with
sums nonzero at every index suffices for invariance modulo the ideal power.
The test on generators is an input here. It uses the geometric induction
in P.M62968:120–215. The passage to the ideal power uses P.M72738:92–113.
-/

noncomputable section
open Filter RationalAbcReading.Lifts
open MetricCone
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open Sampling ValuedSpace SlotTransport BlockSubmodule

namespace BlockLaws
variable {p m : ℕ} [Fact p.Prime] {κ : ℝ}
  {Ω : ValuedSpace.{0} (PrimeFieldClosure p)} {Z : BlockSubmodule p m → Ω.UnitFiltration}
  (X : BlockLaws m κ Z) {ι : Type}

-- Archive P.M90351:46–47. Read the Witt vector at one index.
abbrev wittAt (ξ : WittVector p (ι → PrimeFieldClosure p)) (i : ι) :=
  WittVector.map (Pi.evalRingHom (fun _ => PrimeFieldClosure p) i) ξ

/-- We allow any eval with these laws. P.M61821:19,96 uses the word
with the coefficients of χ on e₁, as in WordMotion. The proof uses the
integer law only on the one-point type, never in the defect bound. -/
structure SymbolAction (ι : Type) where
  eval : SymbolRing (ι → PrimeFieldClosure p) → ℕ → ι → Ω.UnitFiltration
  /-- P.M61821:30,98–99 and the zero twist in P.M90351:76,135. -/
  base : ∀ D i, eval 0 D i = (X.twistedPair 0).up
  /-- P.M61821:31,110–117, used on the one-point type in P.M90351:164–166. -/
  integer : ∀ z : ℤ, UniformStepError p (eval (z • symbolOf 1))
    (fun _ _ => (X.twistedPair z).up)
  /-- P.M61821:24–26,102–103. The same action translates every second summand. -/
  shift : ∀ ψ, ∃ u : ℕ → ι → valuePreservingAutos (Ω.Sub Unit),
    ∀ χ, UniformStepError p (fun D i => u D i • eval χ D i) (eval (ψ + χ))
  /-- P.M62968:210–215 with the bottom summand removed as at lines 229–231. -/
  product : ∀ s t : Fin (m + 1) → ι → PrimeFieldClosure p, (∀ j i, s j i + t j i ≠ 0) →
    UniformStepError p (eval (∏ j, additionDefect (s j) (t j))) (eval 0)
  /-- P.M90351:128–131, using the signed word at lines 49–72 and 107–122. -/
  slot : ∀ {h : ℤ}, 2 * h ≡ 1 [ZMOD (p : ℤ) ^ (m + 1)] →
    ∀ (ξ : WittVector p (ι → PrimeFieldClosure p)) χ,
    UniformStepError p (fun D i =>
      unitAction ((spectralCharacters Ω).slotAction X.twistedPair D (wittAt ξ i)) • eval χ D i)
      (eval (wittSymbol (m + 1) h ξ + χ))

namespace SymbolAction
variable {X} (E : X.SymbolAction ι)

/-- Translate a comparison by a common symbol. -/
theorem translate {χ χ' : SymbolRing (ι → PrimeFieldClosure p)}
    (h : UniformStepError p (E.eval χ) (E.eval χ')) (ψ : SymbolRing (ι → PrimeFieldClosure p)) :
    UniformStepError p (E.eval (ψ + χ)) (E.eval (ψ + χ')) := by
  obtain ⟨u, hu⟩ := E.shift ψ
  exact (hu χ).symm.trans ((h.smul u).trans (hu χ'))

/-- Archive P.M62968:217–231. The calculation at the bottom subspace
reduces to closure under translation, addition and negation. -/
theorem of_congruent {χ χ' : SymbolRing (ι → PrimeFieldClosure p)}
    (h : χ - χ' ∈ defectIdeal (ι → PrimeFieldClosure p) ^ (m + 1)) :
    UniformStepError p (E.eval χ) (E.eval χ') := by
  have fix : UniformStepError p (E.eval (χ - χ')) (E.eval 0) := by
    refine AddSubgroup.closure_induction
      (p := fun ψ _ => UniformStepError p (E.eval ψ) (E.eval 0))
      ?_ ?_ ?_ ?_ (mem_closure_of_defect_products m h)
    · rintro _ ⟨s, t, hst, rfl⟩
      exact E.product s t hst
    · exact .refl _
    · intro ψ ψ' _ _ hψ hψ'
      have step := E.translate hψ' ψ
      rw [add_zero] at step
      exact step.trans hψ
    · intro ψ _ hψ
      have step := E.translate hψ (-ψ)
      rw [neg_add_cancel, add_zero] at step
      exact step.symm
  have step := E.translate fix χ'
  rwa [add_comm χ', sub_add_cancel, add_zero] at step

-- Archive P.M90351:15–18,27–28.
private theorem exists_half (hp : p ≠ 2) (n : ℕ) : ∃ h : ℤ, 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n] := by
  obtain ⟨k, hk⟩ : Odd ((p : ℤ) ^ n) := ((Fact.out : p.Prime).odd_of_ne_two hp).natCast.pow
  refine ⟨k + 1, Int.modEq_iff_dvd.2 ⟨-1, ?_⟩⟩
  rw [hk]
  ring

private theorem perfectFunctions (p : ℕ) [Fact p.Prime] (ι : Type) :
    PerfectRing (ι → PrimeFieldClosure p) p :=
  ⟨(PerfectRing.bijective_frobenius (R := PrimeFieldClosure p) (p := p)).comp_left⟩

variable {h : ℤ} (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ (m + 1)])

include hh in
private theorem at_zero (ξ : WittVector p (ι → PrimeFieldClosure p)) :
    UniformStepError p (fun D i =>
      unitAction ((spectralCharacters Ω).slotAction X.twistedPair D (wittAt ξ i)) •
        (X.twistedPair 0).up) (E.eval (wittSymbol (m + 1) h ξ)) := by
  simpa only [E.base, add_zero] using E.slot hh ξ 0

include E hh in
private theorem add [Nonempty ι] (hp : p ≠ 2)
    (ξ ε : WittVector p (ι → PrimeFieldClosure p)) :
    UniformStepError p (fun D i =>
      unitAction ((spectralCharacters Ω).slotAction X.twistedPair D (wittAt (ξ + ε) i)) •
        (X.twistedPair 0).up)
      fun D i => unitAction ((spectralCharacters Ω).slotAction X.twistedPair D (wittAt ξ i)) •
        unitAction ((spectralCharacters Ω).slotAction X.twistedPair D (wittAt ε i)) •
        (X.twistedPair 0).up := by
  have := perfectFunctions p ι
  exact ((E.at_zero hh (ξ + ε)).trans (E.of_congruent (wittSymbol_add_sub_mem hp hh ξ ε))).trans
    ((((E.at_zero hh ε).smul _).trans (E.slot hh ξ _)).symm)

/-- P.M90351:146–157. Taking pairs as the index set produces one error
constant valid for all Witt vectors at once. -/
theorem defect_bound
    (P : X.SymbolAction (WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p)))
    (hp : p ≠ 2) : ∃ c : ℝ, ∀ᶠ D in atTop,
      ∀ q : WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p),
      let U := (spectralCharacters Ω).slotAction X.twistedPair D
      MovesSteps ((U q.2)⁻¹ * (U q.1)⁻¹ * U (q.1 + q.2))
        (X.twistedPair 0).up (X.twistedPair 0).up (c / (p : ℝ) ^ D) := by
  obtain ⟨a, ha⟩ := exists_half hp (m + 1)
  let ξ : WittVector p (WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p) → PrimeFieldClosure p) :=
    WittVector.mk p fun j q => q.1.coeff j
  let ε : WittVector p (WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p) → PrimeFieldClosure p) :=
    WittVector.mk p fun j q => q.2.coeff j
  have hξ : ∀ q, wittAt ξ q = q.1 := fun q => WittVector.ext fun _ => rfl
  have hε : ∀ q, wittAt ε q = q.2 := fun q => WittVector.ext fun _ => rfl
  have hsum : ∀ q, wittAt (ξ + ε) q = q.1 + q.2 := fun q => by
    rw [← hξ, ← hε]
    exact map_add _ _ _
  have key := (P.add ha hp ξ ε).smul fun D q =>
    unitAction (((spectralCharacters Ω).slotAction X.twistedPair D q.2)⁻¹ *
      ((spectralCharacters Ω).slotAction X.twistedPair D q.1)⁻¹)
  simp only [hξ, hε, hsum, ← mul_smul, ← map_mul] at key
  obtain ⟨c, hc⟩ := key
  refine ⟨c, hc.mono fun D hD q => ?_⟩
  unfold MovesSteps
  apply stepError_unitAction_iff.mp
  simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, map_one, one_smul] using hD q

/-- P.M90351:160–166. The bound here may depend on the chosen integer. -/
theorem integer_bound (P : X.SymbolAction Unit) (hp : p ≠ 2) (r : ℤ) :
    ∃ c : ℝ, ∀ᶠ D in atTop,
      MovesSteps ((spectralCharacters Ω).slotAction X.twistedPair D r)
        (X.twistedPair 0).up (X.twistedPair r).up (c / (p : ℝ) ^ D) := by
  obtain ⟨a, ha⟩ := exists_half hp (m + 1)
  have := perfectFunctions p Unit
  have key := (P.at_zero ha (r : WittVector p (Unit → PrimeFieldClosure p))).trans
    (P.of_congruent (wittSymbol_intCast_sub_mem hp ha r))
  obtain ⟨c, hc⟩ := key.trans (P.integer r)
  refine ⟨c, hc.mono fun D hD => ?_⟩
  unfold MovesSteps
  apply stepError_unitAction_iff.mp
  simpa only [wittAt, map_intCast] using hD ()

end SymbolAction

/-- Package the two estimates. BlockLaws.motion in EmbeddedBlocks later
uses BlockMotion.ofResidues to obtain uniformity over ℤ (P.M90351:168–176). -/
theorem motionBoundsOfSymbols
    (pairs : X.SymbolAction (WittVector p (PrimeFieldClosure p) × WittVector p (PrimeFieldClosure p)))
    (singlePoint : X.SymbolAction Unit) : X.MotionBounds :=
  ⟨pairs.defect_bound, singlePoint.integer_bound⟩

end BlockLaws
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
end
