/- Reading edition
Constructs a recursive-modulus parameter structure matching prescribed prime-power bounds,
multipliers, and basis law whose joint tuple of random variables is independent of any
given local variable.
-/

module
public import P.ZeroEstimates.R.RecursiveModulusLiftSetup

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace ChainGluingData
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ}

theorem exists_nondegenerate_indep (q₀ : Nat.Primes) (e n N B₀ R' : ℕ) [NeZero B₀] [NeZero R'] (π : ℕ → 𝓞 L) (lowerScale : ℝ)
    (law : IntegralBasisBounds2 b c) (he : 1 ≤ e) (hLowerNonneg2 : 1 ≤ lowerScale) (hπ : ∀ k, NumberField.house (π k : L) ≤ lowerScale)
    (hu : c ^ 4 * lowerScale ≤ (((q₀ : ℕ) ^ e : ℕ) : ℝ))
    (hB : c ^ 4 * lowerScale * (((q₀ : ℕ) ^ (2 * e * n) * R' : ℕ) : ℝ) ≤ (B₀ : ℝ)) (hdvd : (q₀ : ℕ) ^ e ∣ B₀)
    {Δ : Type} (Z₀ : SampleDomain → Δ) (hLocZ5 : Loc Z₀) :
    ∃ G : ChainGluingData b c, G.q₀ = q₀ ∧ G.e = e ∧ G.n = n ∧ G.N = N ∧ G.B₀ = B₀ ∧ G.R' = R' ∧ G.π = π ∧ G.lowerScale = lowerScale ∧
      Indep (fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω, fun j : Fin G.N => (G.modulus5 j ω, G.baseCondition3 j ω)))
        Z₀ := by
  classical
  have hq : ∀ m : ℕ, NeZero ((q₀ : ℕ) ^ m * B₀) :=
    fun m => ⟨Nat.mul_ne_zero (pow_ne_zero _ q₀.2.ne_zero) (NeZero.ne _)⟩
  have : NeZero ((q₀ : ℕ) ^ (2 * e * n) * R') :=
    ⟨Nat.mul_ne_zero (pow_ne_zero _ q₀.2.ne_zero) (NeZero.ne _)⟩
  have : ∀ k : Fin n, NeZero ((q₀ : ℕ) ^ (e + 2 * e * (n - k - 1)) * B₀) := fun k => hq _
  obtain ⟨E, hE, hi⟩ := AuxiliaryTheory.PrimeCoordinates.exists_nondegenerate_indep
    (((k : Fin n) → ResidueVector D ((q₀ : ℕ) ^ (e + 2 * e * (n - k - 1)) * B₀)) × ResidueVector D B₀ ×
      ResidueVector D ((q₀ : ℕ) ^ (2 * e * n) * R') × (Fin N → ResidueVector D ((q₀ : ℕ) ^ (2 * e * n) * R') × ResidueVector D B₀)) hLocZ5
  let G : ChainGluingData b c :=
    { q₀ := q₀, e := e, n := n, N := N, B₀ := B₀, R' := R', π := π, lowerScale := lowerScale, law := law,
      hECondition3 := he, hOneLeLowerScale := hLowerNonneg2, houseBound3 := hπ, le_u := hu, hScaleProductLeBZero := hB, hQZeroPowDvdBZero := hdvd,
      X := fun k ω => if h : k < n then (E ω).1 ⟨k, h⟩ else 0
      Z := fun ω => (E ω).2.1
      R := fun ω => (E ω).2.2.1
      modulus5 := fun j ω => if h : j < N then ((E ω).2.2.2 ⟨j, h⟩).1 else 0
      baseCondition3 := fun j ω => if h : j < N then ((E ω).2.2.2 ⟨j, h⟩).2 else 0
      exists_uniform_multiplier_of_lifts := by
        have key : (fun ω => ((fun k : Fin n => if h : (k : ℕ) < n then (E ω).1 ⟨k, h⟩ else 0), (E ω).2.1,
            (E ω).2.2.1, fun j : Fin N => ((if h : (j : ℕ) < N then ((E ω).2.2.2 ⟨j, h⟩).1 else 0),
              if h : (j : ℕ) < N then ((E ω).2.2.2 ⟨j, h⟩).2 else 0))) = E := by
          funext ω
          simp
        rw [key]
        exact hE }
  refine ⟨G, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have key : (fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω,
      fun j : Fin G.N => (G.modulus5 j ω, G.baseCondition3 j ω))) = E := by
    funext ω
    simp [G]
  rw [key]
  exact hi

end ChainGluingData
end ZeroEstimates.Field
