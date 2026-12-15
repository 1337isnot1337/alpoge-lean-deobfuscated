/- Reading edition
Defines truncated character series of Witt vectors with integer coefficients, proves they
commute with ring maps, and shows that coefficient sequences multiplicative under Witt
addition exist via integral Artin–Hasse coefficients.
-/

module
public import P.CoordinateModels.W.WittPolynomialCoreDefinitions
import P.CoordinateModels.T.TruncatedWittExponentialAdditivityPart2

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

def wittCharacterSeries (c : ℕ → ℕ) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) (ν : S) : S :=
  ∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (p ^ n), (c i : S) * (ξ.coeff k * ν ^ p ^ k) ^ i

variable (p) in
structure IsWittCharacterSequence (c : ℕ → ℕ) : Prop where
  zero : c 0 = 1
  one : c 1 = 1
  add : ∀ (S : Type) [CommRing S], (p : S) = 0 → ∀ (n : ℕ) (ν : S), ν ^ p ^ n = 0 →
    ∀ ξ η : WittVector p S,
    wittCharacterSeries c n (ξ + η) ν = wittCharacterSeries c n ξ ν * wittCharacterSeries c n η ν

theorem map_witt_character_series (c : ℕ → ℕ) (n : ℕ) {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
    (ξ : WittVector p S) (ν : S) : f (wittCharacterSeries c n ξ ν) = wittCharacterSeries c n (WittVector.map f ξ) (f ν) := by
  simp only [wittCharacterSeries, map_prod, map_sum, map_mul, map_pow, map_natCast, WittVector.map_coeff]

theorem exists_witt_character_sequence : ∃ c, IsWittCharacterSequence p c := by
  obtain ⟨b, h0, h1, hBNorm⟩ := PadicLift.exists_integral_artinHasse_coeffs p
  refine ⟨fun i => (PadicInt.toZMod (b i)).val, by simp [h0, ZMod.val_one],
    by simp [h1, ZMod.val_one], fun S _ hS n ν hν ξ η => ?_⟩
  have := PadicLift.truncWittExp_add_of_nilpotent h0 (hBNorm n)
    ((ZMod.castHom (ringChar.dvd hS) S).comp PadicInt.toZMod) hν ξ η
  simpa [wittCharacterSeries, PadicLift.truncWittExp, ← ZMod.natCast_val] using this

end AuxiliaryTheory.CoordinateModels.WittPolynomials
