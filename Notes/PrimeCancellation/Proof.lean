import P.Arithmetic.Q.QuantitativeSyzygyAndIdealMembershipStatements
import P.Vojta.G.GrowthIterationAndJumpClosure

open Matrix
open scoped Nat

namespace PrimeCancellation

variable {R μ ι : Type*} [CommRing R] [Fintype ι]

/-- Every vector that `A` kills modulo `p` is congruent to a vector that `A` kills exactly. -/
def KernelLifts (A : Matrix μ ι R) (p : ℕ) : Prop :=
  ∀ x, (∀ m, (p : R) ∣ (A *ᵥ x) m) → ∃ y, A *ᵥ y = 0 ∧ ∀ i, (p : R) ∣ x i - y i

/-- A solution for `p • b` can always be traded for a solution for `b`. -/
def Cancels (A : Matrix μ ι R) (p : ℕ) : Prop :=
  ∀ b, (∃ x, A *ᵥ x = p • b) → ∃ x, A *ᵥ x = b

-- Project 01 · P.M11602 · lines 37–48 · adapted
-- Subtract the kernel vector, then divide by `p`. The converse is not in the source.
theorem cancels_iff (A : Matrix μ ι R) {p : ℕ} (regular : IsLeftRegular (p : R)) :
    Cancels A p ↔ KernelLifts A p := by
  constructor
  · intro cancel x small
    choose b hb using small
    obtain ⟨z, hz⟩ := cancel b ⟨x, funext fun m => by simp [hb]⟩
    refine ⟨x - p • z, ?_, fun i => ⟨z i, by simp⟩⟩
    rw [mulVec_sub, mulVec_smul, hz]
    exact funext fun m => by simp [hb]
  · rintro lift b ⟨x, hx⟩
    obtain ⟨y, kernel, close⟩ := lift x fun m => ⟨b m, by simp [hx]⟩
    choose z hz using close
    have split : x - y = p • z := funext fun i => by simp [hz]
    refine ⟨z, funext fun m => regular ?_⟩
    have scaled : p • (A *ᵥ z) = p • b := by
      rw [← mulVec_smul, ← split, mulVec_sub, kernel, sub_zero, hx]
    simpa using congrFun scaled m

-- Project 01 · P.M11602 · lines 50–72 · adapted
-- Cancel the primes above `N` and absorb every other prime into a factor `N!`.
theorem factorial_solution (A : Matrix μ ι R) (N : ℕ)
    (cancel : ∀ p : ℕ, p.Prime → N < p → Cancels A p) {n : ℕ} (hn : n ≠ 0) (b : μ → R)
    (solution : ∃ x, A *ᵥ x = n • b) : ∃ (a : ℕ) (x : ι → R), A *ᵥ x = N ! ^ a • b := by
  induction n using induction_on_primes generalizing b with
  | zero => exact absurd rfl hn
  | one => exact ⟨0, by simpa using solution⟩
  | prime_mul p n hp ih =>
    have hn : n ≠ 0 := right_ne_zero_of_mul hn
    by_cases large : N < p
    · exact ih hn b (cancel p hp large _ (by simpa [mul_smul] using solution))
    · obtain ⟨a, x, hx⟩ := ih hn (p • b) (by rwa [mul_comm, mul_smul] at solution)
      obtain ⟨c, hc⟩ := hp.dvd_factorial.2 (not_lt.1 large)
      refine ⟨a + 1, c • x, ?_⟩
      rw [mulVec_smul, hx, smul_smul, smul_smul, pow_succ]
      congr 1
      calc c * N ! ^ a * p = N ! ^ a * (p * c) := by ring
        _ = N ! ^ a * N ! := by rw [← hc]

end PrimeCancellation

open ArithmeticCore.Specialization12 ArithmeticCore.V.Vojta MvPolynomial PrimeCancellation

-- Project 01 · P.M11602 · lines 14–36 · adapted
-- An integral matrix `B` that generates the kernel modulo `p` supplies the lifts.
theorem PrimeCancellation.lifts {G : ℕ → ℕ}
    (syzygies : IntegralSyzygyStatement G fun Λ _ => IsField Λ) {g : ℕ} {σ μ ι : Type}
    [Fintype σ] [Fintype μ] [Fintype ι] {A : Matrix μ ι (MvPolynomial σ ℤ)} (hA : Small2 g A)
    {p : ℕ} (hp : p.Prime) (large : G g < p) : KernelLifts A p := by
  intro x small
  have := Fact.mk hp
  have divides (f : MvPolynomial σ ℤ) : (p : MvPolynomial σ ℤ) ∣ f ↔ castPoly2 (ZMod p) f = 0 := by
    simpa using C_dvd_iff_map_hom_eq_zero (Int.castRingHom (ZMod p)) (p : ℤ)
      (fun r => ZMod.intCast_zmod_eq_zero_iff_dvd r p) f
  obtain ⟨m, B, -, product, generates⟩ := syzygies g σ μ ι A hA
  have unit : IsUnit ((G g)! : ZMod p) := by
    rw [isUnit_iff_ne_zero, Ne, ZMod.natCast_eq_zero_iff, hp.dvd_factorial]
    omega
  obtain ⟨z, hz⟩ := generates (ZMod p) (Field.toIsField _) unit (castPoly2 (ZMod p) ∘ x)
    (funext fun j => by rw [← RingHom.map_mulVec]; exact (divides _).1 (small j))
  choose w hw using fun i => map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective (z i)
  refine ⟨B *ᵥ w, by rw [mulVec_mulVec, product, zero_mulVec], fun i => (divides _).2 ?_⟩
  rw [map_sub, RingHom.map_mulVec, show castPoly2 (ZMod p) ∘ w = z from funext hw, hz]
  exact sub_self _

-- Project 01 · P.M11602 · lines 74–80 · adapted
theorem PrimeCancellation.source : TorsionFromFieldSyzygy := by
  intro G G' lift syzygies g σ μ ι _ _ _ A hA n b hn solution
  have regular {p : ℕ} (hp : p.Prime) : IsLeftRegular (p : MvPolynomial σ ℤ) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (Nat.cast_ne_zero.2 hp.ne_zero)
  obtain ⟨a, x, hx⟩ := factorial_solution A (G g) (fun p hp large =>
    (cancels_iff A (regular hp)).2 (lifts syzygies hA hp large)) hn b solution
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial (lift.le (i := 1) (by simp) (by norm_num) : G g ≤ G' g)
  exact ⟨a, c ^ a • x, by rw [mulVec_smul, hx, smul_smul, hc, mul_pow, mul_comm]⟩
