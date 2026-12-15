/- Reading edition
Collects elementary real inequalities bounding products of powers by a single power of T
or q, and shows that valid parameters assemble into a scaling structure.
-/

module
public import P.AuxiliaryBounds.E.ExponentialGridApproximationData

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
namespace ZeroEstimates

theorem polynomial_terms_le_T_pow {c c' exponent20 : ℕ} {u T E width10 ℓ : ℝ} (hu0 : 0 ≤ u) (hULeT3 : u ≤ T) (hT : 4 ≤ T)
    (hENonneg : 0 ≤ E) (hELeT : E ≤ T) (hWidthNonneg2 : 0 ≤ width10) (hWidthLeT : width10 ≤ T) (hEllNonneg : 0 ≤ ℓ) (hEllPowLe2 : ℓ ^ c ≤ T) :
    2 * u ^ c' * (u ^ 2 * (T ^ exponent20 * E * u ^ c)) * width10 + u ^ c' * (u ^ 2 * (T ^ exponent20 * E * u ^ c)) * ℓ ^ c +
      u ^ c' * u * (u * (T ^ exponent20 * E * u ^ c)) * ℓ ^ c ≤ T ^ (c' + exponent20 + c + 5) := by
  have hTPos : 0 < T := by linarith
  have hUPowCPrimeLe : u ^ c' ≤ T ^ c' := pow_le_pow_left₀ hu0 hULeT3 c'
  have hUPowCLe : u ^ c ≤ T ^ c := pow_le_pow_left₀ hu0 hULeT3 c
  have hUSqLeTSq : u ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hu0 hULeT3 2
  have hEllPowCNonneg : 0 ≤ ℓ ^ c := pow_nonneg hEllNonneg c
  calc _ ≤ 2 * T ^ c' * (T ^ 2 * (T ^ exponent20 * T * T ^ c)) * T +
        T ^ c' * (T ^ 2 * (T ^ exponent20 * T * T ^ c)) * T + T ^ c' * T * (T * (T ^ exponent20 * T * T ^ c)) * T := by
        gcongr
    _ = 4 * T ^ (c' + exponent20 + c + 4) := by ring
    _ ≤ T * T ^ (c' + exponent20 + c + 4) := mul_le_mul_of_nonneg_right hT (pow_pos hTPos _).le
    _ = T ^ (c' + exponent20 + c + 5) := by ring

theorem c_mul_term_le_beta_T {c a : ℕ} {u T β E : ℝ} (hu : 2 * (c : ℝ) ≤ u) (hu0 : 0 < u) (hβ : 0 ≤ β)
    (hENonneg : 0 ≤ E) (hE : E ≤ 2 * u ^ a) (hT : u ^ (a + c + 2) ≤ T) :
    (c : ℝ) * (u * (β * E * u ^ c)) ≤ β * T := by
  have h1 : 2 * (c : ℝ) * u ^ (a + c + 1) ≤ u ^ (a + c + 2) := by
    have := mul_le_mul_of_nonneg_left hu (pow_pos hu0 (a + c + 1)).le
    rw [pow_succ u (a + c + 1)]; linarith
  calc (c : ℝ) * (u * (β * E * u ^ c)) ≤ (c : ℝ) * (u * (β * (2 * u ^ a) * u ^ c)) := by gcongr
    _ = β * (2 * (c : ℝ) * u ^ (a + c + 1)) := by ring
    _ ≤ β * T := mul_le_mul_of_nonneg_left (h1.trans hT) hβ

theorem sq_E_mul_sq_le_pow {a : ℕ} {u E : ℝ} (hu : 2 ≤ u) (hENonneg : 0 ≤ E) (hE : E ≤ 2 * u ^ a) :
    (E * u ^ 2) ^ 2 ≤ u ^ (2 * a + 6) := by
  have hu0 : 0 < u := by linarith
  have h4 : (4 : ℝ) ≤ u ^ 2 := by nlinarith
  calc (E * u ^ 2) ^ 2 ≤ (2 * u ^ a * u ^ 2) ^ 2 := by gcongr
    _ = 4 * u ^ (2 * a + 4) := by ring
    _ ≤ u ^ 2 * u ^ (2 * a + 4) := mul_le_mul_of_nonneg_right h4 (pow_pos hu0 _).le
    _ = u ^ (2 * a + 6) := by ring

theorem mul_le_pow_of_T_pow_eq {B W M : ℕ} {T u q Y X : ℝ} (hTGeOne : 1 ≤ T) (hu0 : 0 ≤ u) (hq : u ≤ q)
    (hY : Y ≤ T ^ B) (hPowEq16 : T ^ (B + W) = u ^ M) (hXNonneg7 : 0 ≤ X) (hX : X ≤ T ^ W) : Y * X ≤ q ^ M := by
  calc Y * X ≤ T ^ B * T ^ W := mul_le_mul hY hX hXNonneg7 (pow_nonneg (by linarith) _)
    _ = u ^ M := by rw [← pow_add, hPowEq16]
    _ ≤ q ^ M := pow_le_pow_left₀ hu0 hq M

theorem pow_mul_le_pow_of_T_pow_eq {B W M k n : ℕ} {T u q Y X : ℝ} (hTGeOne : 1 ≤ T) (hu0 : 0 ≤ u) (hq : u ≤ q)
    (hOneLeQ4 : 1 ≤ q) (hYNonneg : 0 ≤ Y) (hY : Y ≤ T ^ B) (hPowEq16 : T ^ (B + W) = u ^ M) (hXNonneg7 : 0 ≤ X)
    (hX : X ≤ (T ^ W) ^ (n + 1)) (hk : M * (n + 1) ≤ k) : Y ^ n * X ≤ q ^ k := by
  have hYPowLeTPowSucc : Y ^ n ≤ (T ^ B) ^ (n + 1) :=
    (pow_le_pow_left₀ hYNonneg hY n).trans (pow_le_pow_right₀ (one_le_pow₀ hTGeOne) (Nat.le_succ n))
  calc Y ^ n * X ≤ (T ^ B) ^ (n + 1) * (T ^ W) ^ (n + 1) :=
        mul_le_mul hYPowLeTPowSucc hX hXNonneg7 (pow_nonneg (pow_nonneg (by linarith) _) _)
    _ = (u ^ M) ^ (n + 1) := by rw [← mul_pow, ← pow_add, hPowEq16]
    _ ≤ (q ^ M) ^ (n + 1) := pow_le_pow_left₀ (pow_nonneg hu0 _) (pow_le_pow_left₀ hu0 hq M) _
    _ = q ^ (M * (n + 1)) := (pow_mul _ _ _).symm
    _ ≤ q ^ k := pow_le_pow_right₀ hOneLeQ4 hk

theorem exists_scaling_of_params (ω : PrimeWeights2) {n : ℕ} {T e τ G lo Y : ℝ} (hw : ω.SupportedIn lo Y) (hn : 1 ≤ n)
    (hNLogLe5 : n * Real.log Y ≤ T) (hT : 100 ≤ T) (hTLeG : T ≤ G) (he : 0 < e) (hELe11 : e ≤ 1 / T) (hτ : 0 < τ)
    (hTauLe : τ ≤ (e / T) ^ 4) (hΛ : (G / e) ^ 20 ≤ ω.Λ) :
    ∃ sc : InfiniteDepthScaling, sc.ω = ω ∧ sc.n = n ∧ sc.T = T ∧ sc.e = e ∧ sc.τ = τ ∧ sc.G = G ∧ sc.lo = lo ∧ sc.Y = Y :=
  ⟨⟨ω, n, T, e, τ, G, lo, Y, hw, hn, hNLogLe5, hT, hTLeG, he, hELe11, hτ, hTauLe, hΛ⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ZeroEstimates
