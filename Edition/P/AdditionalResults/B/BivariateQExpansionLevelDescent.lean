/- Reading edition
Proves uniqueness for vanishing double q-series and reduces separately
translation-invariant expansions to level one by selecting the appropriate coefficient
residue classes.
-/

module
public import P.AdditionalResults.Q.QExpansionArithmeticAndUniqueness
import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section

namespace ModularForm

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups

variable {A : Type*} [CommRing A] [Algebra A ℂ]

private lemma bivariate_q_coeff_zero_of_hasSum_zero {N : ℕ} (hN : 0 < N) {d : ℕ → ℕ → ℂ}
    (hd : ∀ τ σ : ℍ, HasSum (fun p : ℕ × ℕ ↦ d p.1 p.2 * qParam N τ ^ p.1 * qParam N σ ^ p.2) 0)
    (m n : ℕ) : d m n = 0 := by
  have hQSeriesSummable : ∀ σ : ℍ, ∀ k, Summable (fun j ↦ d k j * qParam N σ ^ j) := by
    intro σ k
    have hs := (hd UpperHalfPlane.I σ).summable.prod_factor k
    have hT : qParam (N : ℝ) ((UpperHalfPlane.I : ℍ) : ℂ) ^ k ≠ 0 :=
      pow_ne_zero _ (qParam_ne_zero _)
    convert hs.mul_left (qParam (N : ℝ) ((UpperHalfPlane.I : ℍ) : ℂ) ^ k)⁻¹ using 1
    funext j
    field_simp
  have hcol : ∀ σ : ℍ, ∀ k, ∑' j, d k j * qParam N σ ^ j = 0 := by
    intro σ
    refine q_coeff_zero_of_hasSum_zero hN (d := fun k ↦ ∑' j, d k j * qParam N σ ^ j)
      (fun τ ↦ (hd τ σ).prod_fiberwise fun k ↦ ?_)
    convert (hQSeriesSummable σ k).hasSum.mul_left (qParam (N : ℝ) (τ : ℂ) ^ k) using 1
    · funext j
      ring
    · ring
  exact q_coeff_zero_of_hasSum_zero hN (d := d m)
    (fun σ ↦ by simpa [hcol σ m] using (hQSeriesSummable σ m).hasSum) n

theorem HasBiQExpansionWithPoles.level_one_of_translation_invariant {N a b : ℕ} {e : ℕ → ℕ → A} {f : ℍ → ℍ → ℂ} (hN : 0 < N)
    (hτ : ∀ τ σ, f (ModularGroup.T • τ) σ = f τ σ) (hσ : ∀ τ σ, f τ (ModularGroup.T • σ) = f τ σ)
    (he : HasBiQExpansionWithPoles N a b e f) :
    HasBiQExpansionWithPoles 1 (a / N) (b / N) (fun m n ↦ e (N * m + a % N) (N * n + b % N)) f := by
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℂ, ζ = Complex.exp (2 * Real.pi * Complex.I / N) := ⟨_, rfl⟩
  have hprim : IsPrimitiveRoot ζ N := hζ ▸ Complex.isPrimitiveRoot_exp N hN.ne'
  have hModEqOfPowEq : ∀ {k c : ℕ}, ζ ^ k = ζ ^ c → k % N = c % N := fun h ↦ by
    have hx := (hprim.isOfFinOrder hN.ne').pow_inj_mod.mp h
    rwa [← hprim.eq_orderOf] at hx
  have hCoeffZeroLeft : ∀ m n, m % N ≠ a % N → algebraMap A ℂ (e m n) = 0 := by
    intro m n hm
    have hd := bivariate_q_coeff_zero_of_hasSum_zero hN
      (d := fun m n ↦ algebraMap A ℂ (e m n) * (ζ ^ m - ζ ^ a)) (fun τ σ ↦ by
        have h1 := he (ModularGroup.T • τ) σ
        rw [qParam_T_smul, ← hζ, hτ] at h1
        have h2 := (he τ σ).mul_left (ζ ^ a)
        convert h1.sub h2 using 1
        · funext p
          rw [mul_pow]
          ring
        · rw [mul_pow]
          ring) m n
    rcases mul_eq_zero.mp hd with h | h
    · exact h
    · exact absurd (hModEqOfPowEq (sub_eq_zero.mp h)) hm
  have hCoeffZeroRight : ∀ m n, n % N ≠ b % N → algebraMap A ℂ (e m n) = 0 := by
    intro m n hn
    have hd := bivariate_q_coeff_zero_of_hasSum_zero hN
      (d := fun m n ↦ algebraMap A ℂ (e m n) * (ζ ^ n - ζ ^ b)) (fun τ σ ↦ by
        have h1 := he τ (ModularGroup.T • σ)
        rw [qParam_T_smul, ← hζ, hσ] at h1
        have h2 := (he τ σ).mul_left (ζ ^ b)
        convert h1.sub h2 using 1
        · funext p
          rw [mul_pow]
          ring
        · rw [mul_pow]
          ring) m n
    rcases mul_eq_zero.mp hd with h | h
    · exact h
    · exact absurd (hModEqOfPowEq (sub_eq_zero.mp h)) hn
  intro τ σ
  have hT : qParam (N : ℝ) (τ : ℂ) ≠ 0 := qParam_ne_zero _
  have hS : qParam (N : ℝ) (σ : ℂ) ≠ 0 := qParam_ne_zero _
  set g : ℕ × ℕ → ℕ × ℕ := fun p ↦ (N * p.1 + a % N, N * p.2 + b % N) with hg
  have hinj : Function.Injective g := fun p q h ↦ Prod.ext
    (by simpa [hg, hN.ne'] using congr_arg Prod.fst h)
    (by simpa [hg, hN.ne'] using congr_arg Prod.snd h)
  have hout : ∀ p ∉ Set.range g, algebraMap A ℂ (e p.1 p.2) * qParam (N : ℝ) (τ : ℂ) ^ p.1 *
      qParam (N : ℝ) (σ : ℂ) ^ p.2 = 0 := by
    rintro ⟨m, n⟩ hp
    by_cases hm : m % N = a % N
    · by_cases hn : n % N = b % N
      · refine absurd ⟨(m / N, n / N), ?_⟩ hp
        change (N * (m / N) + a % N, N * (n / N) + b % N) = (m, n)
        rw [← hm, ← hn, Nat.div_add_mod, Nat.div_add_mod]
      · simp [hCoeffZeroRight m n hn]
    · simp [hCoeffZeroLeft m n hm]
  have hsum := (hinj.hasSum_iff hout).mpr (he τ σ)
  rw [q_param_one_eq_pow5 hN, q_param_one_eq_pow5 hN, ← hasSum_mul_left_iff
    (mul_ne_zero (pow_ne_zero (a % N) hT) (pow_ne_zero (b % N) hS))]
  convert hsum using 1
  · funext p
    simp only [Function.comp_apply, hg]
    rw [pow_add, pow_add, pow_mul, pow_mul]
    ring
  · conv_rhs => rw [← Nat.div_add_mod a N, ← Nat.div_add_mod b N]
    rw [pow_add, pow_add, pow_mul, pow_mul]
    ring

end ModularForm
