/- Reading edition
Defines when a function on ℍ has a shifted q-expansion with coefficients in a subring A of
ℂ, and shows such functions contain constants and form a subring under addition, negation
and multiplication.
-/

module
public import P.Consequences.A.AbsoluteConvergenceAndQSeriesProductsPart3

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups
def HasSubringQExpansion (A : Subring ℂ) (n : ℕ) (f : ℍ → ℂ) : Prop :=
  ∃ (K : ℕ) (β : ℕ → ℂ), (∀ k, β k ∈ A) ∧
    ∀ τ : ℍ, HasSum (fun k => β k * qParam n τ ^ k) (qParam n τ ^ K * f τ)

private theorem hasSum_shift_coeffs {β : ℕ → ℂ} {x S : ℂ} (M : ℕ)
    (h : HasSum (fun k => β k * x ^ k) S) :
    HasSum (fun k => (if M ≤ k then β (k - M) else 0) * x ^ k) (x ^ M * S) := by
  have hinj : Function.Injective (fun k : ℕ => k + M) := add_left_injective M
  rw [← hinj.hasSum_iff]
  · convert h.mul_left (x ^ M) using 1
    ext k
    simp only [Function.comp_apply, le_add_iff_nonneg_left, zero_le, ite_true,
      Nat.add_sub_cancel, pow_add]
    ring
  · intro k hk
    have hMk : ¬ M ≤ k := fun hle => hk ⟨k - M, Nat.sub_add_cancel hle⟩
    simp [hMk]

private theorem shifted_coeff_mem_subring {A : Subring ℂ} {β : ℕ → ℂ} (hβ : ∀ k, β k ∈ A) (M k : ℕ) :
    (if M ≤ k then β (k - M) else 0) ∈ A := by
  split_ifs
  · exact hβ _
  · exact A.zero_mem

theorem hasSubringQExpansion_of_expansion {A : Subring ℂ} {n N : ℕ} {f : ℍ → ℂ} {β : ℕ → ℂ}
    (hβ : ∀ k, β k ∈ A) (h : HasShiftedQExpansion n N f β) : HasSubringQExpansion A n f := by
  exact ⟨N, β, hβ, h.2⟩

theorem hasSubringQExpansion_const {A : Subring ℂ} (n : ℕ) {a : ℂ} (ha : a ∈ A) :
    HasSubringQExpansion A n fun _ => a := by
  refine ⟨0, fun k => if k = 0 then a else 0, fun k => ?_, fun τ => ?_⟩
  · dsimp only
    split_ifs
    · exact ha
    · exact A.zero_mem
  · convert hasSum_single (f := fun k => (if k = 0 then a else 0) * qParam n τ ^ k) 0
      (fun k hk => by simp [hk]) using 1
    simp

theorem HasSubringQExpansion.add {A : Subring ℂ} {n : ℕ} {f g : ℍ → ℂ} (hf : HasSubringQExpansion A n f)
    (hg : HasSubringQExpansion A n g) : HasSubringQExpansion A n (f + g) := by
  obtain ⟨K₁, β, hβ, hf⟩ := hf
  obtain ⟨K₂, γ, hγ, hg⟩ := hg
  refine ⟨K₁ + K₂, fun k => (if K₂ ≤ k then β (k - K₂) else 0) + (if K₁ ≤ k then γ (k - K₁) else 0),
    fun k => A.add_mem (shifted_coeff_mem_subring hβ K₂ k) (shifted_coeff_mem_subring hγ K₁ k), fun τ => ?_⟩
  convert (hasSum_shift_coeffs K₂ (hf τ)).add (hasSum_shift_coeffs K₁ (hg τ)) using 1
  · ext k
    ring
  · simp only [Pi.add_apply, pow_add]
    ring

theorem HasSubringQExpansion.neg2 {A : Subring ℂ} {n : ℕ} {f : ℍ → ℂ} (hf : HasSubringQExpansion A n f) :
    HasSubringQExpansion A n (-f) := by
  obtain ⟨K, β, hβ, hf⟩ := hf
  refine ⟨K, fun k => -β k, fun k => A.neg_mem (hβ k), fun τ => ?_⟩
  convert (hf τ).neg using 1
  · ext k
    ring
  · simp only [Pi.neg_apply]
    ring

theorem HasSubringQExpansion.mul {A : Subring ℂ} {n : ℕ} (hn : 0 < n) {f g : ℍ → ℂ}
    (hf : HasSubringQExpansion A n f) (hg : HasSubringQExpansion A n g) : HasSubringQExpansion A n (f * g) := by
  obtain ⟨K₁, β, hβ, hf⟩ := hf
  obtain ⟨K₂, γ, hγ, hg⟩ := hg
  refine ⟨K₁ + K₂, fun k => ∑ idxPair7 ∈ Finset.HasAntidiagonal.antidiagonal k, β idxPair7.1 * γ idxPair7.2,
    fun k => A.sum_mem fun idxPair7 _ => A.mul_mem (hβ _) (hγ _), fun τ => ?_⟩
  convert has_sum_q_series_mul hn hf hg τ using 1
  simp only [Pi.mul_apply, pow_add]
  ring

def qExpansionSubring (A : Subring ℂ) {n : ℕ} (hn : 0 < n) : Subring (ℍ → ℂ) where
  carrier := {f | HasSubringQExpansion A n f}
  zero_mem' := hasSubringQExpansion_const n A.zero_mem
  one_mem' := hasSubringQExpansion_const n A.one_mem
  add_mem' hf hg := hf.add hg
  neg_mem' hf := hf.neg2
  mul_mem' hf hg := hf.mul hn hg

end ArithmeticResults
