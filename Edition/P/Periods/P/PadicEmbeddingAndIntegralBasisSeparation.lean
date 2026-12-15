/- Reading edition
Proves equality of sufficiently close p-adic embeddings under a norm hypothesis and
detects nontrivial Galois action through displacement of an integral basis element.
-/

import P.Periods.G.GoodReductionCertificateEnumeration
import P.AdditionalResults.D.DiscriminantBoundsFromRamification

namespace PeriodLatticeRealization

open AbelianVarietyGalois NumberField AbelianVarietyArithmetic.ArithmeticAuxiliaries

theorem padic_embeddings_eq_of_same_residues {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {ι τ : K →+* PadicAlgCl p}
    (hu : ∀ z, ∃ w, ‖ι z‖ = ‖ι w‖ ∧ τ w = ι w) (h : ∀ x : 𝓞 K, ‖ι x - τ x‖ < 1) : ι = τ := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖ι (RingOfIntegers.basis K i) - τ (RingOfIntegers.basis K i)‖
  let j := algebraMap (𝓞 K) K
  have h0 : ∀ x : 𝓞 K, ‖ι x - τ x‖ ≤ _ :=
    norm_le_of_integer_basis_bound ((ι.comp j).toAddMonoidHom - (τ.comp j).toAddMonoidHom) (norm_nonneg _) hi
  have h1 := h (RingOfIntegers.basis K i)
  have h2 := fun z (hz : ‖ι z‖ ≤ 1) => norm_sub_le_of_close_on_integers h1 h0 hz
  have hx := hStepLe3 ι (RingOfIntegers.basis K i)
  generalize (RingOfIntegers.basis K i : K) = x at h0 h1 h2 hx
  refine IsLocalization.ringHom_ext (nonZeroDivisors (𝓞 K)) (RingHom.ext fun y =>
    sub_eq_zero.1 (norm_le_zero_iff.1 ((h0 y).trans ?_)))
  obtain ⟨N, -, -, hN, h3⟩ := exists_common_unit_residue_exponent ι
  have hPowNorm : ∀ i : ℕ, ‖ι x ^ i‖ ≤ 1 := fun i => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
  have h4 : ‖ι (x ^ (N + 1) - x)‖ < 1 := by
    rw [map_sub, map_pow, show ι x ^ (N + 1) - ι x = ι x * (ι x ^ N - 1) by ring, norm_mul]
    rcases hx.eq_or_lt with h5 | h5
    · rw [h5, one_mul]; exact h3 x h5
    · exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h5 (norm_sub_le_of_le3 (hPowNorm N) norm_one.le)
  have hNormBound : ‖ι (x ^ (N + 1) - x) - τ (x ^ (N + 1) - x)‖ ≤ ‖ι (x ^ (N + 1) - x)‖ * ‖ι x - τ x‖ := by
    obtain ⟨w, e, e'⟩ := hu (x ^ (N + 1) - x)
    rcases eq_or_ne (x ^ (N + 1) - x) 0 with h5 | h5
    · simp [h5]
    have pos := norm_pos_iff.2 ((map_ne_zero ι).2 h5)
    have := h2 ((x ^ (N + 1) - x) / w) (by rw [map_div₀, norm_div, ← e, div_self pos.ne'])
    rwa [map_div₀, map_div₀, e', ← sub_div, norm_div, ← e, div_le_iff₀ pos, mul_comm] at this
  generalize ‖ι (x ^ (N + 1) - x)‖ = c at h4 hNormBound
  suffices ‖ι x - τ x‖ ≤ c * ‖ι x - τ x‖ by nlinarith [norm_nonneg (ι x - τ x)]
  set S := ∑ i ∈ Finset.range (N + 1), ι x ^ i * τ x ^ (N + 1 - 1 - i) with hS
  have h7 : ‖S‖ < 1 := by
    have e : S = ((N + 1 : ℕ) : PadicAlgCl p) * ι x ^ N - ∑ i ∈ Finset.range (N + 1),
        ι x ^ i * (ι (x ^ (N + 1 - 1 - i)) - τ (x ^ (N + 1 - 1 - i))) := by
      have := geom_sum₂_self (ι x) (N + 1)
      rw [Nat.add_sub_cancel] at this
      rw [← this, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [map_pow, Nat.add_sub_cancel]; ring
    rw [e]
    refine norm_sub_lt_of_lt ?_ (norm_sum_lt_of_forall_lt _ one_pos fun i _ => ?_)
    · rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (norm_nat_cast_lt_one_iff_dvd.2 hN) (hPowNorm N)
    · rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_right (hPowNorm i) (norm_nonneg _)
        ((h2 _ (by rw [map_pow]; exact hPowNorm _)).trans_lt h1)
  have hNormOneSub : ‖1 - S‖ = 1 := by simpa using norm_eq_of_norm_sub_lt (a := 1) (b := 1 - S) (by simpa using h7)
  have hDiffEq : ι (x ^ (N + 1) - x) - τ (x ^ (N + 1) - x) = -((1 - S) * (ι x - τ x)) := by
    rw [sub_mul, hS, geom_sum₂_mul, map_sub, map_sub, map_pow, map_pow]; ring
  rwa [hDiffEq, norm_neg, norm_mul, hNormOneSub, one_mul] at hNormBound

variable {K L : ComplexSubfield} [NumberField K] [NumberField L] {p : ℕ} [Fact p.Prime] {ι : AlgNumbers →+* PadicAlgCl p}

theorem exists_basis_norm_ge_one_of_not_fixed (le : K ≤ L) (h : ∀ γ : absoluteGaloisGroup K, ActsByResiduePower ι 1 γ.1 → ∀ z ∈ L, γ.1 z = z) {κ : Type}
    (b : Module.Basis κ ℤ (𝓞 L)) {γ : absoluteGaloisGroup K} {z : AlgNumbers} (hz : z ∈ L) (ne : γ.1 z ≠ z) :
    ∃ i, 1 ≤ ‖ι (γ.1 (b i : L) - (b i : L))‖ := by
  by_contra! c
  refine ne (ι.injective (RingHom.congr_fun (padic_embeddings_eq_of_same_residues (ι := ι.comp (algebraMap L AlgNumbers))
    (τ := ι.comp ((γ.1 : AlgNumbers →+* AlgNumbers).comp (algebraMap L AlgNumbers))) (fun x => ?_) fun x => ?_) ⟨z, hz⟩).symm)
  · obtain ⟨w, e⟩ := norm_descent_of_galois_fixed K p ι x fun s f => h s f x x.2
    exact ⟨⟨w, le w.2⟩, e, congrArg ι (γ.2 w w.2)⟩
  induction b.mem_span x using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨i, rfl⟩ := m
    exact ((norm_sub_rev _ _).trans (congrArg norm (map_sub ι _ _)).symm).trans_lt (c i)
  | zero => simp
  | add _ _ _ _ u v =>
    push_cast
    rw [map_add, map_add, add_sub_add_comm]
    exact norm_add_lt_of_lt u v
  | smul n y _ u =>
    rw [show ((n • y : 𝓞 L) : L) = n • (y : L) from map_zsmul (algebraMap (𝓞 L) L) n y, map_zsmul, map_zsmul,
      ← smul_sub, zsmul_eq_mul, norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right (IsUltrametricDist.norm_intCast_le_one _ _) (norm_nonneg _) u

end PeriodLatticeRealization
