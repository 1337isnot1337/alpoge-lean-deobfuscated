/- Reading edition
Establishes properties of composite modulus data, including disjointness of prime sets and
a logarithmic sum identity. It then constructs nonzero integral elements with bounded
house and controlled reduction ideals at each prime.
-/

module
public import P.AuxiliaryBounds.C.CompositeModulusPrimeData
public import P.AuxiliaryBounds.Q.QuantitativeNumberFieldModelBounds
public import P.AuxiliaryBounds.P.PrimeReductionAndWeightedBounds
public import P.AuxiliaryBounds.R.ResidueRepresentativesAndFrobenius

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {targetModulus : κ → ℕ} [∀ α, NeZero (targetModulus α)] {commonModulus : ℕ} [NeZero commonModulus]

private theorem house_le_of_forall_norm_le4 {x : L} {r : ℝ} (h : ∀ φ : L →+* ℂ, ‖φ x‖ ≤ r) :
    NumberField.house x ≤ r :=
  (NumberField.canonicalEmbedding.norm_le_iff x r).2 h

private theorem rpow_inv_le_of_le_pow2 {N a : ℝ} {d : ℕ} (hd : 0 < d) (hN : 0 ≤ N) (ha : 0 ≤ a)
    (h : N ≤ a ^ d) : N ^ ((1 : ℝ) / d) ≤ a := by
  calc N ^ ((1 : ℝ) / d) ≤ (a ^ d) ^ ((1 : ℝ) / d) := Real.rpow_le_rpow hN h (by positivity)
    _ = a := by rw [one_div, Real.pow_rpow_inv_natCast ha hd.ne']

private theorem embeddingPrime_ne_bot (p : Place2 L) : p.1.kernelIdeal2 ≠ ⊥ := by
  intro h
  have hm : ((p.1.P : ℕ) : 𝓞 L) ∈ p.1.kernelIdeal2 := natCast_mem_ker p.1.ι
  rw [h, Ideal.mem_bot] at hm
  exact (Nat.cast_ne_zero.2 p.1.P.2.ne_zero) hm

namespace CompositeModulusData
variable (D : CompositeModulusData w c c₁ k κ targetModulus commonModulus)

theorem disjoint_primes : Disjoint D.Ps D.P₂ := by
  rw [Finset.disjoint_left]
  intro p hp hp2
  exact (D.hPsSpec p hp).2.2.2.2 ((mem_pairsOver D.Qs p).1 hp2)

theorem sum_logPrimeWeight_eq_log : ∑ p ∈ D.P₂, w.logPrimeWeight p = Real.log D.N₀ := by
  classical
  have h := sum_pairsOver_log (L := L) D.Qs (fun _ => (1 : ℝ))
  rw [Finset.filter_true_of_mem fun Q hQ => (D.hQsSpec Q hQ).1] at h
  simp only [mul_one] at h
  have hw : ∀ p : Place2 L, w.logPrimeWeight p = Real.log (p.1.P : ℕ) / Module.finrank ℚ L := by
    intro p
    simp only [Ext.logPrimeWeight]
    rw [w.card_index_eq_finrank2]
  simp only [hw]
  rw [show D.P₂ = pairsOver D.Qs from rfl, h, CompositeModulusData.N₀, Nat.cast_prod,
    Real.log_prod (fun Q _ => by exact_mod_cast Q.2.ne_zero)]

open Classical in
theorem exists_small_prime_divisors (hc : 20 * c₁ + 1 ≤ c) :
    ∃ π : Place2 L → 𝓞 L, ∀ p ∈ D.Ps ∪ D.P₂, p.1.ι (π p) = 0 ∧ π p ≠ 0 ∧
      NumberField.house ((π p : 𝓞 L) : L) ≤ D.sc'.T ∧ NumberField.house ((π p : L)⁻¹) ≤ D.sc'.T ∧
      D.hCouplingError p ≠ ⊥ ∧ D.hCouplingError p ≤ Ideal.span {π p} ∧
      ∀ α, D.sc'.T ^ c₁ * ((Ideal.absNorm (D.hCouplingError p) : ℝ)) ^ ((1 : ℝ) / Fintype.card w.D) ≤ D.Ω α := by
  have hOneLeT : (1 : ℝ) ≤ D.sc.T := by linarith [D.sc.hundred_le_T]
  have hTNonneg : (0 : ℝ) ≤ D.sc.T := by linarith
  have hT' : D.sc'.T = D.sc.T ^ 20 := D.inner'.2.2.2.2.1
  have hTLePowTwenty : D.sc.T ≤ D.sc.T ^ 20 := le_self_pow₀ hOneLeT (by norm_num)
  have hTPrimePowEq : D.sc'.T ^ c₁ = D.sc.T ^ (20 * c₁) := by rw [hT', ← pow_mul]
  have hd : 0 < Fintype.card w.D := w.card_slotIndex
  have hdr : Fintype.card w.D = Module.finrank ℤ (𝓞 L) := by
    rw [w.card_index_eq_finrank2, NumberField.RingOfIntegers.rank]
  have hm0 : 0 < w.m0 := w.reduction8.hMZeroPos3
  have hHundredLeConstant : (100 : ℝ) ≤ w.supportedSet := w.reduction8.hundred
  have hNZeroPos : 0 < D.N₀ := Finset.prod_pos fun Q _ => Q.2.pos
  have hN₀ : (1 : ℝ) ≤ D.N₀ := by exact_mod_cast hNZeroPos
  have hu : ∀ α, D.sc.T ^ c ≤ (D.u α : ℝ) := by
    intro α
    have hq : (1 : ℝ) ≤ (D.q₀ : ℝ) ^ ((((D.hConstants2 α).n : ℝ) + 1) / (Fintype.card w.D : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast D.q₀.2.one_lt.le) (by positivity)
    exact le_trans (le_mul_of_one_le_right (pow_nonneg hTNonneg _) hq) (D.hPowerLower5 α)
  have hPowMulTLe : D.sc.T ^ (20 * c₁) * D.sc.T ≤ D.sc.T ^ c := by
    rw [← pow_succ]; exact pow_le_pow_right₀ hOneLeT hc
  have hPowLeTPowC : D.sc.T ^ (20 * c₁) ≤ D.sc.T ^ c := pow_le_pow_right₀ hOneLeT (by omega)
  have hOmegaCastEq : ∀ α, (D.Ω α : ℝ) = w.m0 * (D.N₀ * D.u α) := by
    intro α; simp only [CompositeModulusData.Ω, CompositeModulusData.M]; push_cast; ring
  have hSpanNeBot : Ideal.span {((w.m0 : ℕ) : 𝓞 L)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.2 hm0.ne'
  have hShortBound := fun p : Place2 L => w.reduction8.short p.1.kernelIdeal2 (embeddingPrime_ne_bot p)
  choose πs hPiMem2 𝔪 hIdealEq5 hPrimeSpec9 hφ using hShortBound
  refine ⟨fun p => if p ∈ D.Ps then πs p else ((p.1.P : ℕ) : 𝓞 L), ?_⟩
  intro p hp
  by_cases hPs : p ∈ D.Ps
  · have hn : D.hCouplingError p = p.1.kernelIdeal2 * Ideal.span {((w.m0 : ℕ) : 𝓞 L)} := by
      rw [CompositeModulusData.hCouplingError, if_pos hPs]; rfl
    obtain ⟨-, hPrimeAux, hPrimePowLeT, -, -⟩ := D.hPsSpec p hPs
    obtain ⟨hPrimeSpec, -, hf⟩ := LowerBound.absNorm_eq_pow_and_degree_bounds p
    simp only [if_pos hPs]
    have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
    have hPrimeLeT : ((p.1.P : ℕ) : ℝ) ≤ D.sc.T := le_trans (le_self_pow₀ hP1 hd.ne') hPrimePowLeT
    have hConstantLeTPow : w.supportedSet ≤ D.sc.T ^ 20 := le_trans (by linarith) hTLePowTwenty
    have hAbsNormLePrimePow : (Ideal.absNorm p.1.kernelIdeal2 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D := by
      rw [hPrimeSpec]; push_cast
      exact pow_le_pow_right₀ hP1 (by rw [w.card_index_eq_finrank2]; exact hf)
    have hOneLeAbsNorm : (1 : ℝ) ≤ (Ideal.absNorm p.1.kernelIdeal2 : ℝ) := by
      rw [hPrimeSpec]; push_cast; exact one_le_pow₀ hP1
    have hNormRootLePrime : (Ideal.absNorm p.1.kernelIdeal2 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) ≤ ((p.1.P : ℕ) : ℝ) :=
      rpow_inv_le_of_le_pow2 hd (by positivity) (by linarith) hAbsNormLePrimePow
    have hOneLeNormRoot : (1 : ℝ) ≤ (Ideal.absNorm p.1.kernelIdeal2 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) :=
      Real.one_le_rpow hOneLeAbsNorm (by positivity)
    have hConstantMulPrimeLe : w.supportedSet * ((p.1.P : ℕ) : ℝ) ≤ D.sc.T ^ 20 := by
      calc w.supportedSet * ((p.1.P : ℕ) : ℝ) ≤ D.sc.T * D.sc.T := mul_le_mul (by linarith) hPrimeLeT (by linarith) hTNonneg
        _ = D.sc.T ^ 2 := by ring
        _ ≤ D.sc.T ^ 20 := pow_le_pow_right₀ hOneLeT (by norm_num)
    refine ⟨RingHom.mem_ker.1 (hPiMem2 p), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h0
      have h2 : p.1.kernelIdeal2 * 𝔪 p = ⊥ := by
        rw [← hIdealEq5 p, h0]; exact Ideal.span_singleton_eq_bot.2 rfl
      rcases Ideal.mul_eq_bot.1 h2 with h | h
      · exact embeddingPrime_ne_bot p h
      · have h3 := hPrimeSpec9 p
        rw [h] at h3
        exact hSpanNeBot (le_bot_iff.1 h3)
    · rw [hT']
      refine house_le_of_forall_norm_le4 fun φ => ?_
      calc ‖φ (πs p : L)‖
          ≤ w.supportedSet * (Ideal.absNorm p.1.kernelIdeal2 : ℝ) ^ ((1 : ℝ) / Fintype.card w.D) := (hφ p φ).1
        _ ≤ w.supportedSet * ((p.1.P : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hNormRootLePrime (by linarith)
        _ ≤ D.sc.T ^ 20 := hConstantMulPrimeLe
    · rw [hT']
      refine house_le_of_forall_norm_le4 fun φ => ?_
      have h1 : 1 ≤ w.supportedSet * ‖φ (πs p : L)‖ := le_trans hOneLeNormRoot (hφ p φ).2
      have hpos : 0 < ‖φ (πs p : L)‖ := by
        rcases (norm_nonneg (φ (πs p : L))).lt_or_eq with h | h
        · exact h
        · rw [← h, mul_zero] at h1; linarith
      rw [map_inv₀, norm_inv, ← one_div, div_le_iff₀ hpos]
      calc (1 : ℝ) ≤ w.supportedSet * ‖φ (πs p : L)‖ := h1
        _ ≤ D.sc.T ^ 20 * ‖φ (πs p : L)‖ := mul_le_mul_of_nonneg_right hConstantLeTPow (norm_nonneg _)
    · rw [hn, Ne, Ideal.mul_eq_bot, not_or]; exact ⟨embeddingPrime_ne_bot p, hSpanNeBot⟩
    · rw [hn, hIdealEq5 p]; exact Ideal.mul_mono_right (hPrimeSpec9 p)
    · intro α
      have hN : (Ideal.absNorm (D.hCouplingError p) : ℝ) ≤ (((p.1.P : ℕ) : ℝ) * w.m0) ^ Fintype.card w.D := by
        rw [hn, map_mul, Ideal.absNorm_span_natCast, ← hdr]; push_cast
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right hAbsNormLePrimePow (by positivity)
      have hr := rpow_inv_le_of_le_pow2 hd (by positivity) (by positivity) hN
      rw [hTPrimePowEq, hOmegaCastEq α]
      calc D.sc.T ^ (20 * c₁) * (Ideal.absNorm (D.hCouplingError p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)
          ≤ D.sc.T ^ (20 * c₁) * (((p.1.P : ℕ) : ℝ) * w.m0) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = (D.sc.T ^ (20 * c₁) * ((p.1.P : ℕ) : ℝ)) * w.m0 := by ring
        _ ≤ (D.sc.T ^ (20 * c₁) * D.sc.T) * w.m0 := by gcongr
        _ ≤ D.u α * w.m0 := by gcongr; exact le_trans hPowMulTLe (hu α)
        _ ≤ (D.N₀ * D.u α) * w.m0 := by gcongr; exact le_mul_of_one_le_left (by positivity) hN₀
        _ = w.m0 * (D.N₀ * D.u α) := by ring
  · have hP2 : p ∈ D.P₂ := (Finset.mem_union.1 hp).resolve_left hPs
    have hQ : p.1.P ∈ D.Qs := (mem_pairsOver D.Qs p).1 hP2
    obtain ⟨-, -, hQAux, -⟩ := D.hQsSpec _ hQ
    have hn : D.hCouplingError p = Ideal.span {((w.m0 * D.N₀ : ℕ) : 𝓞 L)} := by
      rw [CompositeModulusData.hCouplingError, if_neg hPs]
    simp only [if_neg hPs]
    have hP1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
    have hcast : ((((p.1.P : ℕ) : 𝓞 L)) : L) = ((p.1.P : ℕ) : L) := by simp
    have hmN : w.m0 * D.N₀ ≠ 0 := Nat.mul_ne_zero hm0.ne' hNZeroPos.ne'
    refine ⟨RingHom.mem_ker.1 (natCast_mem_ker p.1.ι), Nat.cast_ne_zero.2 p.1.P.2.ne_zero, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hT']
      refine house_le_of_forall_norm_le4 fun φ => ?_
      rw [hcast, map_natCast, Complex.norm_natCast]
      exact le_trans hQAux hTLePowTwenty
    · rw [hT']
      refine house_le_of_forall_norm_le4 fun φ => ?_
      rw [hcast, map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
      exact le_trans (inv_le_one_of_one_le₀ hP1) (le_trans hOneLeT hTLePowTwenty)
    · rw [hn, Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.2 hmN
    · rw [hn, Ideal.span_singleton_le_span_singleton]
      exact Nat.cast_dvd_cast (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun Q : Nat.Primes => (Q : ℕ)) hQ) _)
    · intro α
      have hN : (Ideal.absNorm (D.hCouplingError p) : ℝ) ≤ ((w.m0 * D.N₀ : ℕ) : ℝ) ^ Fintype.card w.D := by
        rw [hn, Ideal.absNorm_span_natCast, ← hdr, Nat.cast_pow]
      have hr := rpow_inv_le_of_le_pow2 hd (by positivity) (by positivity) hN
      rw [hTPrimePowEq, hOmegaCastEq α]
      calc D.sc.T ^ (20 * c₁) * (Ideal.absNorm (D.hCouplingError p) : ℝ) ^ ((1 : ℝ) / Fintype.card w.D)
          ≤ D.sc.T ^ (20 * c₁) * ((w.m0 * D.N₀ : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hr (by positivity)
        _ = D.sc.T ^ (20 * c₁) * ((w.m0 : ℝ) * D.N₀) := by push_cast; ring
        _ ≤ D.u α * ((w.m0 : ℝ) * D.N₀) := by gcongr; exact le_trans hPowLeTPowC (hu α)
        _ = w.m0 * (D.N₀ * D.u α) := by ring

end CompositeModulusData
end ZeroEstimates.Field.Quantitative2
