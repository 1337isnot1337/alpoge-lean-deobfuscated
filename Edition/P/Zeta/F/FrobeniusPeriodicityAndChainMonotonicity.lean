/- Reading edition
Proves Frobenius power reduction and exponent periodicity in the residue ring,
orbit-representative invariance under Frobenius index shifts, and pointwise monotonicity
along a stage chain.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.DualChainSymmetry
open ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem reduction_frobenius_pow (E : ZeroDensityData2 L) (k : ℕ) (a : 𝓞 L) :
    E.p.1.ι ((E.Frame2 ^ k) • a) = E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ k) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, ih, E.frob, ← pow_mul, ← pow_succ']

theorem reduction_pow_eq_of_dvd_sub (E : ZeroDensityData2 L) {f : ℕ} (hf : E.Frame2 ^ f = 1) (hf1 : 1 ≤ f) (a : 𝓞 L)
    {e₁ e₂ : ℕ} (h : (f : ℤ) ∣ (e₂ : ℤ) - e₁) :
    E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ e₁) = E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ e₂) := by
  have key : ∀ n e : ℕ, E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ (e + f * n)) = E.p.1.ι a ^ ((E.p.1.P : ℕ) ^ e) := by
    intro n e
    have h1 : (E.p.1.P : ℕ) ^ (e + f * n) = (E.p.1.P : ℕ) ^ (f * n) * (E.p.1.P : ℕ) ^ e := by
      rw [pow_add, mul_comm]
    rw [h1, pow_mul (E.p.1.ι a), ← reduction_frobenius_pow, pow_mul E.Frame2, hf, one_pow, one_smul]
  obtain ⟨t, ht⟩ := h
  have hfPos : (0 : ℤ) < f := by exact_mod_cast hf1
  rcases le_total e₁ e₂ with hle | hle
  · have hTNonneg9 : 0 ≤ t := by nlinarith
    have he : e₂ = e₁ + f *     t.toNat := by
      zify; rw [Int.toNat_of_nonneg hTNonneg9]; linarith
    rw [he, key]
  · have hTNonneg9 : 0 ≤ -t := by nlinarith
    have he : e₁ = e₂ + f * (-t).toNat := by
      zify; rw [Int.toNat_of_nonneg hTNonneg9]; linarith
    rw [he, key]

theorem site_projection_eq_of_dvd_sub (E : ZeroDensityData2 L) {f : ℕ} (hf : E.Frame2 ^ f = 1) (τ : L ≃ₐ[ℚ] L) (c j j' : ℕ)
    (hj : j < E.index7) (hj' : j' < E.index7) (h : ((f * E.m₁ : ℕ) : ℤ) ∣ (j : ℤ) - j' - c * E.m₁) :
    E.frobeniusNormalize (τ, j) = E.frobeniusNormalize (E.Frame2 ^ c * τ, j') := by
  obtain ⟨t, ht⟩ := h
  push_cast at ht
  have hm := E.hFiberBound2
  have h1 := Nat.div_add_mod (E.index7 - 1 - j) E.m₁
  have h2 := Nat.div_add_mod (E.index7 - 1 - j') E.m₁
  have r1 := Nat.mod_lt (E.index7 - 1 - j) (by omega : 0 < E.m₁)
  have r2 := Nat.mod_lt (E.index7 - 1 - j') (by omega : 0 < E.m₁)
  have e1 : ((E.index7 - 1 - j : ℕ) : ℤ) = (E.index7 : ℤ) - 1 - j := by omega
  have e2 : ((E.index7 - 1 - j' : ℕ) : ℤ) = (E.index7 : ℤ) - 1 - j' := by omega
  unfold ZeroDensityData2.frobeniusNormalize
  simp only [Prod.mk.injEq]
  generalize (E.index7 - 1 - j) / E.m₁ = k₁ at h1 ⊢
  generalize (E.index7 - 1 - j') / E.m₁ = k₂ at h2 ⊢
  generalize (E.index7 - 1 - j) % E.m₁ = s₁ at h1 r1
  generalize (E.index7 - 1 - j') % E.m₁ = s₂ at h2 r2
  have hA1 : (E.m₁ : ℤ) * k₁ + s₁ = (E.index7 : ℤ) - 1 - j := by rw [← e1, ← h1]; push_cast; ring
  have hA2 : (E.m₁ : ℤ) * k₂ + s₂ = (E.index7 : ℤ) - 1 - j' := by rw [← e2, ← h2]; push_cast; ring
  have hs : (s₁ : ℤ) = s₂ := by
    have hd : (E.m₁ : ℤ) ∣ (s₁ : ℤ) - s₂ :=
      ⟨(k₂ : ℤ) - k₁ - c - f * t, by linear_combination hA1 - hA2 - ht⟩
    have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
    omega
  have hk : (k₂ : ℤ) - k₁ = c + f * t := by
    have h0 : (E.m₁ : ℤ) * ((k₂ : ℤ) - k₁ - c - f * t) = 0 := by
      linear_combination hA2 - hA1 + ht + hs
    rcases mul_eq_zero.1 h0 with h0 | h0
    · omega
    · linarith
  constructor
  · rw [← mul_assoc]
    congr 1
    have e : ∀ k : ℕ, E.Frame2⁻¹ ^ k = E.Frame2 ^ (-(k : ℤ)) := fun k => by rw [zpow_neg, zpow_natCast, inv_pow]
    rw [e, e, ← zpow_natCast E.Frame2 c, ← zpow_add, zpow_eq_zpow_iff_modEq]
    refine Int.ModEq.of_dvd (Int.natCast_dvd_natCast.2 (orderOf_dvd_of_pow_eq_one hf)) ?_
    rw [Int.modEq_iff_dvd]
    exact ⟨-t, by linear_combination (-1 : ℤ) * hk⟩
  · zify
    linear_combination hA1 - hA2 - hs

theorem stage_chain_apply_le (E : ZeroDensityData2 L) {m r : ℕ} {F : ℕ → DepthProfile L} (hC : E.IsBoundedIncrementSequence m r F) (σ : L ≃ₐ[ℚ] L)
    (j a b : ℕ) (hab : a ≤ b) (hb : b ≤ r) : F a σ j ≤ F b σ j := by
  classical
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    obtain ⟨τ, i, -, hStep⟩ := hC.2.1 n (by omega)
    refine le_trans (ih (by omega)) ?_
    rw [hStep]
    by_cases hσ : σ = τ
    · subst hσ
      rw [Function.update_self]
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self]
        omega
      · rw [Function.update_of_ne hji]
    · rw [Function.update_of_ne hσ]

end ZetaTheory.ZeroDensityData2.DualChainSymmetry

end
