/- Reading edition
Shows that in a Dedekind domain with an unramified prime valuation and local approximate
idempotent sequence, every nonzero element and its corresponding prime power divide each
other modulo errors annihilated by the idempotent.
-/

module
public import P.ZeroEstimates.R.RegularRepresentationIdempotents

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem approx_associate_prime_pow [IsDedekindDomain O] {P : Nat.Primes} {ε : ℕ → O} (hε : IsApproxIdempotentSeq P ε)
    (𝔓 : Ideal O) [𝔓.IsPrime] (val : O → ℕ)
    (hValEq14 : ∀ a : O, a ≠ 0 → ∀ n : ℕ, a ∈ 𝔓 ^ n ↔ n ≤ val a) (hP : val ((P : ℕ) : O) = 1)
    (hkAux4 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N)
    (hε0 : ∀ (N : ℕ) (ideal2 : Ideal O), ideal2.IsPrime → ((P : ℕ) : O) ∈ ideal2 → ideal2 ≠ 𝔓 → ε N ∈ ideal2 ^ N)
    (a : O) (ha : a ≠ 0) (N : ℕ) :
    (∃ c x : O, a = ((P : ℕ) : O) ^ val a * c + x ∧ x * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) ∧
    (∃ c x : O, ((P : ℕ) : O) ^ val a = a * c + x ∧ x * ε N ∈ Ideal.span {((P : ℕ) : O) ^ N}) := by
  classical
  set p : O := ((P : ℕ) : O) with hPEq9
  rcases Nat.eq_zero_or_pos N with hNEqZero | hNPos
  · subst hNEqZero
    exact ⟨⟨0, a, by simp, by simp⟩, ⟨0, p ^ val a, by simp, by simp⟩⟩
  have hN : N ≠ 0 := hNPos.ne'
  by_cases hp0 : p = 0
  · by_cases hPMem2 : 𝔓 = ⊥
    · have hWitness : val a = 0 := by
        by_contra h
        have h1 := (hValEq14 a ha 1).2 (Nat.one_le_iff_ne_zero.2 h)
        rw [pow_one, hPMem2] at h1
        exact ha ((Submodule.mem_bot _).1 h1)
      have hEpsilonEqOne : ε N = 1 := by
        have h1 := hkAux4 N
        rw [hPMem2] at h1
        exact sub_eq_zero.1 ((Submodule.mem_bot _).1 (Ideal.pow_le_self hN h1))
      have hunit : IsUnit a := by
        by_contra hu
        obtain ⟨𝔪, hm, ham⟩ :=
          Ideal.exists_le_maximal (Ideal.span {a}) (by rwa [Ne, Ideal.span_singleton_eq_top])
        have haMem3 : a ∈ 𝔪 := ham (Ideal.mem_span_singleton_self a)
        have hNonzero : 𝔪 ≠ 𝔓 := by
          rw [hPMem2]
          rintro rfl
          exact ha ((Submodule.mem_bot _).1 haMem3)
        have h1 := hε0 N 𝔪 hm.isPrime (by rw [hp0]; exact 𝔪.zero_mem) hNonzero
        rw [hEpsilonEqOne] at h1
        exact hm.ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.pow_le_self hN h1))
      obtain ⟨u, hu⟩ := hunit
      refine ⟨⟨a, 0, by rw [hWitness]; simp, by simp⟩, ⟨(↑u⁻¹ : O), 0, ?_, by simp⟩⟩
      rw [hWitness, ← hu]
      simp
    · have hEpsilonEqZero : ε N = 0 := by
        have h1 := hε0 N ⊥ inferInstance (by rw [hp0]; exact Submodule.zero_mem _) (Ne.symm hPMem2)
        exact (Submodule.mem_bot _).1 (Ideal.pow_le_self hN h1)
      exact ⟨⟨0, a, by simp, by simp [hEpsilonEqZero]⟩, ⟨0, p ^ val a, by simp, by simp [hEpsilonEqZero]⟩⟩
  have hpMem : p ∈ 𝔓 := by
    have h1 := (hValEq14 p hp0 1).2 (by rw [hP])
    rwa [pow_one] at h1
  have hPNeBot : 𝔓 ≠ ⊥ := fun h => hp0 (by rw [h] at hpMem; exact (Submodule.mem_bot _).1 hpMem)
  have hmax : 𝔓.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hPNeBot
  have hcop : ∀ S : Ideal O, ¬ S ≤ 𝔓 → 𝔓 ⊔ S = ⊤ := fun S hS => by
    by_contra h
    exact hS (le_sup_right.trans (hmax.eq_of_le h le_sup_left).symm.le)
  have hL : ∀ (S : Ideal O) (k : ℕ), 𝔓 ⊔ S = ⊤ → 𝔓 ^ k ≤ 𝔓 ^ k * S ⊔ 𝔓 ^ N := by
    intro S k hS
    rcases le_total N k with hk | hk
    · exact (Ideal.pow_le_pow_right hk).trans le_sup_right
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      have h1 : S ⊔ 𝔓 ^ m = ⊤ :=
        Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 hS).pow_left).symm
      calc 𝔓 ^ k = 𝔓 ^ k * (S ⊔ 𝔓 ^ m) := by rw [h1, Ideal.mul_top]
        _ = 𝔓 ^ k * S ⊔ 𝔓 ^ (k + m) := by rw [Ideal.mul_sup, pow_add]
        _ ≤ _ := le_rfl
  have hfac : ∀ y : O, y ≠ 0 → ∃ S : Ideal O, Ideal.span {y} = 𝔓 ^ val y * S ∧ 𝔓 ⊔ S = ⊤ := by
    intro y hy
    have hle : Ideal.span {y} ≤ 𝔓 ^ val y :=
      (Ideal.span_singleton_le_iff_mem _).2 ((hValEq14 y hy _).2 le_rfl)
    obtain ⟨S, hS⟩ := Ideal.dvd_iff_le.2 hle
    refine ⟨S, hS, hcop S fun h => ?_⟩
    have h2 : y ∈ 𝔓 ^ (val y + 1) := by
      rw [pow_succ]
      have h3 : Ideal.span {y} ≤ 𝔓 ^ val y * 𝔓 := hS.le.trans (Ideal.mul_mono_right h)
      exact h3 (Ideal.mem_span_singleton_self y)
    have h4 := (hValEq14 y hy _).1 h2
    omega
  have hSpanDecomp : ∀ (y z : O), z ∈ Ideal.span {y} ⊔ 𝔓 ^ N → ∃ c x : O, z = y * c + x ∧ x ∈ 𝔓 ^ N := by
    intro y z hz
    obtain ⟨u, hu, v, hWitness, rfl⟩ := Submodule.mem_sup.1 hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 hu
    exact ⟨c, v, rfl, hWitness⟩
  obtain ⟨R, hR, hFactorSpec⟩ := hfac p hp0
  rw [hP, pow_one] at hR
  have hSpanPowFactor : Ideal.span {p ^ N} = 𝔓 ^ N * R ^ N := by
    rw [← Ideal.span_singleton_pow, hR, mul_pow]
  have hEpsilonMemRPow : ε N ∈ R ^ N := by
    have hSubSpanSupREqTop : Ideal.span {1 - ε N} ⊔ R = ⊤ := by
      by_contra h
      obtain ⟨𝔪, hm, hle⟩ := Ideal.exists_le_maximal _ h
      have hRLe8 : R ≤ 𝔪 := le_sup_right.trans hle
      have h1 : 1 - ε N ∈ 𝔪 := hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
      have hpMemM : p ∈ 𝔪 := by
        have h2 : p ∈ Ideal.span {p} := Ideal.mem_span_singleton_self p
        rw [hR] at h2
        exact hRLe8 ((Ideal.mul_le_right : 𝔓 * R ≤ R) h2)
      have hNonzero : 𝔪 ≠ 𝔓 := by
        intro h
        apply hm.ne_top
        rw [eq_top_iff, ← hFactorSpec]
        exact sup_le h.ge hRLe8
      have hEpsMem : ε N ∈ 𝔪 := Ideal.pow_le_self hN (hε0 N 𝔪 hm.isPrime hpMemM hNonzero)
      exact hm.ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using 𝔪.add_mem h1 hEpsMem))
    have hSubSpanSupRPowEqTop : Ideal.span {1 - ε N} ⊔ R ^ N = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.1 ((Ideal.isCoprime_iff_sup_eq.2 hSubSpanSupREqTop).pow_right)
    have hOneMemSup : (1 : O) ∈ Ideal.span {1 - ε N} ⊔ R ^ N := by rw [hSubSpanSupRPowEqTop]; exact Submodule.mem_top
    obtain ⟨u, hu, r, hr, hUAddREqOne⟩ := Submodule.mem_sup.1 hOneMemSup
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.1 hu
    have hEpsilonSqSubMem : ε N * ε N - ε N ∈ Ideal.span {p ^ N} := (hε N).1
    have hsq : ε N * ε N - ε N ∈ R ^ N := by
      rw [hSpanPowFactor] at hEpsilonSqSubMem
      exact (Ideal.mul_le_right : 𝔓 ^ N * R ^ N ≤ R ^ N) hEpsilonSqSubMem
    have he : ε N = -((ε N * ε N - ε N) * d) + ε N * r := by
      calc ε N = ε N * 1 := (mul_one _).symm
        _ = ε N * ((1 - ε N) * d + r) := by rw [hUAddREqOne]
        _ = _ := by ring
    rw [he]
    exact Ideal.add_mem _ ((Ideal.neg_mem_iff _).2 (Ideal.mul_mem_right _ _ hsq))
      (Ideal.mul_mem_left _ _ hr)
  have hK : ∀ x ∈ 𝔓 ^ N, x * ε N ∈ Ideal.span {p ^ N} := by
    intro x hx
    have hc : 𝔓 ^ N ⊔ R ^ N = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.1 (Ideal.isCoprime_iff_sup_eq.2 hFactorSpec).pow
    rw [hSpanPowFactor, Ideal.mul_eq_inf_of_coprime hc]
    exact Ideal.mem_inf.2 ⟨Ideal.mul_mem_right _ _ hx, Ideal.mul_mem_left _ _ hEpsilonMemRPow⟩
  obtain ⟨residualIdeal, hFactorEq, hFacSpec⟩ := hfac a ha
  have hpn : Ideal.span {p ^ val a} = 𝔓 ^ val a * R ^ val a := by
    rw [← Ideal.span_singleton_pow, hR, mul_pow]
  have hPrimeSupRPowEqTop : 𝔓 ⊔ R ^ val a = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.1 (Ideal.isCoprime_iff_sup_eq.2 hFactorSpec).pow_right
  constructor
  · have hmem : a ∈ Ideal.span {p ^ val a} ⊔ 𝔓 ^ N := by
      rw [hpn]
      exact hL _ _ hPrimeSupRPowEqTop ((hValEq14 a ha _).2 le_rfl)
    obtain ⟨c, x, h1, h2⟩ := hSpanDecomp _ _ hmem
    exact ⟨c, x, h1, hK x h2⟩
  · have hmem : p ^ val a ∈ Ideal.span {a} ⊔ 𝔓 ^ N := by
      rw [hFactorEq]
      exact hL _ _ hFacSpec (Ideal.pow_mem_pow hpMem _)
    obtain ⟨c, x, h1, h2⟩ := hSpanDecomp _ _ hmem
    exact ⟨c, x, h1, hK x h2⟩

end ZeroEstimates.Field
