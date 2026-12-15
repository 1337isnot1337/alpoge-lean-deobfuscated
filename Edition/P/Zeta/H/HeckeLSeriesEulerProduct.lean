/- Reading edition
Transfers multiplicative ideal functions to natural numbers via prime-ideal coding to
prove an exponential Euler product identity for Hecke L-series when Re(s) > 1, together
with the logarithmic power series.
-/

module

public import P.Zeta.H.HeckeCharacterLFunctions
public import P.ZeroEstimates.D.DedekindZetaAsNaturalNumberDirichletSeries
public import P.ZeroEstimates.D.DedekindEulerRemainderAnalyticity

@[expose] public section

namespace ZetaTheory.HeckeEulerProduct

open Ideal NumberField UniqueFactorizationMonoid

variable (K : Type*) [Field K] [NumberField K]

open scoped Classical in
noncomputable def primeCodeEval (F : Ideal (𝓞 K) →* ℂ) (p : ℕ) : ℂ :=
  if h : ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, ZeroEstimates.idealPrime K P.1 = p then
    F h.choose.1
  else 0

theorem primeCodeEval_idealPrime (F : Ideal (𝓞 K) →* ℂ)
    (P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}) :
    primeCodeEval K F (ZeroEstimates.idealPrime K P.1) = F P.1 := by
  have h : ∃ Q : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
      ZeroEstimates.idealPrime K Q.1 = ZeroEstimates.idealPrime K P.1 := ⟨P, rfl⟩
  rw [primeCodeEval, dite_eq_left_of_eq_true (eq_true h), ZeroEstimates.idealPrime_injective K h.choose_spec]

theorem exists_idealPrime_of_ne_zero (F : Ideal (𝓞 K) →* ℂ) {p : ℕ}
    (h : primeCodeEval K F p ≠ 0) :
    ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, ZeroEstimates.idealPrime K P.1 = p := by
  by_contra hn
  exact h (by rw [primeCodeEval, dite_eq_right_of_eq_false (eq_false hn)])

noncomputable def natCodeHom (F : Ideal (𝓞 K) →* ℂ) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p k ↦ primeCodeEval K F p ^ k
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [mul_eq_zero, hm, hn, or_self, ↓reduceIte, Nat.factorization_mul hm hn]
    exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _

theorem natCodeHom_prime (F : Ideal (𝓞 K) →* ℂ) {p : ℕ} (hp : p.Prime) :
    natCodeHom K F p = primeCodeEval K F p := by
  simp [natCodeHom, hp.ne_zero, hp.factorization]

theorem natCodeHom_idealNat (F : Ideal (𝓞 K) →* ℂ) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    natCodeHom K F (ZeroEstimates.idealNat K I) = F I := by
  conv_rhs =>
    rw [← associated_iff_eq.mp (prod_normalizedFactors (ZeroEstimates.ne_zero_of_ne_bot K hI))]
  rw [ZeroEstimates.idealNat, map_multiset_prod, map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun P hP ↦ ?_
  have hp := prime_of_normalized_factor P hP
  have h0 : P ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact hp.ne_zero
  simp only [Function.comp_apply]
  rw [natCodeHom_prime K F (ZeroEstimates.idealPrime_prime K P),
    primeCodeEval_idealPrime K F ⟨P, Ideal.isPrime_of_prime hp, h0⟩]

theorem exists_ideal_of_normPowHom_ne_zero (F : Ideal (𝓞 K) →* ℂ) (n : ℕ) (hn : natCodeHom K F n ≠ 0) :
    ∃ I : {I : Ideal (𝓞 K) // I ≠ ⊥}, ZeroEstimates.idealNat K I.1 = n := by
  induction n using Nat.recOnMul with
  | zero => exact absurd (map_zero _) hn
  | one => exact ⟨⟨⊤, top_ne_bot⟩, ZeroEstimates.idealNat_top K⟩
  | prime p hp =>
    obtain ⟨P, hP⟩ := exists_idealPrime_of_ne_zero K F (natCodeHom_prime K F hp ▸ hn)
    exact ⟨⟨P.1, P.2.2⟩, (ZeroEstimates.idealNat_prime K P.2.1 P.2.2).trans hP⟩
  | mul a b ha hb =>
    rw [map_mul, mul_ne_zero_iff] at hn
    obtain ⟨I, hI⟩ := ha hn.1
    obtain ⟨J, hJ⟩ := hb hn.2
    refine ⟨⟨I.1 * J.1, fun h ↦ ?_⟩, ?_⟩
    · rcases Ideal.mul_eq_bot.mp h with h | h
      exacts [I.2 h, J.2 h]
    · rw [ZeroEstimates.idealNat_mul K I.2 J.2, hI, hJ]

theorem natCodeHom_eq_zero_of_not_mem_range (F : Ideal (𝓞 K) →* ℂ) (n : ℕ)
    (hn : n ∉ Set.range fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ ZeroEstimates.idealNat K I.1) :
    natCodeHom K F n = 0 := by
  by_contra h
  obtain ⟨I, hI⟩ := exists_ideal_of_normPowHom_ne_zero K F n h
  exact hn ⟨I, hI⟩

theorem summable_norm_natCodeHom (F : Ideal (𝓞 K) →* ℂ)
    (hF : Summable fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ ‖F I.1‖) :
    Summable fun n ↦ ‖natCodeHom K F n‖ := by
  rw [← (ZeroEstimates.idealNat_injective K).summable_iff fun n hn ↦ by
    rw [natCodeHom_eq_zero_of_not_mem_range K F n hn, norm_zero]]
  refine hF.congr fun I ↦ ?_
  simp only [Function.comp_apply, natCodeHom_idealNat K F I.2]

theorem tsum_natCodeHom_eq_tsum_ideal (F : Ideal (𝓞 K) →* ℂ) :
    ∑' n, natCodeHom K F n = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, F I.1 := by
  rw [← (ZeroEstimates.idealNat_injective K).tsum_eq (f := fun n ↦ natCodeHom K F n) fun n hn ↦ by
    by_contra h
    exact hn (natCodeHom_eq_zero_of_not_mem_range K F n h)]
  exact tsum_congr fun I ↦ natCodeHom_idealNat K F I.2

theorem tsum_neg_log_primes_eq_primeIdeals (F : Ideal (𝓞 K) →* ℂ) :
    ∑' p : Nat.Primes, -Complex.log (1 - natCodeHom K F p) =
      ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, -Complex.log (1 - F P.1) := by
  have hg : Function.Injective fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      (⟨ZeroEstimates.idealPrime K P.1, ZeroEstimates.idealPrime_prime K P.1⟩ : Nat.Primes) := fun P Q h ↦
    Subtype.ext (ZeroEstimates.idealPrime_injective K (congrArg Subtype.val h))
  refine Eq.trans (hg.tsum_eq (f := fun p : Nat.Primes ↦ -Complex.log (1 - natCodeHom K F p))
    fun p hp ↦ ?_).symm ?_
  rotate_left
  · refine tsum_congr fun P ↦ ?_
    simp only
    rw [natCodeHom_prime K F (ZeroEstimates.idealPrime_prime K P.1), primeCodeEval_idealPrime]
  · have h1 : primeCodeEval K F p ≠ 0 := by
      intro h
      apply hp
      simp only
      rw [natCodeHom_prime K F p.2, h, sub_zero, Complex.log_one, neg_zero]
    obtain ⟨P, hP⟩ := exists_idealPrime_of_ne_zero K F h1
    exact ⟨P, Subtype.ext hP⟩

theorem eulerProduct_ideal_hom (F : Ideal (𝓞 K) →* ℂ)
    (hF : Summable fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ ‖F I.1‖) :
    Complex.exp (∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, -Complex.log (1 - F P.1)) =
      ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, F I.1 := by
  rw [← tsum_neg_log_primes_eq_primeIdeals K F,
    EulerProduct.exp_tsum_primes_log_eq_tsum (summable_norm_natCodeHom K F hF), tsum_natCodeHom_eq_tsum_ideal K F]

variable {K}

noncomputable def heckeTermHom (c : HeckeCharacter K) (s : ℂ) : Ideal (𝓞 K) →* ℂ where
  toFun I := c.toFun I * (absNorm I : ℂ) ^ (-s)
  map_one' := by
    change c.toFun 1 * ((absNorm (1 : Ideal (𝓞 K)) : ℕ) : ℂ) ^ (-s) = 1
    rw [map_one, Nat.cast_one, Complex.one_cpow, mul_one, Ideal.one_eq_top, c.map_top]
  map_mul' I J := by
    change c.toFun (I * J) * ((absNorm (I * J) : ℕ) : ℂ) ^ (-s) =
      c.toFun I * (absNorm I : ℂ) ^ (-s) * (c.toFun J * (absNorm J : ℂ) ^ (-s))
    rw [c.map_mul, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
    ring

theorem heckeTermHom_apply (c : HeckeCharacter K) (s : ℂ) (I : Ideal (𝓞 K)) :
    heckeTermHom c s I = c.toFun I * (absNorm I : ℂ) ^ (-s) := rfl

theorem norm_heckeTermHom_le (c : HeckeCharacter K) (s : ℂ) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ‖heckeTermHom c s I‖ ≤ (absNorm I : ℝ) ^ (-s.re) := by
  rw [heckeTermHom_apply, norm_mul,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero fun h ↦ hI (absNorm_eq_zero_iff.mp h)),
    Complex.neg_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) (c.norm_le_one I)

theorem norm_heckeTermHom_prime_lt_one (c : HeckeCharacter K) {s : ℂ} (hs : 1 < s.re) {P : Ideal (𝓞 K)}
    (hP : P.IsPrime) (h0 : P ≠ ⊥) : ‖heckeTermHom c s P‖ < 1 := by
  refine (norm_heckeTermHom_le c s h0).trans_lt ?_
  have h2 := ZeroEstimates.two_le_place_absNorm K hP h0
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (by omega : 1 < absNorm P))
    (by linarith)

theorem summable_norm_heckeTermHom (c : HeckeCharacter K) {s : ℂ} (hs : 1 < s.re) :
    Summable fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ ‖heckeTermHom c s I.1‖ :=
  (ZeroEstimates.summable_abs_norm_neg_rpow K hs).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    fun I ↦ norm_heckeTermHom_le c s I.2

theorem hecke_coeff_eq_tsum_norm (c : HeckeCharacter K) {n : ℕ} (hn : n ≠ 0) :
    c.coeff n =
      ∑' y : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n}, c.toFun y.1.1 := by
  let e : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n} ≃
      {I : Ideal (𝓞 K) // absNorm I = n} :=
    { toFun := fun I ↦ ⟨I.1.1, I.2⟩
      invFun := fun I ↦ ⟨⟨I.1, ZeroEstimates.ne_bot_of_absNorm_eq K I.2 hn⟩, I.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine Eq.trans ?_ (e.tsum_eq fun I : {I : Ideal (𝓞 K) // absNorm I = n} ↦ c.toFun I.1).symm
  rw [tsum_eq_finsum (Set.toFinite _), HeckeCharacter.coeff]
  exact (finsum_subtype_eq_finsum_cond (f := c.toFun) fun I ↦ absNorm I = n).symm

theorem eq_tsum_nonzero_ideals (c : HeckeCharacter K) {s : ℂ} (hs : 1 < s.re) :
    c.lFunction s = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, heckeTermHom c s I.1 := by
  have hsum := (summable_norm_heckeTermHom c hs).of_norm
  have h1 := ((Equiv.sigmaFiberEquiv fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦
    absNorm I.1).hasSum_iff.mpr hsum.hasSum).sigma fun n ↦ (Summable.of_finite).hasSum
  rw [← h1.tsum_eq, HeckeCharacter.lFunction, LSeries]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  have hc : ∀ y : {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // absNorm I.1 = n},
      heckeTermHom c s ((Equiv.sigmaFiberEquiv fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦
        absNorm I.1) ⟨n, y⟩).1 = c.toFun y.1.1 * (n : ℂ) ^ (-s) := fun y ↦ by
    simp [Equiv.sigmaFiberEquiv, heckeTermHom_apply, y.2]
  simp only [Function.comp_def]
  simp_rw [hc]
  rw [tsum_mul_right, LSeries.term_def, if_neg hn, hecke_coeff_eq_tsum_norm c hn, Complex.cpow_neg,
    div_eq_mul_inv]

theorem hecke_lSeries_eulerProduct (c : HeckeCharacter K) {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
      -Complex.log (1 - heckeTermHom c s P.1)) = c.lFunction s := by
  rw [eulerProduct_ideal_hom K (heckeTermHom c s) (summable_norm_heckeTermHom c hs), eq_tsum_nonzero_ideals c hs]

theorem hasSum_pow_div_neg_log_one_sub {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun j : ℕ ↦ z ^ (j + 1) / ((j : ℂ) + 1)) (-Complex.log (1 - z)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log hz)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero, div_zero,
    sub_zero] at h
  convert h using 2 with j
  push_cast
  rfl

end ZetaTheory.HeckeEulerProduct
