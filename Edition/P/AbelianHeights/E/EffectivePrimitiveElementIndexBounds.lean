/- Reading edition
Constructs integral primitive elements with computable height and local index bounds by
combining prime power congruences, the Chinese remainder theorem and estimates at infinite
places.
-/

module

public import P.AbelianHeights.N.NumberFieldComputableBoundInputs
public import P.AbelianHeights.N.NumberFieldGeneratorHeightHypotheses
public import P.AbelianHeights.D.DiscriminantFormNonzeroModPrime
public import P.Roth.I.IntegralApproximationAtInfinitePlaces

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Polynomial NumberField Height Module

variable {L : Type} [Field L] [NumberField L]

omit [NumberField L] in
private theorem exists_aeval_mod_pow_of_index_bound {q E : ℕ} (hq : q.Prime) {x : 𝓞 L}
    (h0 : (Algebra.adjoin ℤ {x}).toSubmodule.toAddSubgroup.index ≠ 0)
    (hWitness : padicValNat q (Algebra.adjoin ℤ {x}).toSubmodule.toAddSubgroup.index ≤ E) :
    ∀ y : 𝓞 L, ∃ P : ℤ[X],
      (q : 𝓞 L) ^ E * y - aeval x P ∈ Ideal.span {(q : 𝓞 L) ^ (E + 1)} := by
  have := Fact.mk hq
  set H := (Algebra.adjoin ℤ {x}).toSubmodule.toAddSubgroup with hH
  obtain ⟨v, u, hu, hIndexEq⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 q hq.ne_one
  have hu0 : u ≠ 0 := fun h => hu (h ▸ dvd_zero q)
  have hvLeE : v ≤ E := by
    have : padicValNat q H.index = v := by
      rw [hIndexEq, padicValNat.mul (pow_ne_zero _ hq.ne_zero) hu0, padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd hu, add_zero]
    omega
  have hcop : Nat.Coprime (q ^ (E + 1)) u :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hq).mpr hu)
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hcop
  have hab' : (a : 𝓞 L) * (q : 𝓞 L) ^ (E + 1) + (b : 𝓞 L) * (u : 𝓞 L) = 1 := by
    have := congrArg (Int.cast (R := 𝓞 L)) hab
    push_cast at this
    exact this
  have hPowMul : (q : 𝓞 L) ^ (E - v) * (q : 𝓞 L) ^ v = (q : 𝓞 L) ^ E := pow_sub_mul_pow _ hvLeE
  intro y
  have hmem : H.index • y ∈ Algebra.adjoin ℤ {x} := H.nsmul_index_mem y
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨P₀, hP₀⟩ := hmem
  refine ⟨Polynomial.C ((b : ℤ) * (q : ℤ) ^ (E - v)) * P₀, ?_⟩
  have hEvalEq : aeval x P₀ = (q : 𝓞 L) ^ v * (u : 𝓞 L) * y := by
    rw [show aeval x P₀ = H.index • y from hP₀, hIndexEq, nsmul_eq_mul]
    push_cast
    ring
  refine Ideal.mem_span_singleton'.mpr ⟨(a : 𝓞 L) * (q : 𝓞 L) ^ E * y, ?_⟩
  rw [map_mul, aeval_C, algebraMap_int_eq, eq_intCast, hEvalEq]
  push_cast
  linear_combination ((b : 𝓞 L) * (u : 𝓞 L) * y) * hPowMul + ((q : 𝓞 L) ^ E * y) * hab'

omit [NumberField L] in
private theorem aeval_approx_of_congruent_generator {c m x θ : 𝓞 L}
    (hx : ∀ y : 𝓞 L, ∃ P : ℤ[X], c * y - aeval x P ∈ Ideal.span {m})
    (h : θ - x ∈ Ideal.span {m}) :
    ∀ y : 𝓞 L, ∃ P : ℤ[X], c * y - aeval θ P ∈ Ideal.span {m} := by
  intro y
  obtain ⟨P, hP⟩ := hx y
  refine ⟨P, ?_⟩
  have hd : θ - x ∣ aeval θ P - aeval x P := by
    simp only [aeval_def, eval₂_eq_eval_map]
    exact Polynomial.sub_dvd_eval_sub θ x _
  have key : aeval θ P - aeval x P ∈ Ideal.span {m} :=
    Ideal.mem_span_singleton.mpr ((Ideal.mem_span_singleton.mp h).trans hd)
  have e : c * y - aeval θ P = (c * y - aeval x P) - (aeval θ P - aeval x P) := by ring
  rw [e]
  exact sub_mem hP key

omit [NumberField L] in
private theorem exists_simultaneous_prime_pow_congr (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime)
    (k : ℕ → ℕ) (x : ℕ → 𝓞 L) :
    ∃ θ : 𝓞 L, ∀ q ∈ T, θ - x q ∈ Ideal.span {(q : 𝓞 L) ^ k q} := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p s hp ih =>
    obtain ⟨θ', hThetaSpec⟩ := ih fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hpP : p.Prime := hT p (Finset.mem_insert_self p s)
    obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∏ q ∈ s, q ^ k q := ⟨_, rfl⟩
    have hcop : Nat.Coprime (p ^ k p) N := by
      rw [hN]
      refine Nat.Coprime.prod_right fun q hq => Nat.Coprime.pow _ _ ?_
      exact (Nat.coprime_primes hpP (hT q (Finset.mem_insert_of_mem hq))).mpr
        fun h => hp (h ▸ hq)
    obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
    have huv' : (u : 𝓞 L) * (p : 𝓞 L) ^ k p + (v : 𝓞 L) * (N : 𝓞 L) = 1 := by
      have := congrArg (Int.cast (R := 𝓞 L)) huv
      push_cast at this
      exact this
    refine ⟨θ' + (v : 𝓞 L) * (N : 𝓞 L) * (x p - θ'), fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hq
    · have e : θ' + (v : 𝓞 L) * (N : 𝓞 L) * (x q - θ') - x q =
          ((u : 𝓞 L) * (θ' - x q)) * (q : 𝓞 L) ^ k q := by
        linear_combination (x q - θ') * huv'
      rw [e]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    · have hPowDvd : (q : 𝓞 L) ^ k q ∣ (N : 𝓞 L) := by
        rw [hN]
        exact_mod_cast Nat.cast_dvd_cast (α := 𝓞 L) (Finset.dvd_prod_of_mem (fun q => q ^ k q) hq)
      have e : θ' + (v : 𝓞 L) * (N : 𝓞 L) * (x p - θ') - x q =
          (θ' - x q) + (v : 𝓞 L) * (N : 𝓞 L) * (x p - θ') := by ring
      rw [e]
      exact add_mem (hThetaSpec q hq) (Ideal.mem_span_singleton.mpr
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hPowDvd _) _))

private theorem index_bound_of_aeval_mod_pow {q E : ℕ} (hq : q.Prime) {θ : 𝓞 L}
    (h : ∀ y : 𝓞 L, ∃ P : ℤ[X],
      (q : 𝓞 L) ^ E * y - aeval θ P ∈ Ideal.span {(q : 𝓞 L) ^ (E + 1)}) :
    (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≠ 0 ∧
      padicValNat q (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤
        finrank ℚ L * E := by
  set N : Submodule ℤ (𝓞 L) := (Algebra.adjoin ℤ {θ}).toSubmodule with hN
  set W : Submodule ℤ (𝓞 L ⧸ N) :=
    LinearMap.range (((q : ℤ) ^ E) • LinearMap.id : (𝓞 L ⧸ N) →ₗ[ℤ] (𝓞 L ⧸ N)) with hW
  have hle : W ≤ Ideal.span {(q : ℤ)} • W := by
    rintro _ ⟨a, rfl⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective N a
    obtain ⟨P, hP⟩ := h y
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hP
    have hPN : aeval θ P ∈ N := Polynomial.aeval_mem_adjoin_singleton ℤ θ
    have e : (((q : ℤ) ^ E) • LinearMap.id : (𝓞 L ⧸ N) →ₗ[ℤ] (𝓞 L ⧸ N))
        (Submodule.Quotient.mk y) = (q : ℤ) • (((q : ℤ) ^ E) • LinearMap.id :
          (𝓞 L ⧸ N) →ₗ[ℤ] (𝓞 L ⧸ N)) (Submodule.Quotient.mk w) := by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
        ← Submodule.Quotient.mk_smul]
      rw [Submodule.Quotient.eq]
      have : ((q : ℤ) ^ E) • y - ((q : ℤ) * (q : ℤ) ^ E) • w = aeval θ P := by
        simp only [zsmul_eq_mul]
        push_cast
        linear_combination (-1 : 𝓞 L) * hw
      rw [this]
      exact hPN
    rw [e]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) (LinearMap.mem_range_self _ _)
  have hfg : W.FG := IsNoetherian.noetherian W
  obtain ⟨r, hr1, hr⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ W hfg hle
  have hqr : ¬ (q : ℤ) ∣ r := by
    intro hd
    have h1 : (q : ℤ) ∣ 1 := by
      simpa using dvd_sub hd (Ideal.mem_span_singleton.mp hr1)
    have := Int.eq_one_of_dvd_one (by positivity) h1
    exact hq.one_lt.ne' (by exact_mod_cast this)
  have hSmulZero : ∀ a : 𝓞 L ⧸ N, (r * (q : ℤ) ^ E) • a = 0 := by
    intro a
    rw [mul_smul]
    exact hr _ (LinearMap.mem_range_self (((q : ℤ) ^ E) • LinearMap.id :
      (𝓞 L ⧸ N) →ₗ[ℤ] (𝓞 L ⧸ N)) a)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (r * (q : ℤ) ^ E).natAbs := ⟨_, rfl⟩
  have hr0 : r ≠ 0 := fun h0 => hqr (h0 ▸ dvd_zero _)
  have hm0 : m ≠ 0 := by
    rw [hm]
    exact Int.natAbs_ne_zero.mpr (mul_ne_zero hr0 (pow_ne_zero _ (by exact_mod_cast hq.ne_zero)))
  set I : Ideal (𝓞 L) := Ideal.span {(m : 𝓞 L)} with hI
  have hIN : I.toAddSubgroup ≤ N.toAddSubgroup := by
    intro z hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    have hmem : (r * (q : ℤ) ^ E) • c ∈ N :=
      (Submodule.Quotient.mk_eq_zero N).mp (by rw [Submodule.Quotient.mk_smul]; exact hSmulZero _)
    change c * (m : 𝓞 L) ∈ N
    rcases Int.natAbs_eq (r * (q : ℤ) ^ E) with he | he
    · rw [← hm] at he
      have hc : ((r * (q : ℤ) ^ E : ℤ) : 𝓞 L) = (m : 𝓞 L) := by rw [he, Int.cast_natCast]
      rw [← hc, mul_comm, ← zsmul_eq_mul]
      exact hmem
    · rw [← hm] at he
      have hc : (m : 𝓞 L) = -((r * (q : ℤ) ^ E : ℤ) : 𝓞 L) := by
        rw [he, Int.cast_neg, Int.cast_natCast, neg_neg]
      rw [hc, mul_neg, mul_comm, ← zsmul_eq_mul]
      exact N.neg_mem hmem
  have hdvd := AddSubgroup.index_dvd_of_le hIN
  have hIndexEq2 : I.toAddSubgroup.index = m ^ finrank ℚ L := by
    change Submodule.cardQuot I = _
    rw [← Ideal.absNorm_apply, Ideal.absNorm_span_singleton, Algebra.norm_natCast,
      RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]
  rw [hIndexEq2] at hdvd
  have hidx : N.toAddSubgroup.index ≠ 0 := by
    intro h0
    rw [h0] at hdvd
    exact pow_ne_zero _ hm0 (zero_dvd_iff.mp hdvd)
  refine ⟨hidx, ?_⟩
  have hmEq : m = r.natAbs * q ^ E := by
    rw [hm, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  have hcop : Nat.Coprime q r.natAbs := by
    refine (Nat.Prime.coprime_iff_not_dvd hq).mpr fun hd => hqr ?_
    exact Int.natCast_dvd.mpr hd
  have hmn : m ^ finrank ℚ L = q ^ (E * finrank ℚ L) * r.natAbs ^ finrank ℚ L := by
    rw [hmEq, mul_pow, ← pow_mul]
    ring
  have h1 : q ^ padicValNat q N.toAddSubgroup.index ∣ q ^ (E * finrank ℚ L) := by
    refine Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow _ (finrank ℚ L) hcop) ?_
    rw [← hmn]
    exact pow_padicValNat_dvd.trans hdvd
  have := (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp h1
  linarith [mul_comm E (finrank ℚ L)]

private theorem exists_small_residue_representative3 (intElt : 𝓞 L) {M : ℕ} (hM : 0 < M) :
    ∃ a : 𝓞 L, ∀ w : InfinitePlace L, w ((intElt - (M : 𝓞 L) * a : 𝓞 L) : L) ≤
      M * Real.exp (ArithmeticCore.Roth2.Subspace2.integralApproximationDegreeFactor (finrank ℚ L) *
        (1 + Real.log |(discr L : ℝ)|)) := by
  obtain ⟨b, hbSpec, hb⟩ := ArithmeticCore.Roth2.Subspace2.archimedean_integer_approximation (finrank ℚ L) L rfl
    (fun w => w.embedding (intElt : L) / (M : ℂ)) (fun w hw => by
      rw [← InfinitePlace.embedding_of_isReal_apply hw, ← Complex.ofReal_natCast,
        ← Complex.ofReal_div, Complex.ofReal_im])
  refine ⟨⟨b, hbSpec⟩, fun w => ?_⟩
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have e : w.embedding ((intElt - (M : 𝓞 L) * ⟨b, hbSpec⟩ : 𝓞 L) : L) =
      (M : ℂ) * (w.embedding (intElt : L) / M - w.embedding b) := by
    have hc : ((intElt - (M : 𝓞 L) * ⟨b, hbSpec⟩ : 𝓞 L) : L) = (intElt : L) - M * b := by
      push_cast
      rfl
    rw [hc, map_sub, map_mul, map_natCast]
    field_simp
  rw [← InfinitePlace.norm_embedding_eq, e, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (hb w) (Nat.cast_nonneg M)

private theorem log_height_le_of_infinite_place_bound {θ : 𝓞 L} {B : ℝ} (hB : 1 ≤ B)
    (h : ∀ w : InfinitePlace L, w (θ : L) ≤ B) :
    logHeight ![(1 : L), (θ : L)] ≤ finrank ℚ L * Real.log B := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight, NumberField.logHeight₁_eq]
  have hfin : ∑ᶠ v : FinitePlace L, Real.posLog (v (θ : L)) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun v => ?_
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg v _),
      ← FinitePlace.norm_embedding_eq v]
    exact FinitePlace.norm_le_one L v.maximalIdeal θ
  have hinf : ∀ v : InfinitePlace L, (v.mult : ℝ) * Real.posLog (v (θ : L)) ≤
      v.mult * Real.log B := by
    intro v
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc Real.posLog (v (θ : L)) ≤ Real.posLog B :=
          Real.posLog_le_posLog (by linarith [apply_nonneg v (θ : L)]) (h v)
      _ = Real.log B := Real.posLog_eq_log (by rw [abs_of_nonneg (by linarith)]; exact hB)
  rw [hfin, add_zero]
  calc ∑ v : InfinitePlace L, (v.mult : ℝ) * Real.posLog (v (θ : L))
      ≤ ∑ v : InfinitePlace L, (v.mult : ℝ) * Real.log B := Finset.sum_le_sum fun v _ => hinf v
    _ = finrank ℚ L * Real.log B := by
        rw [← Finset.sum_mul]
        exact_mod_cast congrArg (fun m : ℕ => (m : ℝ) * Real.log B) InfinitePlace.sum_mult_eq

private theorem primitive_of_adjoin_index_ne_zero {θ : 𝓞 L}
    (h : (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≠ 0) :
    IntermediateField.adjoin ℚ {(θ : L)} = ⊤ := by
  set H := (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup with hH
  have hsub : ∀ z ∈ Algebra.adjoin ℤ {θ},
      ((z : 𝓞 L) : L) ∈ IntermediateField.adjoin ℚ {(θ : L)} := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.mp hx]
      exact IntermediateField.mem_adjoin_simple_self ℚ _
    | algebraMap r => simp
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | mul x y _ _ hx hy => simpa using mul_mem hx hy
  have hint : ∀ y : 𝓞 L, (y : L) ∈ IntermediateField.adjoin ℚ {(θ : L)} := by
    intro y
    have hmem : H.index • y ∈ Algebra.adjoin ℤ {θ} := H.nsmul_index_mem y
    have hm : (H.index : L) ≠ 0 := by exact_mod_cast h
    have e : (y : L) = (H.index : L)⁻¹ * ((H.index • y : 𝓞 L) : L) := by
      rw [nsmul_eq_mul]
      push_cast
      field_simp
    rw [e]
    exact mul_mem (inv_mem (natCast_mem _ _)) (hsub _ hmem)
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) x
  exact div_mem (hint a) (hint b)

private theorem importedKappa32_mono {m n : ℕ} (h : m ≤ n) :
    ArithmeticCore.Roth2.Subspace2.integralApproximationDegreeFactor m ≤ ArithmeticCore.Roth2.Subspace2.integralApproximationDegreeFactor n := by
  unfold ArithmeticCore.Roth2.Subspace2.integralApproximationDegreeFactor
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) (Nat.succ_le_succ h)

private theorem height_le_of_log_measure_bound {n d c cn K l D σ logMeasure H : ℝ} (hnNonneg : 0 ≤ n) (hnd : n ≤ d)
    (hSigmaNonneg14 : 0 ≤ σ) (hD0 : 0 ≤ D) (hCnNonneg2 : 0 ≤ cn) (hCnLeC : cn ≤ c) (hK1 : 1 ≤ K) (hLNonneg26 : 0 ≤ l)
    (hH : H ≤ n * (logMeasure + cn * (1 + D))) (hLogLe62 : logMeasure ≤ K * σ + l) :
    H ≤ (d * c + K + l + c + 1) * (D + n * (σ + 1)) := by
  set C : ℝ := d * c + K + l + c + 1 with hC
  have hdNonneg : 0 ≤ d := le_trans hnNonneg hnd
  have hc0 : 0 ≤ c := le_trans hCnNonneg2 hCnLeC
  have hdc : 0 ≤ d * c := mul_nonneg hdNonneg hc0
  have step : H ≤ n * (K * σ + l + cn + cn * D) :=
    le_trans hH (mul_le_mul_of_nonneg_left (by linarith) hnNonneg)
  have hA : K * (n * σ) ≤ C * (n * σ) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hnNonneg hSigmaNonneg14)
  have hB : (l + cn) * n ≤ C * n := mul_le_mul_of_nonneg_right (by linarith) hnNonneg
  have hD : n * cn * D ≤ C * D := by
    have h1 : n * cn ≤ d * c := mul_le_mul hnd hCnLeC hCnNonneg2 hdNonneg
    have h2 : d * c ≤ C := by linarith
    exact mul_le_mul_of_nonneg_right (h1.trans h2) hD0
  have e1 : n * (K * σ + l + cn + cn * D) = K * (n * σ) + (l + cn) * n + n * cn * D := by ring
  have e2 : C * (D + n * (σ + 1)) = C * (n * σ) + C * n + C * D := by ring
  linarith
private theorem exists_local_index_bound {d q : ℕ} (hq : q.Prime) (hL : finrank ℚ L ≤ d) :
    ∃ x : 𝓞 L, (Algebra.adjoin ℤ {x}).toSubmodule.toAddSubgroup.index ≠ 0 ∧
      padicValNat q (Algebra.adjoin ℤ {x}).toSubmodule.toAddSubgroup.index ≤
        padicValNat q ((d * (d - 1) / 2).factorial ^ d) := by
  have := Fact.mk hq
  set n := finrank ℚ L with hn
  let b : Basis (Fin n) ℤ (𝓞 L) := Module.finBasisOfFinrankEq ℤ (𝓞 L) (RingOfIntegers.rank L)
  obtain ⟨c, hc0, hcBound⟩ := exists_eval_small_padicVal hq (indexForm_totalDegree_le b)
    (discriminant_form_mod_prime_ne_zero b hq)
  refine ⟨∑ k, c k • b k, ?_, ?_⟩
  · rw [adjoin_index_eq_eval_indexForm b c]
    exact Int.natAbs_ne_zero.mpr hc0
  · rw [adjoin_index_eq_eval_indexForm b c]
    have hD : n * (n - 1) / 2 ≤ d * (d - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hL (Nat.sub_le_sub_right hL 1))
    have hWitness : padicValNat q (n * (n - 1) / 2).factorial ≤
        padicValNat q (d * (d - 1) / 2).factorial := by
      rw [← padicValNat_dvd_iff_le (Nat.factorial_ne_zero _)]
      exact pow_padicValNat_dvd.trans (Nat.factorial_dvd_factorial hD)
    calc _ ≤ n * padicValNat q (n * (n - 1) / 2).factorial := hcBound
      _ ≤ d * padicValNat q (d * (d - 1) / 2).factorial := Nat.mul_le_mul hL hWitness
      _ = padicValNat q ((d * (d - 1) / 2).factorial ^ d) := by rw [padicValNat.pow]

private theorem exists_primitive_index_height_bounds (d : ℕ) (hL : finrank ℚ L ≤ d)
    (S : Finset Nat.Primes) :
    ∃ θ : 𝓞 L, IntermediateField.adjoin ℚ {(θ : L)} = ⊤ ∧
      (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≠ 0 ∧
      (∀ q ∈ S, padicValNat (q : ℕ) (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤
        padicValNat (q : ℕ) (((d * (d - 1) / 2).factorial ^ d) ^ d)) ∧
      logHeight ![(1 : L), (θ : L)] ≤
        ((d * ArithmeticCore.Roth2.Subspace2.integralApproximationDegreeFactor d + 2 * ((d * (d - 1) / 2).factorial ^ d + 1) +
          ArithmeticCore.Roth2.Subspace2.integralApproximationDegreeFactor d + 1 : ℕ) : ℝ) *
        (Real.log |(discr L : ℝ)| + finrank ℚ L * (∑ q ∈ S, Real.log ((q : ℕ) : ℝ) + 1)) := by
  set c₁ : ℕ := (d * (d - 1) / 2).factorial ^ d with hc₁
  have hcOnePos : 0 < c₁ := pow_pos (Nat.factorial_pos _) _
  set c : ℝ := (ArithmeticCore.Roth2.Subspace2.integralApproximationDegreeFactor d : ℝ) with hc
  set K : ℝ := (c₁ : ℝ) + 1 with hK
  set l : ℝ := K * Real.log 2 with hl
  classical
  set E : ℕ → ℕ := fun q => padicValNat q c₁ with hE
  set T : Finset ℕ := insert 2 (S.image (fun q : Nat.Primes => (q : ℕ))) with hTDef
  have hTPrime : ∀ q ∈ T, q.Prime := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact Nat.prime_two
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hq
      exact p.2
  have hloc : ∀ q ∈ T, ∃ x : 𝓞 L, ∀ y : 𝓞 L, ∃ P : ℤ[X],
      (q : 𝓞 L) ^ E q * y - aeval x P ∈ Ideal.span {(q : 𝓞 L) ^ (E q + 1)} := by
    intro q hq
    obtain ⟨x, hx0, hxv⟩ := exists_local_index_bound (L := L) (hTPrime q hq) hL
    exact ⟨x, exists_aeval_mod_pow_of_index_bound (hTPrime q hq) hx0 hxv⟩
  choose! x hx using hloc
  obtain ⟨intElt, hθ₀⟩ := exists_simultaneous_prime_pow_congr T hTPrime (fun q => E q + 1) x
  set M : ℕ := ∏ q ∈ T, q ^ (E q + 1) with hM
  have hMPos : 0 < M := Finset.prod_pos fun q hq => pow_pos (hTPrime q hq).pos _
  obtain ⟨a, ha⟩ := exists_small_residue_representative3 intElt hMPos
  set θ : 𝓞 L := intElt - (M : 𝓞 L) * a with hθ
  have happ : ∀ q ∈ T, ∀ y : 𝓞 L, ∃ P : ℤ[X],
      (q : 𝓞 L) ^ E q * y - aeval θ P ∈ Ideal.span {(q : 𝓞 L) ^ (E q + 1)} := by
    intro q hq
    refine aeval_approx_of_congruent_generator (hx q hq) ?_
    have hPowSuccDvd : (q : 𝓞 L) ^ (E q + 1) ∣ (M : 𝓞 L) := by
      rw [hM]
      exact_mod_cast Nat.cast_dvd_cast (α := 𝓞 L)
        (Finset.dvd_prod_of_mem (fun q => q ^ (E q + 1)) hq)
    have e : θ - x q = (intElt - x q) - (M : 𝓞 L) * a := by rw [hθ]; ring
    rw [e]
    exact sub_mem (hθ₀ q hq) (Ideal.mem_span_singleton.mpr (dvd_mul_of_dvd_left hPowSuccDvd a))
  have h2 := index_bound_of_aeval_mod_pow Nat.prime_two (happ 2 (Finset.mem_insert_self _ _))
  refine ⟨θ, primitive_of_adjoin_index_ne_zero h2.1, h2.1, fun q hq => ?_, ?_⟩
  · have hb := (index_bound_of_aeval_mod_pow q.2
      (happ q (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq)))).2
    have := Fact.mk q.2
    calc _ ≤ finrank ℚ L * E q := hb
      _ ≤ d * E q := Nat.mul_le_mul_right _ hL
      _ = padicValNat q (c₁ ^ d) := by rw [padicValNat.pow]
  set n : ℕ := finrank ℚ L with hn
  set D : ℝ := Real.log |(discr L : ℝ)| with hD
  set cn : ℝ := (ArithmeticCore.Roth2.Subspace2.integralApproximationDegreeFactor n : ℝ) with hCnDef
  set σ : ℝ := ∑ q ∈ S, Real.log ((q : ℕ) : ℝ) with hσ
  have hD0 : 0 ≤ D := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero L))
  have hSigmaNonneg14 : 0 ≤ σ :=
    Finset.sum_nonneg fun q _ => Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Module.finrank_pos
  have hnd : (n : ℝ) ≤ d := by exact_mod_cast hL
  have hCnNonneg2 : 0 ≤ cn := by positivity
  have hCnLeC : cn ≤ c := by rw [hCnDef, hc]; exact_mod_cast importedKappa32_mono hL
  have hK1 : 1 ≤ K := by rw [hK]; linarith [(Nat.cast_nonneg c₁ : (0 : ℝ) ≤ c₁)]
  have hLNonneg26 : 0 ≤ l := mul_nonneg (by linarith) (Real.log_nonneg (by norm_num))
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hMPos
  set R : ℝ := Real.exp (cn * (1 + D)) with hR
  have hR1 : 1 ≤ R := Real.one_le_exp (by positivity)
  have hB := log_height_le_of_infinite_place_bound (θ := θ) (B := M * R) (by nlinarith) ha
  have hLogEq : Real.log (M * R) = Real.log M + cn * (1 + D) := by
    rw [Real.log_mul (by positivity) (by positivity), hR, Real.log_exp]
  have hExpLe : ∀ q ∈ T, E q ≤ c₁ := by
    intro q hq
    have h1 : q ^ E q ≤ c₁ := Nat.le_of_dvd hcOnePos pow_padicValNat_dvd
    have h2 : E q < q ^ E q := Nat.lt_pow_self (hTPrime q hq).one_lt
    omega
  set primeProd : ℕ := ∏ q ∈ T, q with hPrimeBound
  have hMLePow : M ≤ primeProd ^ (c₁ + 1) := by
    rw [hM, hPrimeBound, ← Finset.prod_pow]
    exact Finset.prod_le_prod fun q hq =>
      Nat.pow_le_pow_right (hTPrime q hq).pos (by have := hExpLe q hq; omega)
  have hLogProdLe : Real.log primeProd ≤ σ + Real.log 2 := by
    have hProdImageEq : ∏ q ∈ S.image (fun q : Nat.Primes => (q : ℕ)), ((q : ℕ) : ℝ) =
        ∏ q ∈ S, ((q : ℕ) : ℝ) :=
      Finset.prod_image fun a _ b _ h => Subtype.val_injective h
    have hOneLeProd : (1 : ℝ) ≤ ∏ q ∈ S, ((q : ℕ) : ℝ) := by
      have : 1 ≤ ∏ q ∈ S, (q : ℕ) := Finset.one_le_prod fun q _ => q.2.one_lt.le
      exact_mod_cast this
    have hProdLeTwoMul : (primeProd : ℝ) ≤ 2 * ∏ q ∈ S, ((q : ℕ) : ℝ) := by
      rw [hPrimeBound, Nat.cast_prod]
      by_cases hm : 2 ∈ S.image (fun q : Nat.Primes => (q : ℕ))
      · rw [hTDef, Finset.insert_eq_of_mem hm, hProdImageEq]
        nlinarith
      · rw [hTDef, Finset.prod_insert hm, hProdImageEq]
        push_cast
        rfl
    have hpos : ∀ q ∈ S, ((q : ℕ) : ℝ) ≠ 0 := fun q _ => by exact_mod_cast q.2.ne_zero
    calc Real.log primeProd ≤ Real.log (2 * ∏ q ∈ S, ((q : ℕ) : ℝ)) :=
          Real.log_le_log (by exact_mod_cast Finset.prod_pos fun q hq => (hTPrime q hq).pos) hProdLeTwoMul
      _ = Real.log 2 + σ := by
          rw [Real.log_mul (by norm_num) (Finset.prod_ne_zero_iff.mpr hpos), Real.log_prod hpos]
      _ = σ + Real.log 2 := add_comm _ _
  have hLogLe62 : Real.log M ≤ K * σ + l := by
    have hP0 : (0 : ℝ) < primeProd := by exact_mod_cast Finset.prod_pos fun q hq => (hTPrime q hq).pos
    calc Real.log M ≤ Real.log ((primeProd : ℝ) ^ (c₁ + 1)) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hMLePow)
      _ = K * Real.log primeProd := by rw [Real.log_pow, hK]; push_cast; ring
      _ ≤ K * (σ + Real.log 2) := mul_le_mul_of_nonneg_left hLogProdLe (by linarith)
      _ = K * σ + l := by rw [hl]; ring
  rw [hLogEq] at hB
  have hnNonneg : (0 : ℝ) ≤ n := le_trans zero_le_one hn1
  have hMain := height_le_of_log_measure_bound hnNonneg hnd hSigmaNonneg14 hD0 hCnNonneg2 hCnLeC hK1 hLNonneg26 hB hLogLe62
  refine hMain.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hlLeK : l ≤ K := by
    rw [hl]
    nlinarith
  rw [hc, hK] at *
  push_cast
  nlinarith

private theorem primrec_nat_pow4 : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem factorial_eq_nat_rec (n : ℕ) :
    n.factorial = Nat.rec (motive := fun _ => ℕ) 1 (fun y s => (y + 1) * s) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ih]

private theorem primrec_factorial7 : Primrec fun n : ℕ => n.factorial := by
  refine (Primrec.nat_rec₁ 1
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq ?_
  intro n
  exact (factorial_eq_nat_rec n).symm

private theorem computable_triangular_factorial_pow :
    Computable fun N : ℕ => (N * (N - 1) / 2).factorial ^ N :=
  primrec_nat_pow4.to_comp.comp
    (primrec_factorial7.to_comp.comp
      (Primrec.nat_div.to_comp.comp
        (Primrec.nat_mul.to_comp.comp Computable.id
          (Primrec.nat_sub.to_comp.comp Computable.id (Computable.const 1)))
        (Computable.const 2)))
    Computable.id

private theorem computable_importedKappa32 : Computable ArithmeticCore.Roth2.Subspace2.integralApproximationDegreeFactor :=
  show Computable fun N : ℕ => 2 * N * (N + 1) from
    Primrec.nat_mul.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id)
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 1))

theorem computable_primitive_element_bounds : ComputableSmallIndexPrimitive := by
  refine ⟨fun N => ((N * (N - 1) / 2).factorial ^ N) ^ N,
    fun N => N * ArithmeticCore.Roth2.Subspace2.integralApproximationDegreeFactor N + 2 * ((N * (N - 1) / 2).factorial ^ N + 1) +
      ArithmeticCore.Roth2.Subspace2.integralApproximationDegreeFactor N + 1, ?_, ?_, ?_⟩
  · exact primrec_nat_pow4.to_comp.comp computable_triangular_factorial_pow Computable.id
  · have hb := computable_triangular_factorial_pow
    have hc := computable_importedKappa32
    exact Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_add.to_comp.comp
          (Primrec.nat_mul.to_comp.comp Computable.id hc)
          (Primrec.nat_mul.to_comp.comp (Computable.const 2)
            (Primrec.nat_add.to_comp.comp hb (Computable.const 1))))
        hc)
      (Computable.const 1)
  · intro N d hd
    refine ⟨pow_pos (pow_pos (Nat.factorial_pos _) _) _, fun L _ _ hL S => ?_⟩
    exact exists_primitive_index_height_bounds N (hL.trans hd) S

end ArithmeticCore.AbelianHeights2
