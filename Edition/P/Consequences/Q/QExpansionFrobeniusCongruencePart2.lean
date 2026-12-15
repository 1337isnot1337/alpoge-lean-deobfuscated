/- Reading edition
Shows that for q-expansions with cyclotomic integer coefficients, f^l minus the conjugated
form at lτ has all coefficients in l times the cyclotomic integers, via multiplicativity
of expansions and Frobenius congruences.
-/

module
public import P.Consequences.I.IntegralQExpansionClosureMirrorPart2
public import P.Consequences.C.CyclotomicIntegersFrobeniusCongruencePart3
public import P.Consequences.H.HeckeDilationQExpansionsPart3

@[expose] public section
namespace ArithmeticResults

open UpperHalfPlane PowerSeries

private theorem HasShiftedQExpansion.mul_power_series {p A B : ℕ} [Fact p.Prime] {f g : ℍ → ℂ} {φ ψ : ℂ⟦X⟧}
    (hf : HasShiftedQExpansion p A f fun n => coeff n φ) (hg : HasShiftedQExpansion p B g fun n => coeff n ψ) :
    HasShiftedQExpansion p (A + B) (fun τ => f τ * g τ) fun n => coeff n (φ * ψ) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine ⟨hf.1.mul hg.1, fun τ => ?_⟩
  have h1 := hf.summable_norm_q_param hp τ
  have h2 := hg.summable_norm_q_param hp τ
  have H := (summable_norm_sum_mul_antidiagonal_of_summable_norm h1 h2).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1 h2, (hf.2 τ).tsum_eq,
    (hg.2 τ).tsum_eq] at H
  convert H using 1
  · funext n
    beta_reduce
    rw [coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hCeil => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hCeil
    rw [← hCeil, pow_add]
    ring
  · rw [pow_add]
    ring

private theorem HasShiftedQExpansion.pow6 {p A : ℕ} [Fact p.Prime] {f : ℍ → ℂ} {β : ℕ → ℂ}
    (hf : HasShiftedQExpansion p A f β) (k : ℕ) :
    HasShiftedQExpansion p (k * A) (fun τ => f τ ^ k) fun n => coeff n (mk β ^ k) := by
  have hf' : HasShiftedQExpansion p A f fun n => coeff n (mk β) := by simpa only [coeff_mk] using hf
  induction k with
  | zero =>
    refine ⟨hf.1.pow 0, fun τ => ?_⟩
    simp only [pow_zero, zero_mul, mul_one, coeff_one]
    convert hasSum_ite_eq 0 (1 : ℂ) using 1
    funext n
    split_ifs <;> simp_all
  | succ k ih =>
    have := ih.mul_power_series hf'
    simpa only [← pow_succ, ← add_one_mul] using this

private theorem coeff_pow_prime_sub_mem_span {R : Type*} [CommRing R] {l : ℕ} (hl : l.Prime)
    (φ : R⟦X⟧) (n : ℕ) :
    coeff n (φ ^ l) - (if l ∣ n then coeff (n / l) φ ^ l else 0) ∈ Ideal.span {(l : R)} := by
  by_cases hu : IsUnit (l : R)
  · rw [Ideal.span_singleton_eq_top.2 hu]
    exact Submodule.mem_top
  have := Fact.mk hl
  have := CharP.quotient R l hu
  set I := Ideal.span {(l : R)}
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
  set ψ := map (Ideal.Quotient.mk I) φ
  set g := trunc n.succ ψ
  have h1 : Ideal.Quotient.mk I (coeff n (φ ^ l)) = (g ^ l).coeff n := by
    rw [← coeff_map, map_pow, ← coeff_coe_trunc_of_lt n.lt_succ_self, ← trunc_trunc_pow,
      coeff_coe_trunc_of_lt n.lt_succ_self, ← Polynomial.coe_pow, Polynomial.coeff_coe]
  rw [h1, ← Polynomial.map_frobenius_expand l g, Polynomial.coeff_map,
    Polynomial.coeff_expand hl.pos]
  split_ifs with h
  · rw [frobenius_def, map_pow, ← Polynomial.coeff_coe,
      coeff_coe_trunc_of_lt (Nat.lt_succ_of_le (Nat.div_le_self n l)), coeff_map]
  · rw [map_zero, map_zero]

private theorem coe_mem_multiple_subgroup_of_span {S : Subring ℂ} {l : ℕ} {r : S}
    (h : r ∈ Ideal.span {(l : S)}) : (r : ℂ) ∈ multipleSubgroup S l := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h
  exact ⟨c, c.2, by push_cast; ring⟩

theorem HasQExpansionIn.pow_sub_twist_of_shifted_qexp (p l : ℕ) [Fact p.Prime] (hl : l.Prime)
    {σ : ℂ ≃+* ℂ} (hσ : σ (rootOfUnity p) = rootOfUnity p ^ l) {A : ℕ} {f f' : ℍ → ℂ}
    {β : ℕ → ℂ} (hβ : ∀ n, β n ∈ cyclotomicIntegers p) (hf : HasShiftedQExpansion p A f β)
    (hf' : HasShiftedQExpansion p A f' fun n => σ (β n)) :
    HasQExpansionIn p (multipleSubgroup (cyclotomicIntegers p) l) fun τ => f τ ^ l - f' (heckeAction l none τ) := by
  set S := cyclotomicIntegers p
  have hg := hf.pow6 l
  have hg' := hf'.hecke_action_none hl.pos
  refine ⟨l * A, fun n => coeff n (mk β ^ l) - if l ∣ n then σ (β (n / l)) else 0, fun n => ?_,
    hg.1.sub hg'.1, fun τ => ?_⟩
  · set β' : ℕ → S := fun m => ⟨β m, hβ m⟩
    have hAuxBound6 : mk β = map S.subtype (mk β') := by
      ext m
      simp [β']
    have hc : coeff n (mk β ^ l) = ((coeff n (mk β' ^ l) : S) : ℂ) := by
      rw [hAuxBound6, ← map_pow, coeff_map]
      rfl
    have hmem := coe_mem_multiple_subgroup_of_span (coeff_pow_prime_sub_mem_span hl (mk β') n)
    beta_reduce
    rw [hc]
    split_ifs with h
    · obtain ⟨d, hd, hde⟩ := cyclotomic_frobenius_congruence hl hσ (hβ (n / l))
      simp only [h, ite_true, coeff_mk] at hmem
      obtain ⟨e, he, hee⟩ := hmem
      push_cast at hee
      refine ⟨e - d, S.sub_mem he hd, ?_⟩
      linear_combination hee - hde
    · simpa [h] using hmem
  · convert (hg.2 τ).sub (hg'.2 τ) using 1
    · funext n
      ring
    · ring

end ArithmeticResults
