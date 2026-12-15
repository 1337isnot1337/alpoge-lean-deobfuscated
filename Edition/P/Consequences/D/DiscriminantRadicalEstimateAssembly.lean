/- Reading edition
Combines frame existence, inertia movement, matrix constraints, and weighted prime
estimates to bound the logarithmic discriminant radical for curves with Cartan normalizer
image.
-/

module
public import P.Consequences.S.SerreUniformityReductionStatements
import P.Consequences.F.FiniteTraceWitnessesForInertia
import P.Consequences.I.InertiaWitnessPrimeSumBound
import P.Consequences.P.PrimeVanishingOrdersOverNumberFields
import P.Consequences.R.RadicalAndDenominatorLogBounds

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem discr_radical_bound_of_frame_estimates : discriminantBoundAssembly := by
  intro hFE hIM hLP hStep12 hGEq3 B hB F _ _ W p d hW hp hd hForty hGrowthAux14 hBMax
  have : Fact p.Prime := ⟨hp⟩
  have hpThreshold : 1000 ≤ p := le_trans (by norm_num) hForty
  obtain ⟨L, _, _, ⟨f⟩⟩ := hFE F W p hpThreshold hW
  have : Finite (F →+* L) := finite_ringHom F
  let : Fintype (F →+* L) := Fintype.ofFinite _
  have hex := fun (a b : F →+* L) (hab : a ≠ b) =>
    exists_finite_inertia_trace_witnesses hLP hStep12 hB f hW hd hpThreshold hGrowthAux14 hBMax hab
  choose psiPrime M₀ hM5 apply_bound hPsiLift using hex
  set Ψ : (F →+* L) → (F →+* L) → Finset (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
    fun a b => if h : a ≠ b then psiPrime a b h else ∅ with hPsiDef2
  set M : (F →+* L) → (F →+* L) → ℕ := fun a b => if h : a ≠ b then M₀ a b h else 1 with hMDef
  have hΨ : ∀ a b, a ≠ b → (Ψ a b).card ≤ 6 * d ^ 2 + 2 ∧
      (∀ ψ ∈ Ψ a b, ψ.det ≠ 0 ∧ IsIsogenyAvoiding ψ (f.τ a) (f.τ b)) ∧
      ∀ (w : HeightOneSpectrum (𝓞 L)) (s : L ≃ₐ[ℚ] L), projectiveVanishingOrder w (6 * p * M a b : L) = 0 →
        0 ≤ projectiveVanishingOrder w (a (jInv2 W)) → (∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) →
        (s : L →+* L).comp a = b → ∃ ψ ∈ Ψ a b, ((f.S s a).adjugate * ψ).trace = 0 := by
    intro a b hab
    simp only [hPsiDef2, hMDef]
    split_ifs
    exact hPsiLift a b hab
  have hMPos : ∀ a b, 0 < M a b := by
    intro a b
    simp only [hMDef]
    split_ifs with h
    · exact hM5 a b h
    · exact one_pos
  have hSizeBound : ∀ a b, a ≠ b → M a b ≤ p ^ 2 := by
    intro a b hab
    simp only [hMDef]
    split_ifs
    exact apply_bound a b hab
  set input_bound_double_exp : Finset ((F →+* L) × (F →+* L)) := Finset.univ.filter (fun x => x.1 ≠ x.2)
  set prodM : ℕ := ∏ x ∈ input_bound_double_exp, M x.1 x.2 with hProdMax2
  have hProdMNeZero : prodM ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ => (hMPos x.1 x.2).ne'
  set P := (discr F).natAbs.primeFactors with hPEq
  have hPMem : ∀ l ∈ P, l.Prime ∧ (l : ℤ) ∣ discr F := by
    intro l hl
    rw [hPEq, Nat.mem_primeFactors] at hl
    exact ⟨hl.1, Int.natCast_dvd.mpr hl.2.1⟩
  set pole : ℕ → Prop := fun l =>
    ∃ v : HeightOneSpectrum (𝓞 F), (l : 𝓞 F) ∈ v.asIdeal ∧ 1 < v.valuation F (jInv2 W)
  set Q := P.filter (fun l => ¬ l ∣ 6 * p) with hQ
  set R := Q.filter (fun l => ¬ pole l) with hR
  have hsplit : ∑ l ∈ P, log (l : ℝ) = ∑ l ∈ P.filter (fun l => l ∣ 6 * p), log (l : ℝ) +
      (∑ l ∈ Q.filter pole, log (l : ℝ) + (∑ l ∈ R.filter (fun l => l ∣ prodM), log (l : ℝ) +
        ∑ l ∈ R.filter (fun l => ¬ l ∣ prodM), log (l : ℝ))) := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_filter_add_sum_filter_not,
      Finset.sum_filter_add_sum_filter_not]
  have h₁ : ∑ l ∈ P.filter (fun l => l ∣ 6 * p), log (l : ℝ) ≤ log (6 * p) := by
    have := sum_log_primes_le_log (m := 6 * p) (by positivity) (P.filter (fun l => l ∣ 6 * p))
      (fun l hl => ⟨(hPMem l (Finset.mem_filter.mp hl).1).1, (Finset.mem_filter.mp hl).2⟩)
    simpa using this
  have h₂ : ∑ l ∈ Q.filter pole, log (l : ℝ) ≤ d * logDenominatorRadical (jInv2 W) := by
    have := sum_log_primes_le_radical (jInv2 W) (Q.filter pole) (fun l hl => by
      rw [Finset.mem_filter, hQ, Finset.mem_filter] at hl
      exact ⟨(hPMem l hl.1.1).1, hl.2⟩)
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (logDenominatorRadical_nonneg _))
    exact_mod_cast hd
  have hLogP3 : 0 ≤ log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hcard : (input_bound_double_exp.card : ℝ) ≤ (d : ℝ) ^ 2 := by
    have h1 : input_bound_double_exp.card ≤ Fintype.card (F →+* L) ^ 2 := by
      calc input_bound_double_exp.card ≤ (Finset.univ : Finset ((F →+* L) × (F →+* L))).card :=
            Finset.card_filter_le _ _
        _ = Fintype.card (F →+* L) ^ 2 := by rw [Finset.card_univ, Fintype.card_prod, sq]
    have h2 : Fintype.card (F →+* L) ≤ d := by
      rw [← Nat.card_eq_fintype_card]; exact (card_ringHom_le_finrank F).trans hd
    exact_mod_cast h1.trans (Nat.pow_le_pow_left h2 2)
  have h₃ : ∑ l ∈ R.filter (fun l => l ∣ prodM), log (l : ℝ) ≤ 2 * d ^ 2 * log p := by
    have := sum_log_primes_le_log hProdMNeZero (R.filter (fun l => l ∣ prodM)) (fun l hl => by
      rw [Finset.mem_filter, hR, Finset.mem_filter, hQ, Finset.mem_filter] at hl
      exact ⟨(hPMem l hl.1.1.1).1, hl.2⟩)
    refine this.trans ?_
    rw [hProdMax2, Nat.cast_prod, Real.log_prod (fun x _ => by
      exact_mod_cast (hMPos x.1 x.2).ne')]
    calc ∑ x ∈ input_bound_double_exp, log (M x.1 x.2 : ℝ) ≤ ∑ _x ∈ input_bound_double_exp, 2 * log (p : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hx' : x.1 ≠ x.2 := (Finset.mem_filter.mp hx).2
          rw [show (2 : ℝ) * log (p : ℝ) = log ((p : ℝ) ^ 2) by rw [Real.log_pow]; norm_num]
          refine Real.log_le_log (by exact_mod_cast hMPos x.1 x.2) ?_
          exact_mod_cast hSizeBound x.1 x.2 hx'
      _ = input_bound_double_exp.card * (2 * log (p : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) ^ 2 * (2 * log (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 2 * d ^ 2 * log p := by ring
  have h₄ := log_prime_sum_le_of_inertia_witnesses hIM hGEq3 f hW hd hForty Ψ M hΨ (R.filter (fun l => ¬ l ∣ prodM))
    (fun l hl => by
      rw [Finset.mem_filter, hR, Finset.mem_filter, hQ, Finset.mem_filter] at hl
      refine ⟨(hPMem l hl.1.1.1).1, (hPMem l hl.1.1.1).2, hl.1.1.2, fun a b hab hdvd => hl.2 ?_, ?_⟩
      · exact hdvd.trans (Finset.dvd_prod_of_mem (fun x : (F →+* L) × (F →+* L) => M x.1 x.2)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩))
      · intro v hWitness
        by_contra hlt
        exact hl.1.2 ⟨v, hWitness, lt_of_not_ge hlt⟩)
  have hOneLeF : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hBasicBound : (1 : ℝ) ≤ d := by exact_mod_cast hOneLeF.trans hd
  have hDiff : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  have hh : 0 ≤ ht (jInv2 W) := div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hq : 0 < (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hp.pos) _
  have hT : 0 ≤ ht (jInv2 W) + log p ^ 3 := by positivity
  have hIterLin : (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) *
      (16 * 10 ^ 30 * d ^ 2 * (2 * ht (jInv2 W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ)) ≤
      10 ^ 33 * d ^ 6 * (ht (jInv2 W) + log p ^ 3) / (p : ℝ) ^ (1 / 4 : ℝ) := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hq]
    have hNormSq : (finrank ℚ F : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hDiff 2
    have hTPowLe3 : (6 * (d : ℝ) ^ 2 + 2) ≤ 8 * d ^ 2 := by nlinarith
    have hTwoDivT : 2 * ht (jInv2 W) + log p ^ 3 ≤ 2 * (ht (jInv2 W) + log p ^ 3) := by
      have : 0 ≤ log (p : ℝ) ^ 3 := by positivity
      linarith
    have hA : 0 ≤ 2 * ht (jInv2 W) + log (p : ℝ) ^ 3 := by positivity
    calc (finrank ℚ F : ℝ) ^ 2 * (6 * d ^ 2 + 2) * (16 * 10 ^ 30 * d ^ 2 * (2 * ht (jInv2 W) + log p ^ 3))
        ≤ (d : ℝ) ^ 2 * (8 * d ^ 2) * (16 * 10 ^ 30 * d ^ 2 * (2 * (ht (jInv2 W) + log p ^ 3))) := by
          gcongr
      _ = 256 * 10 ^ 30 * d ^ 6 * (ht (jInv2 W) + log p ^ 3) := by ring
      _ ≤ 10 ^ 33 * d ^ 6 * (ht (jInv2 W) + log p ^ 3) := by
          gcongr
          norm_num
  rw [log_naturalRadical_eq_sum, ← hPEq, hsplit]
  linarith

end ArithmeticResults.DegreeTheory
