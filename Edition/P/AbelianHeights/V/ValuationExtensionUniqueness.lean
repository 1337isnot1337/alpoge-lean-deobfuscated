/- Reading edition
Proves two valuation subrings of an algebraic extension with equal restriction to the base
field coincide, given an integrality condition, via monic integral polynomials satisfied
by elements.
-/

module

public import P.AbelianHeights.D.DerivationDenominatorReductionChain

@[expose] public section

noncomputable section

open Polynomial

namespace ArithmeticCore.AbelianHeights2

variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]

private theorem valuation_algebra_map_le_one_iff_mem_comap (W : ValuationSubring Ω) (a : F) :
    W.valuation (algebraMap F Ω a) ≤ 1 ↔ a ∈ W.comap (algebraMap F Ω) := by
  rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap]

private theorem valuation_algebra_map_lt_one_iff_comap (W : ValuationSubring Ω) (a : F) :
    W.valuation (algebraMap F Ω a) < 1 ↔ (W.comap (algebraMap F Ω)).valuation a < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or,
    ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

private theorem valuation_mul_lt_one_of_lt_one_of_le_one (W : ValuationSubring Ω) {a b : Ω}
    (ha : W.valuation a < 1) (hb : W.valuation b ≤ 1) : W.valuation (a * b) < 1 := by
  rw [map_mul]
  calc W.valuation a * W.valuation b ≤ W.valuation a * 1 := by gcongr
    _ = W.valuation a := mul_one _
    _ < 1 := ha

private theorem exists_monic_integral_of_inverse_relation (A : ValuationSubring F) {x : Ω} (hx : x ≠ 0)
    (P Q : F[X]) (hP : ∀ k, P.coeff k ∈ A) (hQ : ∀ k, Q.coeff k ∈ A)
    (h : aeval x P = aeval x⁻¹ Q) :
    ∃ p : F[X], p.Monic ∧ (∀ k, p.coeff k ∈ A) ∧ aeval (aeval x P) p = 0 := by
  classical
  let _ : Algebra A Ω := ((algebraMap F Ω).comp A.subtype).toAlgebra
  have hSmulCompat : ∀ (r : A) (z : Ω), r • z = algebraMap F Ω r * z := fun r z => Algebra.smul_def r z
  set d := P.natDegree + Q.natDegree
  let N : Submodule A Ω := Submodule.span A ↑((Finset.range (d + 1)).image (x ^ ·))
  have hgen : ∀ k ≤ d, x ^ k ∈ N := fun k hk =>
    Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2
      ⟨k, Finset.mem_range.2 (Nat.lt_succ_of_le hk), rfl⟩))
  have hPointwise : ∀ c : F, c ∈ A → ∀ k ≤ d, algebraMap F Ω c * x ^ k ∈ N := by
    intro c hc k hk
    have := N.smul_mem (⟨c, hc⟩ : A) (hgen k hk)
    rwa [hSmulCompat] at this
  have hstab : ∀ n ∈ N, aeval x P • n ∈ N := by
    intro n hn
    rw [smul_eq_mul]
    induction hn using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      have hk' := Finset.mem_range.1 hk
      by_cases hDegLe67 : Q.natDegree ≤ k
      · rw [h, aeval_eq_sum_range, Finset.sum_mul]
        refine N.sum_mem fun m hm => ?_
        have hm' := Finset.mem_range.1 hm
        have hPowMul6 : x⁻¹ ^ m * x ^ k = x ^ (k - m) := by
          rw [← pow_sub_mul_pow x (show m ≤ k by omega), inv_pow, mul_comm (x ^ (k - m)),
            ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hx), one_mul]
        rw [Algebra.smul_def, mul_assoc, hPowMul6]
        exact hPointwise _ (hQ m) _ (by omega)
      · rw [aeval_eq_sum_range, Finset.sum_mul]
        refine N.sum_mem fun m hm => ?_
        have hm' := Finset.mem_range.1 hm
        rw [Algebra.smul_def, mul_assoc, ← pow_add]
        exact hPointwise _ (hP m) _ (by omega)
    | zero => rw [mul_zero]; exact N.zero_mem
    | add a b _ _ ha hb => rw [mul_add]; exact N.add_mem ha hb
    | smul r a _ ha =>
      rw [hSmulCompat, mul_left_comm, ← hSmulCompat]
      exact N.smul_mem r ha
  have hN : N ≠ ⊥ := by
    intro hbot
    have h1 : x ^ 0 ∈ N := hgen 0 (Nat.zero_le _)
    rw [hbot, Submodule.mem_bot, pow_zero] at h1
    exact one_ne_zero h1
  obtain ⟨p, hpPow, hp⟩ := isIntegral_of_smul_mem_submodule N hN ⟨_, rfl⟩ (aeval x P) hstab
  refine ⟨p.map A.subtype, hpPow.map _, fun k => ?_, ?_⟩
  · rw [coeff_map]; exact (p.coeff k).2
  · rw [aeval_def, eval₂_map]
    exact hp

private theorem valuationSubring_le_of_comap_eq (W₁ W₂ : ValuationSubring Ω) (hAlgebraic33 : Algebra.IsAlgebraic F Ω)
    (hc : W₁.comap (algebraMap F Ω) = W₂.comap (algebraMap F Ω))
    (hS : ∀ (p : F[X]) (y : Ω), p.Monic → (∀ i, p.coeff i ∈ W₁.comap (algebraMap F Ω)) →
      aeval y p = 0 → W₁.valuation y < 1 → W₂.valuation (1 + y) < 1 → False) :
    W₁ ≤ W₂ := by
  classical
  intro x hx1
  by_contra hx2
  have hx0 : x ≠ 0 := by rintro rfl; exact hx2 W₂.zero_mem
  obtain ⟨p, hp0, hpx⟩ := hAlgebraic33.isAlgebraic x
  set A := W₁.comap (algebraMap F Ω)
  set v := A.valuation
  have hsupp : p.support.Nonempty := Polynomial.nonempty_support_iff.2 hp0
  obtain ⟨j₀, hjZero, hCoeffMax⟩ := p.support.exists_max_image (fun j => v (p.coeff j)) hsupp
  set S := p.support.filter (fun j => v (p.coeff j) = v (p.coeff j₀))
  have hSNe : S.Nonempty := ⟨j₀, Finset.mem_filter.2 ⟨hjZero, rfl⟩⟩
  set i := S.max' hSNe
  have hiS : i ∈ S := S.max'_mem hSNe
  have hiSupport : i ∈ p.support := (Finset.mem_filter.1 hiS).1
  have hValCoeffEq : v (p.coeff i) = v (p.coeff j₀) := (Finset.mem_filter.1 hiS).2
  set c := p.coeff i
  have hc0 : c ≠ 0 := Polynomial.mem_support_iff.1 hiSupport
  have hvc : 0 < v c := v.pos_iff.2 hc0
  have hle : ∀ j, v (p.coeff j) ≤ v c := by
    intro j
    by_cases hj : j ∈ p.support
    · rw [hValCoeffEq]; exact hCoeffMax j hj
    · rw [Polynomial.notMem_support_iff.1 hj, map_zero]; exact zero_le
  have hlt : ∀ j, i < j → v (p.coeff j) < v c := by
    intro j hij
    refine lt_of_le_of_ne (hle j) fun heq => ?_
    have hj : j ∈ p.support := by
      rw [Polynomial.mem_support_iff]
      intro h0
      rw [h0, map_zero] at heq
      exact hvc.ne heq
    have hjS : j ∈ S := Finset.mem_filter.2 ⟨hj, heq.trans hValCoeffEq⟩
    exact absurd (S.le_max' j hjS) (not_le.2 hij)
  set a : ℕ → F := fun j => p.coeff j / c with hA6
  have ha_mem : ∀ j, a j ∈ A := by
    intro j
    rw [← ValuationSubring.valuation_le_one_iff, hA6, map_div₀]
    exact (div_le_one₀ hvc).2 (hle j)
  have ha_lt : ∀ j, i < j → v (a j) < 1 := by
    intro j hij
    rw [hA6, map_div₀]
    exact (div_lt_one₀ hvc).2 (hlt j hij)
  have hca : ∀ j, algebraMap F Ω c * algebraMap F Ω (a j) = algebraMap F Ω (p.coeff j) := by
    intro j
    rw [← map_mul, hA6, mul_div_cancel₀ _ hc0]
  set n := p.natDegree
  set T := Finset.range (n + 1)
  have hBounds2 : i ≤ n := le_natDegree_of_mem_supp i hiSupport
  set P : F[X] := ∑ j ∈ T.filter (fun j => i < j), monomial (j - i) (a j) with hPEq
  set L : F[X] := ∑ j ∈ T.filter (fun j => j < i), monomial (i - j) (a j) with hLDef
  have hPx : aeval x P = ∑ j ∈ T.filter (fun j => i < j), algebraMap F Ω (a j) * x ^ (j - i) := by
    rw [hPEq, map_sum]
    simp only [aeval_monomial]
  have hLogAux2 : aeval x⁻¹ L = ∑ j ∈ T.filter (fun j => j < i),
      algebraMap F Ω (a j) * x⁻¹ ^ (i - j) := by
    rw [hLDef, map_sum]
    simp only [aeval_monomial]
  have hsplit : ∀ f : ℕ → Ω, ∑ j ∈ T, f j =
      f i + ∑ j ∈ T.filter (fun j => i < j), f j + ∑ j ∈ T.filter (fun j => j < i), f j := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not T (fun j => j < i),
      ← Finset.sum_filter_add_sum_filter_not (T.filter (fun j => ¬ j < i)) (fun j => i < j)]
    have h1 : (T.filter (fun j => ¬ j < i)).filter (fun j => i < j) =
        T.filter (fun j => i < j) := by
      ext j; simp only [Finset.mem_filter]; constructor
      · rintro ⟨⟨h, _⟩, h'⟩; exact ⟨h, h'⟩
      · rintro ⟨h, h'⟩; exact ⟨⟨h, by omega⟩, h'⟩
    have h2 : (T.filter (fun j => ¬ j < i)).filter (fun j => ¬ i < j) = {i} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_singleton, T, Finset.mem_range]
      constructor
      · rintro ⟨⟨_, h⟩, h'⟩; omega
      · rintro rfl; exact ⟨⟨by omega, by omega⟩, by omega⟩
    rw [h1, h2, Finset.sum_singleton]
    ring
  have hrel : 1 + aeval x P + aeval x⁻¹ L = 0 := by
    have hNonzero : x ^ i * algebraMap F Ω c ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hx0) ((_root_.map_ne_zero _).2 hc0)
    refine (mul_eq_zero.1 ?_).resolve_left hNonzero
    have hsum : aeval x p = ∑ j ∈ T, algebraMap F Ω (p.coeff j) * x ^ j := by
      rw [aeval_eq_sum_range]
      simp only [Algebra.smul_def, T, n]
    rw [hpx, hsplit] at hsum
    rw [hPx, hLogAux2, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, hsum]
    congr 1
    · congr 1
      · rw [mul_one, mul_comm]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hij := (Finset.mem_filter.1 hj).2
        have hPowMul6 : x ^ i * x ^ (j - i) = x ^ j := by
          rw [← pow_add]; congr 1; omega
        linear_combination (algebraMap F Ω c * algebraMap F Ω (a j)) * hPowMul6 + x ^ j * hca j
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hij := (Finset.mem_filter.1 hj).2
      have hPowMul6 : x ^ i * x⁻¹ ^ (i - j) = x ^ j := by
        rw [← pow_sub_mul_pow x hij.le, mul_comm (x ^ (i - j)), mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hx0, one_pow, mul_one]
      linear_combination (algebraMap F Ω c * algebraMap F Ω (a j)) * hPowMul6 + x ^ j * hca j
  have hy1 : W₁.valuation (aeval x P) < 1 := by
    rw [hPx]
    refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
    refine valuation_mul_lt_one_of_lt_one_of_le_one W₁ ((valuation_algebra_map_lt_one_iff_comap W₁ _).2
      (ha_lt j (Finset.mem_filter.1 hj).2)) ?_
    rw [map_pow]
    exact pow_le_one' ((ValuationSubring.valuation_le_one_iff _ _).2 hx1) _
  have hInvVal : W₂.valuation x⁻¹ < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or, inv_inv]
    exact Or.inr hx2
  have hy2 : W₂.valuation (1 + aeval x P) < 1 := by
    rw [show 1 + aeval x P = -aeval x⁻¹ L by linear_combination hrel, Valuation.map_neg, hLogAux2]
    refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
    have hij := (Finset.mem_filter.1 hj).2
    rw [mul_comm]
    refine valuation_mul_lt_one_of_lt_one_of_le_one W₂ ?_ ((valuation_algebra_map_le_one_iff_mem_comap W₂ _).2 (hc ▸ ha_mem j))
    rw [map_pow]
    exact pow_lt_one₀ zero_le hInvVal (by omega)
  have hQ : aeval x P = aeval x⁻¹ (-1 - L) := by
    rw [map_sub, map_neg, map_one]; linear_combination hrel
  have hCoeffEq33 : ∀ k, P.coeff k ∈ A := by
    intro k
    rw [hPEq, finsetSum_coeff]
    refine sum_mem fun j _ => ?_
    rw [coeff_monomial]
    split_ifs
    · exact ha_mem j
    · exact A.zero_mem
  have hCoeffMem24 : ∀ k, (-1 - L).coeff k ∈ A := by
    intro k
    have h1 : (1 : F[X]).coeff k ∈ A := by
      rw [coeff_one]
      split_ifs
      · exact A.one_mem
      · exact A.zero_mem
    have hL : L.coeff k ∈ A := by
      rw [hLDef, finsetSum_coeff]
      refine sum_mem fun j _ => ?_
      rw [coeff_monomial]
      split_ifs
      · exact ha_mem j
      · exact A.zero_mem
    rw [coeff_sub, coeff_neg]
    exact sub_mem (neg_mem h1) hL
  obtain ⟨q, hqm, hProduct, hq⟩ := exists_monic_integral_of_inverse_relation A hx0 P _ hCoeffEq33 hCoeffMem24 hQ
  exact hS q _ hqm hProduct hq hy1 hy2

theorem valuationSubring_eq_of_comap_eq : NoConflictGivesUniqueness := by
  intro hS F Ω _ _ _ hAlgebraic33 W₁ W₂ hH hc
  exact le_antisymm (valuationSubring_le_of_comap_eq W₁ W₂ hAlgebraic33 hc (hS F Ω W₁ W₂ hH hc))
    (valuationSubring_le_of_comap_eq W₂ W₁ hAlgebraic33 hc.symm (hS F Ω W₂ W₁ (hc ▸ hH) hc.symm))

end ArithmeticCore.AbelianHeights2
