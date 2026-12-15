/- Reading edition
Combines uniformizers and dimension bounds for functions with one allowed pole to derive a
rational or cubic model under the stated function field hypotheses.
-/

import P.Arithmetic.C.CubicTransferAndDiagonalCurveReductions

noncomputable section

namespace ArithmeticCore.PadicCubicGrowth

open Classical ArithmeticCore.ValuationComplexes Polynomial IntermediateField Module

namespace bounded_family_reduction

def singlePoleSpace (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] (P : ValuationSubring L) (π : L)
    (n : ℕ) : Submodule k L where
  carrier := {f | ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) →
    f * (if O = P then π ^ n else 1) ∈ O}
  add_mem' := by
    intro a b ha hb O hO
    simpa only [add_mul] using O.add_mem _ _ (ha O hO) (hb O hO)
  zero_mem' := by
    intro O _
    simp
  smul_mem' := by
    intro c f hf O hO
    simp only [Algebra.smul_def, mul_assoc]
    exact O.mul_mem _ _ (hO c) (hf O hO)

def Uniform2 {L : Type} [Field L] (P : ValuationSubring L) (π : L) : Prop :=
  π ≠ 0 ∧ P.valuation π < 1 ∧ ∀ f : L, f ≠ 0 → ∃ n : ℤ, P.valuation (f * π ^ n) = 1

theorem exists_constant_of_mem_all_valuations {k L : Type} [Field k] [Field L] [Algebra k L] (hC : IsCurveFunctionField k L) (f : L)
    (hf : ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → f ∈ O) :
    ∃ c : k, algebraMap k L c = f := by
  by_contra hNonzero
  push Not at hNonzero
  have hnot : f ∉ (integralClosure k L).toSubring := by
    intro hmem
    have hint : IsIntegral k f := hmem
    obtain ⟨c, hc⟩ := hC.2 f hint.isAlgebraic
    exact hNonzero c hc
  obtain ⟨V, hSubset2, hMapAux2⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hnot
  refine hMapAux2 (hf V fun c => hSubset2 ?_)
  show algebraMap k L c ∈ (integralClosure k L).toSubring
  exact isIntegral_algebraMap

theorem aeval_mem_valuation_subring9 {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L} (ht : t ∈ P)
    (p : k[X]) : aeval t p ∈ P := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a => rw [aeval_monomial]; exact mul_mem (hk a) (pow_mem ht n)

theorem valuation_constant_eq_one {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {c : k} (hc : c ≠ 0) :
    P.valuation (algebraMap k L c) = 1 := by
  have h1 := (P.valuation_le_one_iff _).2 (hk c)
  have h2 := (P.valuation_le_one_iff _).2 (hk c⁻¹)
  have h0 : 0 < P.valuation (algebraMap k L c) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]; exact (_root_.map_ne_zero _).2 hc
  rw [map_inv₀, map_inv₀, inv_le_one₀ h0] at h2
  exact le_antisymm h1 h2

theorem valuation_aeval_eq_one_of_coeff_zero {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) (p : k[X]) (hp : p.coeff 0 ≠ 0) :
    P.valuation (aeval t p) = 1 := by
  obtain ⟨r, hr⟩ := X_dvd_sub_C (p := p)
  have hsplit : aeval t p = algebraMap k L (p.coeff 0) + t * aeval t r := by
    have e : p = C (p.coeff 0) + X * r := by rw [← hr]; ring
    conv_lhs => rw [e]
    simp
  have htP : t ∈ P := (P.valuation_le_one_iff _).1 ht.le
  have hr1 : P.valuation (aeval t r) ≤ 1 :=
    (P.valuation_le_one_iff _).2 (aeval_mem_valuation_subring9 P hk htP r)
  have hlt : P.valuation (t * aeval t r) < P.valuation (algebraMap k L (p.coeff 0)) := by
    rw [valuation_constant_eq_one P hk hp, map_mul]
    exact (mul_le_of_le_one_right' hr1).trans_lt ht
  rw [hsplit, Valuation.map_add_eq_of_lt_left _ hlt, valuation_constant_eq_one P hk hp]

theorem valuation_aeval_eq_pow {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) (p : k[X]) (hp : aeval t p ≠ 0) :
    ∃ n : ℕ, P.valuation (aeval t p) = P.valuation t ^ n := by
  have hp0 : p ≠ 0 := by rintro rfl; exact hp (by simp)
  obtain ⟨q, hq, hdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  generalize rootMultiplicity 0 p = n at hq
  refine ⟨n, ?_⟩
  have hqPos2 : q.coeff 0 ≠ 0 := by
    intro h; apply hdvd; simpa [X_dvd_iff] using h
  rw [hq]
  simp only [map_mul, map_pow, aeval_X, map_zero, sub_zero]
  rw [valuation_aeval_eq_one_of_coeff_zero P hk ht q hqPos2, mul_one]

theorem valuation_adjoin_mul_pow_eq_pow {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) (a : L) (ha : a ∈ k⟮t⟯) (ha0 : a ≠ 0) :
    ∃ m n : ℕ, P.valuation a * P.valuation t ^ m = P.valuation t ^ n := by
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff k a).1 ha
  have hs : aeval t s ≠ 0 := by intro h; apply ha0; rw [h, div_zero]
  have hr : aeval t r ≠ 0 := by intro h; apply ha0; rw [h, zero_div]
  obtain ⟨m, hm⟩ := valuation_aeval_eq_pow P hk ht s hs
  obtain ⟨n, hn⟩ := valuation_aeval_eq_pow P hk ht r hr
  refine ⟨m, n, ?_⟩
  rw [← hm, ← hn, ← map_mul, div_mul_cancel₀ _ hs]

theorem sum_ne_zero_of_distinct_values {L : Type} [Field L] (P : ValuationSubring L) {ι : Type}
    [Fintype ι] (y : ι → L) (hy : ∃ i, y i ≠ 0)
    (hd : ∀ i j, i ≠ j → y i ≠ 0 → y j ≠ 0 → P.valuation (y i) ≠ P.valuation (y j)) :
    ∑ i, y i ≠ 0 := by
  obtain ⟨i0, hiBound3⟩ := hy
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun i => P.valuation (y i))
    ⟨i0, Finset.mem_univ _⟩
  have hyi : y i ≠ 0 := by
    intro h
    have := hi i0 (Finset.mem_univ _)
    rw [h, map_zero] at this
    exact hiBound3 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  have hpos : 0 < P.valuation (y i) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hyi)
  have hlt : P.valuation (∑ j ∈ Finset.univ.erase i, y j) < P.valuation (y i) := by
    apply Valuation.map_sum_lt _ hpos.ne'
    intro j hj
    rcases eq_or_ne (y j) 0 with h | h
    · rw [h, map_zero]; exact hpos
    · exact lt_of_le_of_ne (hi j (Finset.mem_univ _)) (hd j i (Finset.ne_of_mem_erase hj) h hyi)
  intro h
  have e := Valuation.map_add_eq_of_lt_left P.valuation hlt
  rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), h, map_zero] at e
  exact hyi ((Valuation.zero_iff _).1 e.symm)

theorem exists_equal_values_after_scaling {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L}
    (ht : P.valuation t < 1) [FiniteDimensional k⟮t⟯ L] (x : Fin (finrank k⟮t⟯ L + 1) → L)
    (hx : ∀ i, x i ≠ 0) : ∃ i j, i ≠ j ∧ ∃ m n : ℕ,
      P.valuation (x i) * P.valuation t ^ m = P.valuation (x j) * P.valuation t ^ n := by
  by_contra hcon
  push Not at hcon
  set v := P.valuation with hWitness
  have hli : LinearIndependent k⟮t⟯ x := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra hNonzero
    push Not at hNonzero
    apply sum_ne_zero_of_distinct_values P (fun i => (g i : L) * x i)
    · obtain ⟨i, hi⟩ := hNonzero
      exact ⟨i, mul_ne_zero (by simpa using hi) (hx i)⟩
    · intro i j hij hyi hyAux6 heq
      have hgi : (g i : L) ≠ 0 := left_ne_zero_of_mul hyi
      have hGMul : (g j : L) ≠ 0 := left_ne_zero_of_mul hyAux6
      obtain ⟨m768693, secondFactor, hi⟩ := valuation_adjoin_mul_pow_eq_pow P hk ht _ (g i).2 hgi
      obtain ⟨metric_and_inverse_scale_bounds, hLow5, hj⟩ := valuation_adjoin_mul_pow_eq_pow P hk ht _ (g j).2 hGMul
      rw [map_mul, map_mul] at heq
      apply hcon i j hij (secondFactor + metric_and_inverse_scale_bounds) (hLow5 + m768693)
      calc v (x i) * v t ^ (secondFactor + metric_and_inverse_scale_bounds)
          = v (x i) * (v (g i : L) * v t ^ m768693) * v t ^ metric_and_inverse_scale_bounds := by rw [hi, pow_add, mul_assoc]
        _ = (v (g i : L) * v (x i)) * (v t ^ m768693 * v t ^ metric_and_inverse_scale_bounds) := by ac_rfl
        _ = (v (g j : L) * v (x j)) * (v t ^ m768693 * v t ^ metric_and_inverse_scale_bounds) := by rw [heq]
        _ = v (x j) * (v (g j : L) * v t ^ metric_and_inverse_scale_bounds) * v t ^ m768693 := by ac_rfl
        _ = v (x j) * v t ^ (hLow5 + m768693) := by rw [hj, pow_add, mul_assoc]
    · exact hg
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

theorem mul_pow_lt_of_exponent_lt {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ a b : Γ}
    (hγ : 0 < γ) (hGamma2 : γ ≤ 1) (ha : γ ≤ a) (hb1 : b < 1) {m n : ℕ} (hmn : m < n) :
    b * γ ^ n < a * γ ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  have hd : γ ^ (d + 1) ≤ γ := by
    calc γ ^ (d + 1) = γ ^ d * γ := pow_succ _ _
      _ ≤ 1 * γ := mul_le_mul_left (pow_le_one' hGamma2 d) γ
      _ = γ := one_mul γ
  have h1 : b * γ ^ (d + 1) < a := by
    calc b * γ ^ (d + 1) < 1 * γ ^ (d + 1) := mul_lt_mul_of_pos_right hb1 (pow_pos hγ _)
      _ = γ ^ (d + 1) := one_mul _
      _ ≤ a := hd.trans ha
  rw [show m + d + 1 = (d + 1) + m by omega, pow_add, ← mul_assoc]
  exact mul_lt_mul_of_pos_right h1 (pow_pos hγ m)

theorem eq_of_scaled_eq_in_interval {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ a b : Γ}
    (hγ : 0 < γ) (ha : γ ≤ a) (hb : γ ≤ b) (hA7 : a < 1) (hb1 : b < 1) {m n : ℕ}
    (h : a * γ ^ m = b * γ ^ n) : a = b := by
  have hGamma2 : γ ≤ 1 := ha.trans hA7.le
  rcases lt_trichotomy m n with hmn | rfl | hmn
  · exact absurd h (ne_of_gt (mul_pow_lt_of_exponent_lt hγ hGamma2 ha hb1 hmn))
  · exact mul_right_cancel₀ (pow_ne_zero _ hγ.ne') h
  · exact absurd h (ne_of_lt (mul_pow_lt_of_exponent_lt hγ hGamma2 hb hA7 hmn))

theorem exists_pow_le_of_power_relation {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ c : Γ}
    (hγ : 0 < γ) (hGamma2 : γ ≤ 1) (hc : 0 < c) (hc1 : c < 1) {i j m n : ℕ} (hij : i < j)
    (h : c ^ i * γ ^ m = c ^ j * γ ^ n) : ∃ N : ℕ, γ ^ N ≤ c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have h' : γ ^ m = c ^ (d + 1) * γ ^ n := by
    apply mul_left_cancel₀ (pow_ne_zero i hc.ne')
    rw [h, show i + d + 1 = i + (d + 1) by omega, pow_add, mul_assoc]
  have hle : γ ^ m ≤ c * γ ^ n := by
    rw [h']
    have hcd : c ^ (d + 1) ≤ c := by
      calc c ^ (d + 1) = c ^ d * c := pow_succ _ _
        _ ≤ 1 * c := mul_le_mul_left (pow_le_one' hc1.le d) c
        _ = c := one_mul c
    exact mul_le_mul_left hcd _
  rcases le_or_gt n m with hnm | hnm
  · refine ⟨m - n, ?_⟩
    have e : γ ^ m = γ ^ (m - n) * γ ^ n := by rw [← pow_add, Nat.sub_add_cancel hnm]
    rw [e] at hle
    exact le_of_mul_le_mul_right hle (pow_pos hγ n)
  · exfalso
    have h1 : c * γ ^ n < γ ^ n := by
      calc c * γ ^ n < 1 * γ ^ n := mul_lt_mul_of_pos_right hc1 (pow_pos hγ n)
        _ = γ ^ n := one_mul _
    have h2 : γ ^ n ≤ γ ^ m := pow_le_pow_right_of_le_one' hGamma2 hnm.le
    exact absurd (hle.trans_lt h1) (not_lt.2 h2)

theorem exists_parameter_pow_le_value {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L} (hPos12 : t ≠ 0)
    (ht : P.valuation t < 1) [FiniteDimensional k⟮t⟯ L] (f : L) (hfNeZero2 : f ≠ 0)
    (hf : P.valuation f < 1) : ∃ N : ℕ, P.valuation t ^ N ≤ P.valuation f := by
  obtain ⟨i, j, hij, m, n, h⟩ :=
    exists_equal_values_after_scaling P hk ht (fun i => f ^ (i : ℕ)) (fun i => pow_ne_zero _ hfNeZero2)
  simp only [map_pow] at h
  have hγ : 0 < P.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hPos12)
  have hc : 0 < P.valuation f := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hfNeZero2)
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with hlt | hlt
  · exact exists_pow_le_of_power_relation hγ ht.le hc hf hlt h
  · exact exists_pow_le_of_power_relation hγ ht.le hc hf hlt h.symm

theorem finite_values_in_parameter_interval {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) {t : L} (hPos12 : t ≠ 0)
    (ht : P.valuation t < 1) [FiniteDimensional k⟮t⟯ L] :
    {a : P.ValueGroup | ∃ f : L, P.valuation f = a ∧ P.valuation t ≤ a ∧ a < 1}.Finite := by
  by_contra hinf
  set e := Set.Infinite.natEmbedding _ hinf
  have homogeneous_eq_span_variable_pow : ∀ i : ℕ, ∃ f : L, P.valuation f = (e i : P.ValueGroup) := fun i => by
    obtain ⟨f, hf, -⟩ := (e i).2
    exact ⟨f, hf⟩
  choose f hf using homogeneous_eq_span_variable_pow
  have hmem : ∀ i, P.valuation t ≤ P.valuation (f i) ∧ P.valuation (f i) < 1 := fun i => by
    obtain ⟨_, _, h1, h2⟩ := (e i).2
    rw [hf]
    exact ⟨h1, h2⟩
  have hγ : 0 < P.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hPos12)
  have hNonzero : ∀ i, f i ≠ 0 := fun i =>
    (Valuation.ne_zero_iff _).1 (hγ.trans_le (hmem i).1).ne'
  obtain ⟨i, j, hij, m, n, h⟩ :=
    exists_equal_values_after_scaling P hk ht (fun i => f (i : ℕ)) (fun i => hNonzero i)
  apply hij
  apply Fin.val_injective
  apply e.injective
  apply Subtype.ext
  rw [← hf, ← hf]
  exact eq_of_scaled_eq_in_interval hγ (hmem i).1 (hmem j).1 (hmem i).2 (hmem j).2 h

theorem exists_pow_le_of_finite_interval {L : Type} [Field L] (P : ValuationSubring L) {t π : L}
    (hfin : {a : P.ValueGroup | ∃ f : L, P.valuation f = a ∧ P.valuation t ≤ a ∧ a < 1}.Finite)
    (hPiNeZero : 0 < P.valuation π) (hPiValue : P.valuation π < 1) :
    ∃ M : ℕ, P.valuation π ^ M ≤ P.valuation t := by
  by_contra hcon
  push Not at hcon
  have hanti := pow_right_strictAnti₀ hPiNeZero hPiValue
  apply Set.infinite_range_of_injective (f := fun M : ℕ => P.valuation π ^ (M + 1))
    (hanti.injective.comp (add_left_injective 1))
  apply hfin.subset
  rintro _ ⟨M, rfl⟩
  refine ⟨π ^ (M + 1), map_pow _ _ _, (hcon _).le, ?_⟩
  have := hanti (Nat.succ_pos M)
  simpa using this

theorem value_eq_pow_of_maximal_value {L : Type} [Field L] (P : ValuationSubring L) {t π : L}
    (hPiTrans : P.valuation t ≤ P.valuation π) (hPiNeZero : 0 < P.valuation π)
    (hmax : ∀ f : L, P.valuation t ≤ P.valuation f → P.valuation f < 1 →
      P.valuation f ≤ P.valuation π) (K : ℕ) :
    ∀ f : L, P.valuation π ^ K ≤ P.valuation f → P.valuation f < 1 →
      ∃ n : ℕ, P.valuation f = P.valuation π ^ n := by
  induction K with
  | zero =>
    intro f h1 h2
    rw [pow_zero] at h1
    exact absurd h2 (not_lt.2 h1)
  | succ K ih =>
    intro f hK hf1
    by_cases hfπ : P.valuation π ≤ P.valuation f
    · exact ⟨1, by rw [pow_one]; exact le_antisymm (hmax f (hPiTrans.trans hfπ) hf1) hfπ⟩
    · push Not at hfπ
      have hPiNe : π ≠ 0 := (Valuation.ne_zero_iff _).1 hPiNeZero.ne'
      obtain ⟨n, hn⟩ := ih (f / π) (by rw [map_div₀, le_div_iff₀ hPiNeZero, ← pow_succ]; exact hK)
        (by rw [map_div₀, div_lt_one₀ hPiNeZero]; exact hfπ)
      refine ⟨n + 1, ?_⟩
      have e : f = f / π * π := (div_mul_cancel₀ f hPiNe).symm
      rw [e, map_mul, hn, pow_succ]

theorem exists_small_parameter_finite_ext {k L : Type} [Field k] [Field L] [Algebra k L]
    (hC : IsCurveFunctionField k L) (P : ValuationSubring L) (hP : P ∈ points2 k L) :
    ∃ t : L, t ≠ 0 ∧ P.valuation t < 1 ∧ FiniteDimensional k⟮t⟯ L := by
  obtain ⟨⟨s, hs, hfin⟩, -⟩ := hC
  obtain ⟨hk, hres⟩ := hP
  by_cases hsP : s ∈ P
  · obtain ⟨c, hc⟩ := hres s hsP
    refine ⟨s - algebraMap k L c, ?_, hc, ?_⟩
    · intro h
      apply hs
      rw [sub_eq_zero] at h
      rw [h]
      exact isAlgebraic_algebraMap c
    · have e : k⟮s - algebraMap k L c⟯ = k⟮s⟯ := by
        apply le_antisymm
        · exact adjoin_simple_le_iff.2
            (sub_mem (mem_adjoin_simple_self k s) (IntermediateField.algebraMap_mem _ c))
        · apply adjoin_simple_le_iff.2
          have := add_mem (mem_adjoin_simple_self k (s - algebraMap k L c))
            (IntermediateField.algebraMap_mem k⟮s - algebraMap k L c⟯ c)
          simpa using this
      rw [e]
      exact hfin
  · have hs0 : s ≠ 0 := fun h => hsP (h ▸ P.zero_mem)
    refine ⟨s⁻¹, inv_ne_zero hs0, ?_, ?_⟩
    · have : 1 < P.valuation s := by
        rw [← not_le, P.valuation_le_one_iff]
        exact hsP
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ this
    · have e : k⟮s⁻¹⟯ = k⟮s⟯ := by
        apply le_antisymm
        · exact adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k s))
        · apply adjoin_simple_le_iff.2
          simpa using inv_mem (mem_adjoin_simple_self k s⁻¹)
      rw [e]
      exact hfin

theorem exists_uniformizer_at_point {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hC : IsCurveFunctionField k L) (P : ValuationSubring L) (hP : P ∈ points2 k L) : ∃ π : L, Uniform2 P π := by
  obtain ⟨t, hPos12, ht, hfin⟩ := exists_small_parameter_finite_ext hC P hP
  have hk : ∀ c : k, algebraMap k L c ∈ P := hP.1
  have hγ : 0 < P.valuation t := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hPos12)
  obtain ⟨a, ⟨π, hPiVanish, hPiTrans, hPiValue⟩, hmax⟩ := Set.exists_max_image _ id
    (finite_values_in_parameter_interval P hk hPos12 ht) ⟨P.valuation t, t, rfl, le_rfl, ht⟩
  subst hPiVanish
  have hPiNeZero : 0 < P.valuation π := hγ.trans_le hPiTrans
  have hMaximal : ∀ f : L, P.valuation t ≤ P.valuation f → P.valuation f < 1 →
      P.valuation f ≤ P.valuation π := fun f h1 h2 => hmax _ ⟨f, rfl, h1, h2⟩
  obtain ⟨M, hM⟩ := exists_pow_le_of_finite_interval P (finite_values_in_parameter_interval P hk hPos12 ht) hPiNeZero hPiValue
  have hLow4 : ∀ f : L, f ≠ 0 → P.valuation f < 1 →
      ∃ n : ℕ, P.valuation f = P.valuation π ^ n := by
    intro f hfNeZero2 hf1
    obtain ⟨N, hN⟩ := exists_parameter_pow_le_value P hk hPos12 ht f hfNeZero2 hf1
    apply value_eq_pow_of_maximal_value P hPiTrans hPiNeZero hMaximal (M * N) f _ hf1
    calc P.valuation π ^ (M * N) = (P.valuation π ^ M) ^ N := pow_mul _ _ _
      _ ≤ P.valuation t ^ N := pow_le_pow_left' hM N
      _ ≤ P.valuation f := hN
  refine ⟨π, (Valuation.ne_zero_iff _).1 hPiNeZero.ne', hPiValue, ?_⟩
  intro f hfNeZero2
  rcases lt_trichotomy (P.valuation f) 1 with h | h | h
  · obtain ⟨n, hn⟩ := hLow4 f hfNeZero2 h
    refine ⟨-(n : ℤ), ?_⟩
    rw [map_mul, map_zpow₀, hn, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hPiNeZero.ne')]
  · exact ⟨0, by rw [zpow_zero, mul_one, h]⟩
  · have hf' : P.valuation f⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ h
    obtain ⟨n, hn⟩ := hLow4 f⁻¹ (inv_ne_zero hfNeZero2) hf'
    refine ⟨n, ?_⟩
    rw [map_inv₀] at hn
    rw [map_mul, map_zpow₀, zpow_natCast, ← hn, mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 hfNeZero2)]

theorem finite_dimensional_of_transcendental2 {k L : Type} [Field k] [Field L] [Algebra k L] (hC : IsCurveFunctionField k L) (t : L)
    (ht : Transcendental k t) : FiniteDimensional k⟮t⟯ L := by
  obtain ⟨⟨t0, hPos12, hfin⟩, -⟩ := hC
  have : Algebra.IsAlgebraic k⟮t0⟯ L := Algebra.IsAlgebraic.of_finite k⟮t0⟯ L
  have halg : IsAlgebraic k⟮t⟯ t0 :=
    isAlgebraic_adjoin_iff.mpr (.adjoin_singleton hPos12 ht
      (isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic t)))
  let fieldTX := IntermediateField.restrictScalars k k⟮t⟯⟮t0⟯
  let fieldXT := IntermediateField.restrictScalars k k⟮t0⟯⟮t⟯
  let : Algebra k⟮t⟯ fieldTX := k⟮t⟯⟮t0⟯.algebra
  let : Module k⟮t⟯ fieldTX := Algebra.toModule
  let : SMul k⟮t⟯ fieldTX := Algebra.toSMul
  let : Algebra k⟮t0⟯ fieldXT := k⟮t0⟯⟮t⟯.algebra
  let : Module k⟮t0⟯ fieldXT := Algebra.toModule
  let : SMul k⟮t0⟯ fieldXT := Algebra.toSMul
  have : FiniteDimensional k⟮t⟯ fieldTX :=
    adjoin.finiteDimensional (isAlgebraic_iff_isIntegral.mp halg)
  have : FiniteDimensional fieldTX L := by
    unfold fieldTX
    rw [adjoin_simple_comm]
    have : IsScalarTower k⟮t0⟯ fieldXT L := isScalarTower_mid' k⟮t0⟯⟮t⟯
    exact .right k⟮t0⟯ fieldXT L
  have : IsScalarTower k⟮t⟯ fieldTX L := isScalarTower_mid' k⟮t⟯⟮t0⟯
  exact .trans k⟮t⟯ fieldTX L

theorem mem_all_valuations_iff_integral2 {k L : Type} [Field k] [Field L] [Algebra k L] (t f : L) :
    (∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → t ∈ O → f ∈ O) ↔
      f ∈ integralClosure (Algebra.adjoin k {t}) L := by
  have h := iInf_valuationSubring_superset (K := L) (s := Set.range (algebraMap k L) ∪ {t})
  rw [← Algebra.adjoin_eq_ring_closure] at h
  have key : f ∈ (integralClosure (Algebra.adjoin k {t}).toSubring L).toSubring ↔
      f ∈ integralClosure (Algebra.adjoin k {t}) L := Iff.rfl
  rw [← key, ← h, Subring.mem_iInf]
  constructor
  · rintro hf ⟨V, hV⟩
    exact hf V (fun c => hV (Or.inl ⟨c, rfl⟩)) (hV (Or.inr rfl))
  · intro hf O hk ht
    refine hf ⟨O, ?_⟩
    rintro x (⟨c, rfl⟩ | hx)
    · exact hk c
    · rw [Set.mem_singleton_iff.mp hx]
      exact ht

theorem exists_common_polynomial_denominator2 {k L : Type} [Field k] [Field L] [Algebra k L] (t : L) {ι : Type}
    [Fintype ι] (g : ι → k⟮t⟯) :
    ∃ D : k[X], aeval t D ≠ 0 ∧ ∀ l, ∃ P : k[X], aeval t P = (g l : L) * aeval t D := by
  classical
  have h1 : ∀ l, ∃ P Q : k[X], aeval t Q ≠ 0 ∧ (g l : L) = aeval t P / aeval t Q := by
    intro l
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k (g l : L)).1 (g l).2
    by_cases hs : aeval t s = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [hrs, hs]
      simp
    · exact ⟨r, s, hs, hrs⟩
  choose P Q hQ hPQ using h1
  refine ⟨∏ l, Q l, ?_, fun l => ⟨P l * ∏ l' ∈ Finset.univ.erase l, Q l', ?_⟩⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun l _ => hQ l
  · rw [← Finset.mul_prod_erase Finset.univ Q (Finset.mem_univ l), hPQ l]
    simp only [map_mul, map_prod]
    field_simp [hQ l]

theorem independent_mod_pow_card_le {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hC : IsCurveFunctionField k L) (t : L) (ht : Transcendental k t) (n m : ℕ) (s : Fin m → L)
    (hs : ∀ i, s i ∈ integralClosure (Algebra.adjoin k {t}) L)
    (hind : ∀ c : Fin m → k,
      (∑ i, c i • s i) * (t ^ n)⁻¹ ∈ integralClosure (Algebra.adjoin k {t}) L → c = 0) :
    m ≤ n * finrank k⟮t⟯ L := by
  classical
  set S := integralClosure (Algebra.adjoin k {t}) L with hS
  have hPos12 : t ≠ 0 := ht.ne_zero
  have hinj : Function.Injective (aeval (R := k) t) := transcendental_iff_injective.mp ht
  letI : Algebra k[X] L := (aeval (R := k) t).toRingHom.toAlgebra
  have hOff2 : ∀ (p : k[X]) (x : L), p • x = aeval t p * x := fun p x => Algebra.smul_def p x
  have : Module.IsTorsionFree k[X] L := Module.IsTorsionFree.of_smul_eq_zero fun r x h => by
    rw [hOff2] at h
    rcases mul_eq_zero.mp h with h | h
    · left
      exact hinj (by simpa using h)
    · right
      exact h
  have hA : ∀ p : k[X], aeval t p ∈ S := fun p =>
    (mem_integralClosure_iff _ _).2
      (isIntegral_algebraMap (R := Algebra.adjoin k {t}) (A := L)
        (x := ⟨aeval t p, Polynomial.aeval_mem_adjoin_singleton k t⟩))
  set M : Submodule k[X] L := Submodule.span k[X] (Set.range s) with hM
  have hMLe4 : ∀ x ∈ M, x ∈ S := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hs i
    | zero => exact S.zero_mem
    | add x y _ _ hx hy => exact S.add_mem hx hy
    | smul a x _ hx =>
      rw [hOff2]
      exact S.mul_mem (hA a) hx
  have : Module.Finite k[X] M := Module.Finite.span_of_finite _ (Set.finite_range s)
  have : Module.Free k[X] M := Module.free_of_finite_type_torsion_free'
  set b := Module.Free.chooseBasis k[X] M with hb
  have : FiniteDimensional k⟮t⟯ L := finite_dimensional_of_transcendental2 hC t ht
  have hr : Fintype.card (Module.Free.ChooseBasisIndex k[X] M) ≤ finrank k⟮t⟯ L := by
    apply LinearIndependent.fintype_card_le_finrank (b := fun l => ((b l : M) : L))
    rw [Fintype.linearIndependent_iff]
    intro g hg l
    obtain ⟨D, hD, hP⟩ := exists_common_polynomial_denominator2 t g
    choose P hP using hP
    have h0 : ∑ l, P l • b l = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, hOff2, hP, ZeroMemClass.coe_zero]
      have := congrArg (fun z => aeval t D * z) hg
      simp only [mul_zero, Finset.mul_sum] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [Algebra.smul_def]
      change (g l' : L) * aeval t D * (b l' : L) = aeval t D * ((g l' : L) * (b l' : L))
      ring
    have hPl := Fintype.linearIndependent_iff.mp b.linearIndependent P h0 l
    have := hP l
    rw [hPl, map_zero] at this
    exact Subtype.ext ((mul_eq_zero.mp this.symm).resolve_right hD)
  have hmem : ∀ i, s i ∈ M := fun i => Submodule.subset_span ⟨i, rfl⟩
  let v : Fin m → (Module.Free.ChooseBasisIndex k[X] M × Fin n → k) := fun i hLabel =>
    (b.repr ⟨s i, hmem i⟩ hLabel.1).coeff hLabel.2
  have hWitness : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc0 : c = 0 := by
      apply hind c
      set x : M := ∑ i, (C (c i)) • (⟨s i, hmem i⟩ : M) with hx
      have hxL : (x : L) = ∑ i, c i • s i := by
        simp only [hx, Submodule.coe_sum, Submodule.coe_smul, hOff2, aeval_C, Algebra.smul_def]
      have hSelection : ∀ l, ∀ j < n, (b.repr x l).coeff j = 0 := by
        intro l j hj
        have := congrFun hc (l, ⟨j, hj⟩)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v] at this
        rw [← this, hx, map_sum]
        simp only [map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
          smul_eq_mul, finsetSum_coeff, coeff_C_mul]
      have hWeightEq : ∀ l, X ^ n ∣ b.repr x l := fun l => X_pow_dvd_iff.2 (hSelection l)
      choose q hq using hWeightEq
      have hxy : x = (X ^ n : k[X]) • ∑ l, q l • b l := by
        conv_lhs => rw [← b.sum_repr x]
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hq l, mul_smul]
      rw [← hxL, hxy, Submodule.coe_smul, hOff2, map_pow, aeval_X, mul_comm,
        ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n hPos12), one_mul]
      exact hMLe4 _ (Submodule.coe_mem _)
    intro i
    rw [hc0]
    rfl
  have hm := hWitness.fintype_card_le_finrank
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hm
  calc m ≤ Fintype.card (Module.Free.ChooseBasisIndex k[X] M) * n := hm
    _ ≤ finrank k⟮t⟯ L * n := Nat.mul_le_mul_right n hr
    _ = n * finrank k⟮t⟯ L := Nat.mul_comm _ _

theorem exists_prime_valuation_center {L S : Type} [Field L] [CommRing S] [Algebra S L]
    (O : ValuationSubring L) (hO : ∀ s : S, algebraMap S L s ∈ O) :
    ∃ Q : Ideal S, Q.IsPrime ∧ ∀ s, s ∈ Q ↔ O.valuation (algebraMap S L s) < 1 := by
  let φ : S →+* O := (algebraMap S L).codRestrict O hO
  refine ⟨Ideal.comap φ (IsLocalRing.maximalIdeal O), inferInstance, fun s => ?_⟩
  rw [Ideal.mem_comap]
  exact ValuationSubring.valuation_lt_one_iff O (φ s)

theorem local_divisibility_dichotomy {S : Type} [CommRing S] [IsDedekindDomain S] (Q : Ideal S)
    [hQ : Q.IsMaximal] (c d : S) (hc : c ≠ 0) (hd : d ≠ 0) :
    ∃ z, z ∉ Q ∧ ∃ s, z * c = d * s ∨ (z * d = c * s ∧ s ∈ Q) := by
  have hc' : Ideal.span {c} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hc
  have hd' : Ideal.span {d} ≠ ⊥ := by rw [Ne, Ideal.span_singleton_eq_bot]; exact hd
  obtain ⟨IsHeightData, hWitness2, hcBound3⟩ := Ideal.eq_prime_pow_mul_coprime hc' Q
  obtain ⟨thetaNonvanishingDomain, hJAux2, hDistLe5⟩ := Ideal.eq_prime_pow_mul_coprime hd' Q
  generalize Multiset.count Q _ = γ at hcBound3
  generalize Multiset.count Q _ = δ at hDistLe5
  have hLogNorm3 : ∀ J : Ideal S, Q ⊔ J = ⊤ → ¬ J ≤ Q := fun J hIndexJ hle =>
    hQ.ne_top (by rw [← hIndexJ, sup_eq_left.mpr hle])
  rcases le_or_gt δ γ with h | h
  · obtain ⟨z, hzJ, hZero2⟩ := SetLike.not_le_iff_exists.mp (hLogNorm3 thetaNonvanishingDomain hJAux2)
    have hMem37 : c ∈ Q ^ δ := by
      have : c ∈ Ideal.span {c} := Ideal.mem_span_singleton_self c
      rw [hcBound3] at this
      have h1 : c ∈ Q ^ γ := Ideal.mul_le_left this
      exact Ideal.pow_le_pow_right (I := Q) h h1
    have hInput5 : z * c ∈ Ideal.span {d} := by
      rw [hDistLe5, mul_comm (Q ^ δ)]
      exact Ideal.mul_mem_mul hzJ hMem37
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp hInput5
    exact ⟨z, hZero2, s, Or.inl (by rw [← hs]; ring)⟩
  · obtain ⟨z, hzJ, hZero2⟩ := SetLike.not_le_iff_exists.mp (hLogNorm3 IsHeightData hWitness2)
    have hdmem : d ∈ Q ^ (γ + 1) := by
      have : d ∈ Ideal.span {d} := Ideal.mem_span_singleton_self d
      rw [hDistLe5] at this
      have h1 : d ∈ Q ^ δ := Ideal.mul_le_left this
      exact Ideal.pow_le_pow_right (I := Q) h h1
    have hZAux2 : z * d ∈ Ideal.span {c} * Q := by
      have e : Ideal.span {c} * Q = IsHeightData * Q ^ (γ + 1) := by rw [hcBound3]; ring
      rw [e]
      exact Ideal.mul_mem_mul hzJ hdmem
    obtain ⟨s, hsAux4, hs⟩ := Ideal.mem_span_singleton_mul.mp hZAux2
    exact ⟨z, hZero2, s, Or.inr ⟨hs.symm, hsAux4⟩⟩

theorem valuation_subring_le_of_same_center {L S : Type} [Field L] [CommRing S] [IsDedekindDomain S]
    [Algebra S L] [IsFractionRing S L] (O P : ValuationSubring L) (Q : Ideal S) [Q.IsMaximal]
    (hO : ∀ s : S, algebraMap S L s ∈ O) (hP : ∀ s : S, algebraMap S L s ∈ P)
    (hMemO11 : ∀ s, s ∈ Q ↔ O.valuation (algebraMap S L s) < 1)
    (hQP : ∀ s, s ∈ Q ↔ P.valuation (algebraMap S L s) < 1) : O ≤ P := by
  intro x hx
  by_contra hxP
  have hx0 : x ≠ 0 := fun h => hxP (h ▸ P.zero_mem)
  have hyAux2 : P.valuation x⁻¹ < 1 := by
    have hle : P.valuation x⁻¹ ≤ 1 :=
      (P.valuation_le_one_iff _).mpr ((P.mem_or_inv_mem x).resolve_left hxP)
    refine lt_of_le_of_ne hle fun h => hxP ((P.valuation_le_one_iff x).mp ?_)
    rw [map_inv₀, inv_eq_one] at h
    exact h.le
  obtain ⟨c, d, hd, hcd⟩ := IsFractionRing.div_surjective S x⁻¹
  have hdNonneg : d ≠ 0 := nonZeroDivisors.ne_zero hd
  have hdCastNe : algebraMap S L d ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hd
  have hcLower2 : algebraMap S L c ≠ 0 := by
    intro h
    rw [h, zero_div] at hcd
    exact hx0 (inv_eq_zero.mp hcd.symm)
  have hc0 : c ≠ 0 := fun h => hcLower2 (by rw [h, map_zero])
  obtain ⟨z, hZero2, s, hs⟩ := local_divisibility_dichotomy Q c d hc0 hdNonneg
  have hEvalMem3 : O.valuation (algebraMap S L z) = 1 :=
    le_antisymm ((O.valuation_le_one_iff _).mpr (hO z)) (not_lt.mp fun h => hZero2 ((hMemO11 z).mpr h))
  have hEvalAux : P.valuation (algebraMap S L z) = 1 :=
    le_antisymm ((P.valuation_le_one_iff _).mpr (hP z)) (not_lt.mp fun h => hZero2 ((hQP z).mpr h))
  have hzAux5 : algebraMap S L z ≠ 0 := fun h => by rw [h, map_zero] at hEvalMem3; exact zero_ne_one hEvalMem3
  rcases hs with hs | ⟨hs, hsAux4⟩
  · have hm := congrArg (algebraMap S L) hs
    simp only [map_mul] at hm
    have hs' : algebraMap S L s = algebraMap S L z * x⁻¹ := by
      rw [← hcd, mul_div_assoc', eq_div_iff hdCastNe]
      linear_combination -hm
    have hsP : P.valuation (algebraMap S L s) < 1 := by
      rw [hs', map_mul, hEvalAux, one_mul]
      exact hyAux2
    have hsMem := (hMemO11 s).mp ((hQP s).mpr hsP)
    have hY5 : O.valuation x⁻¹ < 1 := by
      have e : x⁻¹ = algebraMap S L s * (algebraMap S L z)⁻¹ := by
        rw [hs']
        field_simp
      rw [e, map_mul, map_inv₀, hEvalMem3, inv_one, mul_one]
      exact hsMem
    have hXIntegral : O.valuation x ≤ 1 := (O.valuation_le_one_iff x).mpr hx
    have hlt : O.valuation x * O.valuation x⁻¹ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' hXIntegral) hY5
    rw [← map_mul, mul_inv_cancel₀ hx0, map_one] at hlt
    exact lt_irrefl _ hlt
  · have hm := congrArg (algebraMap S L) hs
    simp only [map_mul] at hm
    have hx' : x = algebraMap S L s * (algebraMap S L z)⁻¹ := by
      have e : x = algebraMap S L d / algebraMap S L c := by rw [← inv_div, hcd, inv_inv]
      rw [e, ← div_eq_mul_inv, div_eq_div_iff hcLower2 hzAux5]
      linear_combination hm
    have hxBound7 : P.valuation x < 1 := by
      rw [hx', map_mul, map_inv₀, hEvalAux, inv_one, mul_one]
      exact (hQP s).mp hsAux4
    exact hxP ((P.valuation_le_one_iff x).mp hxBound7.le)

theorem exists_unit_vanishing_at_other_zeros {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hC : IsCurveFunctionField k L) (P : ValuationSubring L) (hP : P ∈ points2 k L) (π : L) (hπ : Uniform2 P π)
    (n : ℕ) : ∃ u ∈ integralClosure (Algebra.adjoin k {π}) L, P.valuation u = 1 ∧
      ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → O ≠ P → π ∈ O →
        u * (π ^ n)⁻¹ ∈ O := by
  have hPBound4 := hP.1
  have hImageSpec2 : π ∈ P := (P.valuation_le_one_iff π).mp hπ.2.1.le
  have hD : ∀ f, f ∈ integralClosure (Algebra.adjoin k {π}) L → ∀ O : ValuationSubring L,
      (∀ c : k, algebraMap k L c ∈ O) → π ∈ O → f ∈ O :=
    fun f hf O hk hPiMem => (mem_all_valuations_iff_integral2 π f).mpr hf O hk hPiMem
  have hPiTrans : Transcendental k π := by
    intro halg
    have hmem : π⁻¹ ∈ integralClosure (Algebra.adjoin k {π}) L :=
      halg.inv.isIntegral.tower_top
    have h1 := (P.valuation_le_one_iff _).mpr (hD _ hmem P hPBound4 hImageSpec2)
    have h2 : P.valuation π * P.valuation π⁻¹ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_right' h1) hπ.2.1
    rw [← map_mul, mul_inv_cancel₀ hπ.1, map_one] at h2
    exact lt_irrefl _ h2
  have : FiniteDimensional k⟮π⟯ L := finite_dimensional_of_transcendental2 hC π hPiTrans
  have : IsPrincipalIdealRing (Algebra.adjoin k {π}) := by
    have hinj : Function.Injective (Polynomial.aeval (R := k) π) :=
      transcendental_iff_injective.mp hPiTrans
    let e := (AlgEquiv.ofInjective (Polynomial.aeval (R := k) π) hinj).trans
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval k π).symm)
    exact IsPrincipalIdealRing.of_surjective (e : k[X] →+* Algebra.adjoin k {π}) e.surjective
  have : IsDedekindDomain (Algebra.adjoin k {π}) := IsPrincipalIdealRing.isDedekindDomain _
  have : Algebra.IsSeparable k⟮π⟯ L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  letI := IntermediateField.algebraAdjoinAdjoin.instAlgebraSubtypeMemSubalgebraAdjoinAdjoin k
    ({π} : Set L)
  have := IntermediateField.algebraAdjoinAdjoin.instIsFractionRingSubtypeMemSubalgebraAdjoinAdjoin
    k ({π} : Set L)
  have := IntermediateField.algebraAdjoinAdjoin.instIsScalarTowerSubtypeMemSubalgebraAdjoinAdjoin_1
    k ({π} : Set L) L
  have : IsDedekindDomain (integralClosure (Algebra.adjoin k {π}) L) :=
    integralClosure.isDedekindDomain (Algebra.adjoin k {π}) k⟮π⟯ L
  have : IsFractionRing (integralClosure (Algebra.adjoin k {π}) L) L :=
    integralClosure.isFractionRing_of_finite_extension k⟮π⟯ L
  have hSubring : ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → π ∈ O →
      ∀ s : integralClosure (Algebra.adjoin k {π}) L,
        algebraMap (integralClosure (Algebra.adjoin k {π}) L) L s ∈ O :=
    fun O hk h s => hD s s.2 O hk h
  have hPiMem13 : π ∈ integralClosure (Algebra.adjoin k {π}) L :=
    (mem_all_valuations_iff_integral2 π π).mp (fun O _ h => h)
  let π' : integralClosure (Algebra.adjoin k {π}) L := ⟨π, hPiMem13⟩
  obtain ⟨hRatio6, hQPrime8, hQP⟩ := exists_prime_valuation_center P (hSubring P hPBound4 hImageSpec2)
  have hPiPrimeMem3 : π' ∈ hRatio6 := (hQP π').mpr hπ.2.1
  have hPiPrimeNe : π' ≠ 0 := fun h => hπ.1 (congrArg Subtype.val h)
  have hQMaximal3 : hRatio6.IsMaximal := hQPrime8.isMaximal (fun h => hPiPrimeNe (by
    rw [h] at hPiPrimeMem3
    exact (Submodule.mem_bot _).mp hPiPrimeMem3))
  have hI : Ideal.span {π' ^ n} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero _ hPiPrimeNe
  obtain ⟨J, hIndexJ, hIJ⟩ := Ideal.eq_prime_pow_mul_coprime hI hRatio6
  generalize Multiset.count hRatio6 _ = a at hIJ
  have hJQ : ¬ J ≤ hRatio6 := fun hle => hQMaximal3.ne_top (by rw [← hIndexJ, sup_eq_left.mpr hle])
  obtain ⟨u, huMem3, hMapEq3⟩ := SetLike.not_le_iff_exists.mp hJQ
  refine ⟨(u : L), u.2, ?_, ?_⟩
  · exact le_antisymm ((P.valuation_le_one_iff _).mpr (hSubring P hPBound4 hImageSpec2 u))
      (not_lt.mp fun h => hMapEq3 ((hQP u).mpr h))
  · intro O hWithin2 hPRelation hPiMem
    obtain ⟨hQLeO, hIdealPrime3, hMemO11⟩ := exists_prime_valuation_center O (hSubring O hWithin2 hPiMem)
    have hNonzero : ¬ hRatio6 ^ a ≤ hQLeO := by
      intro hle
      have h1 : hRatio6 ≤ hQLeO := hIdealPrime3.le_of_pow_le hle
      have h2 : hQLeO ≠ ⊤ := fun h => by
        have hFirst := (hMemO11 1).mp (h ▸ Submodule.mem_top)
        rw [map_one, map_one] at hFirst
        exact lt_irrefl _ hFirst
      have h3 : hRatio6 = hQLeO := hQMaximal3.eq_of_le h2 h1
      have hMemIffValLtOne : ∀ s, s ∈ hRatio6 ↔
          O.valuation (algebraMap (integralClosure (Algebra.adjoin k {π}) L) L s) < 1 := by
        rw [h3]
        exact hMemO11
      exact hPRelation (le_antisymm
        (valuation_subring_le_of_same_center O P hRatio6 (hSubring O hWithin2 hPiMem) (hSubring P hPBound4 hImageSpec2) hMemIffValLtOne hQP)
        (valuation_subring_le_of_same_center P O hRatio6 (hSubring P hPBound4 hImageSpec2) (hSubring O hWithin2 hPiMem) hQP hMemIffValLtOne))
    obtain ⟨q, hqa, hqLeQ⟩ := SetLike.not_le_iff_exists.mp hNonzero
    have huPrime : u * q ∈ Ideal.span {π' ^ n} := by
      rw [hIJ, mul_comm]
      exact Ideal.mul_mem_mul huMem3 hqa
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp huPrime
    have hqLower : O.valuation (q : L) = 1 :=
      le_antisymm ((O.valuation_le_one_iff _).mpr (hSubring O hWithin2 hPiMem q))
        (not_lt.mp fun h => hqLeQ ((hMemO11 q).mpr h))
    have hqPos2 : (q : L) ≠ 0 := fun h => by rw [h, map_zero] at hqLower; exact zero_ne_one hqLower
    have hs' : (s : L) * π ^ n = (u : L) * (q : L) := by
      have h := congrArg Subtype.val hs
      simpa using h
    have heq : (u : L) * (π ^ n)⁻¹ = (s : L) * (q : L)⁻¹ := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff (pow_ne_zero _ hπ.1) hqPos2]
      linear_combination -hs'
    rw [heq]
    apply (O.valuation_le_one_iff _).mp
    rw [map_mul, map_inv₀, hqLower, inv_one, mul_one]
    exact (O.valuation_le_one_iff _).mpr (hSubring O hWithin2 hPiMem s)

theorem mul_inv_uniformizer_mem {L : Type} [Field L] {P : ValuationSubring L} {π : L}
    (hπ : Uniform2 P π) {x : L} (hx : P.valuation x < 1) : x * π⁻¹ ∈ P := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  obtain ⟨m, hm⟩ := hπ.2.2 x hx0
  rcases m with j | j
  · exfalso
    have h1 : P.valuation (π ^ j) ≤ 1 := by
      rw [map_pow]; exact pow_le_one' hπ.2.1.le j
    have h2 : P.valuation (x * π ^ (Int.ofNat j)) < 1 := by
      rw [Int.ofNat_eq_natCast, zpow_natCast, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) hx
    rw [hm] at h2
    exact lt_irrefl _ h2
  · have hPiNeZero : π ≠ 0 := hπ.1
    have e : x * π⁻¹ = (x * π ^ Int.negSucc j) * π ^ j := by
      rw [zpow_negSucc]
      field_simp
      ring
    rw [e]
    refine P.mul_mem _ _ ?_ (P.pow_mem ?_ j)
    · exact (P.valuation_le_one_iff _).mp hm.le
    · exact (P.valuation_le_one_iff _).mp hπ.2.1.le

theorem mem_single_pole_space_iff {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} (hP : ∀ c : k, algebraMap k L c ∈ P) (π : L) (n : ℕ) (f : L) :
    f ∈ singlePoleSpace k P π n ↔ (∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → O ≠ P →
      f ∈ O) ∧ f * π ^ n ∈ P := by
  constructor
  · intro hf
    refine ⟨fun O hO hPRelation => ?_, ?_⟩
    · have := hf O hO
      rwa [ite_eq_right hPRelation, mul_one] at this
    · have := hf P hP
      rwa [ite_eq_left rfl] at this
  · rintro ⟨h1, h2⟩ O hO
    by_cases hPRelation : O = P
    · subst hPRelation
      rwa [ite_eq_left rfl]
    · rw [ite_eq_right hPRelation, mul_one]
      exact h1 O hO hPRelation

theorem single_pole_space_zero_le_span_one {k L : Type} [Field k] [Field L] [Algebra k L] (hC : IsCurveFunctionField k L)
    (P : ValuationSubring L) (π : L) : singlePoleSpace k P π 0 ≤ k ∙ (1 : L) := by
  intro f hf
  obtain ⟨c, hc⟩ := exists_constant_of_mem_all_valuations hC f (fun O hO => by
    have := hf O hO
    simpa using this)
  rw [Submodule.mem_span_singleton]
  exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]⟩

theorem single_pole_succ_le_sup_span {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hP : P ∈ points2 k L) (π : L) (hπ : Uniform2 P π) (n : ℕ) :
    ∃ f₀ : L, singlePoleSpace k P π (n + 1) ≤ singlePoleSpace k P π n ⊔ k ∙ f₀ := by
  by_cases h : ∃ f₀ ∈ singlePoleSpace k P π (n + 1), f₀ ∉ singlePoleSpace k P π n
  swap
  · push Not at h
    exact ⟨0, fun g hg => Submodule.mem_sup_left (h g hg)⟩
  obtain ⟨f₀, hf₀, hf₀'⟩ := h
  refine ⟨f₀, fun g hg => ?_⟩
  have hPiNeZero : π ≠ 0 := hπ.1
  rw [mem_single_pole_space_iff hP.1] at hf₀ hf₀' hg
  have hn : f₀ * π ^ n ∉ P := fun h => hf₀' ⟨hf₀.1, h⟩
  set u := f₀ * π ^ (n + 1) with hu
  have hvu : P.valuation u = 1 := by
    rcases lt_or_eq_of_le ((P.valuation_le_one_iff _).mpr hf₀.2) with hlt | heq
    · exfalso
      apply hn
      have := mul_inv_uniformizer_mem hπ hlt
      convert this using 1
      rw [hu]
      field_simp
      ring
    · exact heq
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hvu
    exact zero_ne_one hvu
  have hfNeZero2 : f₀ ≠ 0 := by
    intro h0
    apply hu0
    rw [hu, h0, zero_mul]
  have hy : g * π ^ (n + 1) * u⁻¹ ∈ P := by
    rw [← P.valuation_le_one_iff, map_mul, map_inv₀, hvu, inv_one, mul_one,
      P.valuation_le_one_iff]
    exact hg.2
  obtain ⟨c, hc⟩ := hP.2 _ hy
  have hmem : g - c • f₀ ∈ singlePoleSpace k P π n := by
    rw [mem_single_pole_space_iff hP.1]
    refine ⟨fun O hO hPRelation => ?_, ?_⟩
    · rw [Algebra.smul_def]
      exact O.sub_mem (hg.1 O hO hPRelation) (O.mul_mem _ _ (hO c) (hf₀.1 O hO hPRelation))
    · have e1 : (g - c • f₀) * π ^ (n + 1) =
          (g * π ^ (n + 1) * u⁻¹ - algebraMap k L c) * u := by
        rw [Algebra.smul_def]
        field_simp
        ring
      have hlt : P.valuation ((g - c • f₀) * π ^ (n + 1)) < 1 := by
        rw [e1, map_mul, hvu, mul_one]
        exact hc
      have := mul_inv_uniformizer_mem hπ hlt
      convert this using 1
      field_simp
      ring
  have : g = (g - c • f₀) + c • f₀ := by abel
  rw [this]
  exact Submodule.add_mem_sup hmem (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self f₀))

theorem single_pole_dimension_bounds {k L : Type} [Field k] [Field L] [Algebra k L] (hC : IsCurveFunctionField k L)
    (P : ValuationSubring L) (hP : P ∈ points2 k L) (π : L) (hπ : Uniform2 P π) :
    finrank k (singlePoleSpace k P π 0) ≤ 1 ∧ ∀ n : ℕ, FiniteDimensional k (singlePoleSpace k P π n) ∧
      finrank k (singlePoleSpace k P π (n + 1)) ≤ finrank k (singlePoleSpace k P π n) + 1 := by
  have hfin : ∀ n : ℕ, FiniteDimensional k (singlePoleSpace k P π n) := by
    intro n
    induction n with
    | zero => exact Submodule.finiteDimensional_of_le (single_pole_space_zero_le_span_one hC P π)
    | succ n ih =>
      obtain ⟨f₀, hf₀⟩ := single_pole_succ_le_sup_span P hP π hπ n
      have := Submodule.finiteDimensional_sup (singlePoleSpace k P π n) (k ∙ f₀)
      exact Submodule.finiteDimensional_of_le hf₀
  refine ⟨?_, fun n => ⟨hfin n, ?_⟩⟩
  · calc finrank k (singlePoleSpace k P π 0) ≤ finrank k (k ∙ (1 : L)) :=
          Submodule.finrank_mono (single_pole_space_zero_le_span_one hC P π)
      _ ≤ 1 := by
          have := finrank_span_le_card (R := k) ({(1 : L)} : Set L)
          simpa using this
  · obtain ⟨f₀, hf₀⟩ := single_pole_succ_le_sup_span P hP π hπ n
    have := hfin n
    have := Submodule.finiteDimensional_sup (singlePoleSpace k P π n) (k ∙ f₀)
    calc finrank k (singlePoleSpace k P π (n + 1)) ≤ finrank k ↥(singlePoleSpace k P π n ⊔ k ∙ f₀) :=
          Submodule.finrank_mono hf₀
      _ ≤ finrank k (singlePoleSpace k P π n) + finrank k (k ∙ f₀) :=
          Submodule.finrank_add_le_finrank_add_finrank _ _
      _ ≤ finrank k (singlePoleSpace k P π n) + 1 := by
          have := finrank_span_le_card (R := k) ({f₀} : Set L)
          simp at this
          omega

theorem inv_uniformizer_not_mem {L : Type} [Field L] (P : ValuationSubring L) (π : L)
    (hπ : Uniform2 P π) : π⁻¹ ∉ P := by
  intro h
  have h1 : P.valuation π⁻¹ ≤ 1 := (P.valuation_le_one_iff _).mpr h
  have h2 : P.valuation π * P.valuation π⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hπ.1, map_one]
  have h3 : P.valuation π * P.valuation π⁻¹ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h1) hπ.2.1
  exact (ne_of_lt h3) h2

theorem coeff_eq_zero_of_scaled_sum_mem {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hk : ∀ c : k, algebraMap k L c ∈ P) (π : L) (hImageSpec2 : π ∈ P)
    (hπi : π⁻¹ ∉ P) : ∀ (m : ℕ) (b : ℕ → k),
      (∑ i ∈ Finset.range m, algebraMap k L (b i) * π ^ i) * (π ^ m)⁻¹ ∈ P →
        ∀ i < m, b i = 0 := by
  have hPiNeZero : π ≠ 0 := by
    rintro rfl
    exact hπi (by simp)
  intro m
  induction m with
  | zero => intro b _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ m ih =>
    intro b hb
    rw [Finset.sum_range_succ'] at hb
    have hY : ∑ i ∈ Finset.range m, algebraMap k L (b (i + 1)) * π ^ (i + 1) =
        π * ∑ i ∈ Finset.range m, algebraMap k L (b (i + 1)) * π ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hY] at hb
    set Y := ∑ i ∈ Finset.range m, algebraMap k L (b (i + 1)) * π ^ i with hYDef
    set X := (π * Y + algebraMap k L (b 0) * π ^ 0) * (π ^ (m + 1))⁻¹ with hLiftEq
    have hPrimeComparison : Y ∈ P :=
      P.sum_mem fun i _ => P.mul_mem _ _ (hk _) (P.pow_mem hImageSpec2 i)
    have hXe : algebraMap k L (b 0) = π * (X * π ^ m - Y) := by
      rw [hLiftEq]
      field_simp
      ring
    have hNonneg6 : b 0 = 0 := by
      by_contra h0
      apply hπi
      have hc : algebraMap k L (b 0) ≠ 0 := (map_ne_zero (algebraMap k L)).mpr h0
      have hDataZ : X * π ^ m - Y ≠ 0 := by
        intro hDataZ
        rw [hDataZ, mul_zero] at hXe
        exact hc hXe
      have e : π⁻¹ = algebraMap k L (b 0)⁻¹ * (X * π ^ m - Y) := by
        rw [map_inv₀, hXe, mul_inv, mul_assoc, inv_mul_cancel₀ hDataZ, mul_one]
      rw [e]
      exact P.mul_mem _ _ (hk _) (P.sub_mem (P.mul_mem _ _ hb (P.pow_mem hImageSpec2 m)) hPrimeComparison)
    have hb' : Y * (π ^ m)⁻¹ ∈ P := by
      have e : Y * (π ^ m)⁻¹ = X := by
        rw [hLiftEq, hNonneg6, map_zero, zero_mul, add_zero, pow_succ]
        field_simp
      rw [e]
      exact hb
    intro i hi
    cases i with
    | zero => exact hNonneg6
    | succ i => exact ih (fun j => b (j + 1)) hb' i (by omega)

theorem exists_pole_space_of_inverse {k L : Type} [Field k] [Field L] [Algebra k L] (π : L) (m : ℕ) :
    ∃ V : Submodule k L, ∀ f, f ∈ V ↔ ∀ O : ValuationSubring L,
      (∀ c : k, algebraMap k L c ∈ O) → f * (if π⁻¹ ∈ O then 1 else π ^ m) ∈ O :=
  ⟨{ carrier := {f | ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) →
        f * (if π⁻¹ ∈ O then 1 else π ^ m) ∈ O}
     add_mem' := by
       intro a b ha hb O hO
       simpa only [add_mul] using O.add_mem _ _ (ha O hO) (hb O hO)
     zero_mem' := by
       intro O _
       simp
     smul_mem' := by
       intro c f hf O hO
       simp only [Algebra.smul_def, mul_assoc]
       exact O.mul_mem _ _ (hO c) (hf O hO) }, fun _ => Iff.rfl⟩

theorem pole_space_finrank_comparison {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hC : IsCurveFunctionField k L) (P : ValuationSubring L) (hP : P ∈ points2 k L) (π : L)
    (hπ : Uniform2 P π) (hStepError : Transcendental k π) (n : ℕ) (V : Submodule k L)
    (hV : ∀ f, f ∈ V ↔ ∀ O : ValuationSubring L,
      (∀ c : k, algebraMap k L c ∈ O) → f * (if π⁻¹ ∈ O then 1 else π ^ n) ∈ O)
    (hfin : FiniteDimensional k V) :
    finrank k V + n ≤ finrank k (singlePoleSpace k P π n) + n * finrank k⟮π⟯ L := by
  have := hfin
  have hImageSpec2 : π ∈ P := (P.valuation_le_one_iff π).mp hπ.2.1.le
  have hπi : π⁻¹ ∉ P := inv_uniformizer_not_mem P π hπ
  have hMemSIff : ∀ f : L, (∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → π ∈ O →
      f ∈ O) → f ∈ integralClosure (Algebra.adjoin k {π}) L :=
    fun f h => (mem_all_valuations_iff_integral2 π f).mp h
  have hIntegralClosureLocal : ∀ f ∈ integralClosure (Algebra.adjoin k {π}) L, ∀ O : ValuationSubring L,
      (∀ c : k, algebraMap k L c ∈ O) → π ∈ O → f ∈ O :=
    fun f hf => (mem_all_valuations_iff_integral2 π f).mpr hf
  have hLocV : singlePoleSpace k P π n ≤ V := by
    intro f hf
    rw [hV]
    intro O hO
    have h1 : f * (if O = P then π ^ n else 1) ∈ O := hf O hO
    by_cases hPRelation : O = P
    · rw [if_pos hPRelation] at h1
      rwa [if_neg (hPRelation ▸ hπi)]
    · rw [if_neg hPRelation, mul_one] at h1
      split_ifs with h
      · rwa [mul_one]
      · exact O.mul_mem _ _ h1 (O.pow_mem ((O.mem_or_inv_mem π).resolve_right h) n)
  have : FiniteDimensional k (singlePoleSpace k P π n) := Submodule.finiteDimensional_of_le hLocV
  set W : Submodule k V := (singlePoleSpace k P π n).comap V.subtype with hCast2
  have h1 : finrank k (V ⧸ W) + finrank k W = finrank k V :=
    Submodule.finrank_quotient_add_finrank W
  have h2 : finrank k W = finrank k (singlePoleSpace k P π n) :=
    (Submodule.comapSubtypeEquivOfLe hLocV).finrank_eq
  set r := finrank k (V ⧸ W) with hr
  let hFiltrationEq2 := Module.finBasis k (V ⧸ W)
  choose v hWitness using fun j => Submodule.Quotient.mk_surjective W (hFiltrationEq2 j)
  have hIndep4 : ∀ a : Fin r → k, (∑ j, a j • (v j : L)) ∈ singlePoleSpace k P π n → a = 0 := by
    intro a ha
    have hmem : (∑ j, a j • v j) ∈ W := by
      rw [hCast2, Submodule.mem_comap]
      simpa using ha
    have h0 : W.mkQ (∑ j, a j • v j) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hmem
    rw [map_sum] at h0
    simp only [map_smul, Submodule.mkQ_apply, hWitness] at h0
    funext j
    exact Fintype.linearIndependent_iff.mp hFiltrationEq2.linearIndependent a h0 j
  obtain ⟨u, hScaleBound7, hu1, huMem2⟩ := exists_unit_vanishing_at_other_zeros hC P hP π hπ n
  let s : Fin (r + n) → L := Fin.append (fun j : Fin r => π ^ n * (v j : L))
    (fun i : Fin n => π ^ (i : ℕ) * u)
  have hs : ∀ i, s i ∈ integralClosure (Algebra.adjoin k {π}) L := by
    intro i
    induction i using Fin.addCases with
    | left j =>
      simp only [s, Fin.append_left]
      apply hMemSIff
      intro O hO hPiMem
      have := (hV _).mp (v j).2 O hO
      split_ifs at this with h
      · exact O.mul_mem _ _ (O.pow_mem hPiMem n) (by simpa using this)
      · rwa [mul_comm]
    | right i =>
      simp only [s, Fin.append_right]
      apply hMemSIff
      intro O hO hPiMem
      exact O.mul_mem _ _ (O.pow_mem hPiMem _) (hIntegralClosureLocal u hScaleBound7 O hO hPiMem)
  have hind : ∀ c : Fin (r + n) → k, (∑ i, c i • s i) * (π ^ n)⁻¹ ∈
      integralClosure (Algebra.adjoin k {π}) L → c = 0 := by
    intro c hc
    set w : L := ∑ j, c (Fin.castAdd n j) • (v j : L) with hw
    let scaleK : ℕ → k := fun i => if h : i < n then c (Fin.natAdd r ⟨i, h⟩) else 0
    set B : L := ∑ i ∈ Finset.range n, algebraMap k L (scaleK i) * π ^ i with hB
    have hsum : ∑ i, c i • s i = π ^ n * w + B * u := by
      rw [Fin.sum_univ_add]
      simp only [s, Fin.append_left, Fin.append_right]
      congr 1
      · rw [hw, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_smul_comm]
      · rw [hB, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [scaleK, i.isLt, dif_pos, Fin.eta, Algebra.smul_def]
        ring
    rw [hsum] at hc
    set T := (π ^ n * w + B * u) * (π ^ n)⁻¹ with hT
    have hTMem9 := hIntegralClosureLocal T hc
    have hBSubset : ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → π ∈ O → B ∈ O :=
      fun O hO hPiMem => O.sum_mem fun i _ => O.mul_mem _ _ (hO _) (O.pow_mem hPiMem i)
    have hwV : w ∈ V := V.sum_mem fun j _ => V.smul_mem _ (v j).2
    have hFieldL : w ∈ singlePoleSpace k P π n := by
      intro O hO
      by_cases hPRelation : O = P
      · rw [if_pos hPRelation]
        have hPiMem : π ∈ O := hPRelation ▸ hImageSpec2
        have e : w * π ^ n = T * π ^ n - B * u := by
          rw [hT]
          field_simp [hπ.1]
          ring
        rw [e]
        exact O.sub_mem (O.mul_mem _ _ (hTMem9 O hO hPiMem) (O.pow_mem hPiMem n))
          (O.mul_mem _ _ (hBSubset O hO hPiMem) (hIntegralClosureLocal u hScaleBound7 O hO hPiMem))
      · rw [if_neg hPRelation, mul_one]
        by_cases h : π⁻¹ ∈ O
        · have := (hV w).mp hwV O hO
          rwa [if_pos h, mul_one] at this
        · have hPiMem : π ∈ O := (O.mem_or_inv_mem π).resolve_right h
          have e : w = T - B * (u * (π ^ n)⁻¹) := by
            rw [hT]
            field_simp [hπ.1]
            ring
          rw [e]
          exact O.sub_mem (hTMem9 O hO hPiMem) (O.mul_mem _ _ (hBSubset O hO hPiMem) (huMem2 O hO hPRelation hPiMem))
    have ha : (fun j => c (Fin.castAdd n j)) = 0 := hIndep4 _ hFieldL
    have hca : ∀ j, c (Fin.castAdd n j) = 0 := fun j => congrFun ha j
    have hw0 : w = 0 := by
      rw [hw]
      simp [hca]
    have hu0 : u ≠ 0 := by
      rintro rfl
      simp at hu1
    have hui : u⁻¹ ∈ P := by
      rw [← P.valuation_le_one_iff, map_inv₀, hu1, inv_one]
    have hBTau : B * (π ^ n)⁻¹ ∈ P := by
      have e : B * (π ^ n)⁻¹ = T * u⁻¹ := by
        rw [hT, hw0, mul_zero, zero_add, mul_right_comm, mul_inv_cancel_right₀ hu0]
      rw [e]
      exact P.mul_mem _ _ (hTMem9 P hP.1 hImageSpec2) hui
    have hbSq := coeff_eq_zero_of_scaled_sum_mem P hP.1 π hImageSpec2 hπi n scaleK hBTau
    funext i
    induction i using Fin.addCases with
    | left j => exact hca j
    | right i =>
      have := hbSq i i.isLt
      simp only [scaleK, dif_pos i.isLt, Fin.eta] at this
      exact this
  have hE := independent_mod_pow_card_le hC π hStepError n (r + n) s hs hind
  generalize n * finrank k⟮π⟯ L = D at hE ⊢
  omega

theorem single_pole_finrank_add_genus_ge {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hR : EventualPoleSpaceDimension) (hC : IsCurveFunctionField k L) (P : ValuationSubring L) (hP : P ∈ points2 k L) (π : L)
    (hπ : Uniform2 P π) (n : ℕ) : n + 1 ≤ finrank k (singlePoleSpace k P π n) + genus2 k L := by
  have hImageSpec2 : π ∈ P := (P.valuation_le_one_iff π).mp hπ.2.1.le
  have hπi : π⁻¹ ∉ P := inv_uniformizer_not_mem P π hπ
  have hStepError : Transcendental k π := by
    intro halg
    obtain ⟨c, hc⟩ := hC.2 π halg
    apply hπi
    rw [← hc, ← map_inv₀]
    exact hP.1 _
  have hGeneric : Transcendental k π⁻¹ := by
    intro halg
    obtain ⟨c, hc⟩ := hC.2 _ halg
    exact hπi (hc ▸ hP.1 c)
  have hadj : k⟮π⁻¹⟯ = k⟮π⟯ := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact inv_mem (IntermediateField.mem_adjoin_simple_self k π)
    · rw [IntermediateField.adjoin_simple_le_iff]
      simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k π⁻¹)
  have : FiniteDimensional k⟮π⟯ L := finite_dimensional_of_transcendental2 hC π hStepError
  have hd : 0 < finrank k⟮π⟯ L := Module.finrank_pos
  obtain ⟨n₀, hn₀⟩ := hR k L hC π⁻¹ hGeneric
  have key : ∀ m, n₀ ≤ m → m + 1 ≤ finrank k (singlePoleSpace k P π m) + genus2 k L := by
    intro m hm
    obtain ⟨V, hV⟩ := exists_pole_space_of_inverse (k := k) π m
    have hiff : ∀ f, f ∈ V ↔ ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) →
        f ∈ O ∨ (π⁻¹ ∉ O ∧ f / π⁻¹ ^ m ∈ O) := by
      intro f
      rw [hV]
      refine forall_congr' fun O => forall_congr' fun _ => ?_
      by_cases h : π⁻¹ ∈ O
      · simp [h]
      · have hPiMem : π ∈ O := (O.mem_or_inv_mem π).resolve_right h
        have e : f / π⁻¹ ^ m = f * π ^ m := by rw [inv_pow, div_inv_eq_mul]
        rw [if_neg h, e]
        constructor
        · exact fun hf => Or.inr ⟨h, hf⟩
        · rintro (hf | ⟨_, hf⟩)
          · exact O.mul_mem _ _ hf (O.pow_mem hPiMem m)
          · exact hf
    have hSize := hn₀ m hm V hiff
    rw [hadj] at hSize
    have hMulLe : m ≤ m * finrank k⟮π⟯ L := Nat.le_mul_of_pos_right m hd
    by_cases hfin : FiniteDimensional k V
    · have hc := pole_space_finrank_comparison hC P hP π hπ hStepError m V hV hfin
      generalize m * finrank k⟮π⟯ L = D at hSize hc hMulLe
      omega
    · rw [Module.finrank_of_not_finite hfin] at hSize
      generalize m * finrank k⟮π⟯ L = D at hSize hMulLe
      omega
  obtain ⟨_, hG⟩ := single_pole_dimension_bounds hC P hP π hπ
  have hCompare2 : ∀ j, finrank k (singlePoleSpace k P π (n + j)) ≤ finrank k (singlePoleSpace k P π n) + j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := (hG (n + j)).2
      show finrank k (singlePoleSpace k P π (n + j + 1)) ≤ finrank k (singlePoleSpace k P π n) + (j + 1)
      omega
  have h1 := key (n + n₀) (by omega)
  have h2 := hCompare2 n₀
  omega

theorem exact_pole_properties {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hP : P ∈ points2 k L) (π : L) (hπ : Uniform2 P π) (n : ℕ) (f : L)
    (hf : f ∈ singlePoleSpace k P π (n + 1)) (hf' : f ∉ singlePoleSpace k P π n) :
    P.valuation (f * π ^ (n + 1)) = 1 ∧ f ∉ P ∧
      ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → O ≠ P → f ∈ O := by
  have hO : ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) → O ≠ P → f ∈ O := by
    intro O hSphere hNonzero
    have h := hf O hSphere
    rwa [if_neg hNonzero, mul_one] at h
  have hPrimePowLe : f * π ^ n ∉ P := by
    intro h
    apply hf'
    intro O hSphere
    by_cases hPRelation : O = P
    · subst O
      rwa [if_pos rfl]
    · rw [if_neg hPRelation, mul_one]
      exact hO O hSphere hPRelation
  have hPAux9 : f * π ^ (n + 1) ∈ P := by
    have h := hf P hP.1
    rwa [if_pos rfl] at h
  have hImageSpec2 : π ∈ P := (P.valuation_le_one_iff π).1 hπ.2.1.le
  have hfP : f ∉ P := fun h => hPrimePowLe (P.mul_mem _ _ h (P.pow_mem hImageSpec2 n))
  have hfNeZero2 : f ≠ 0 := fun h => hfP (h ▸ P.zero_mem)
  refine ⟨?_, hfP, hO⟩
  obtain ⟨N, hN⟩ := hπ.2.2 f hfNeZero2
  have hGamma : 0 < P.valuation π := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hπ.1
  have hGamma2 : P.valuation π < 1 := hπ.2.1
  have hWitness : P.valuation f * P.valuation π ^ N = 1 := by
    rw [← map_zpow₀, ← map_mul]
    exact hN
  have hvf : P.valuation f = P.valuation π ^ (-N) := by
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left hWitness
  have h1 : ¬ (P.valuation π ^ (-N + (n : ℤ)) ≤ 1) := by
    rw [zpow_add₀ hGamma.ne', ← hvf, zpow_natCast, ← map_pow, ← map_mul, P.valuation_le_one_iff]
    exact hPrimePowLe
  have h2 : P.valuation π ^ (-N + ((n + 1 : ℕ) : ℤ)) ≤ 1 := by
    rw [zpow_add₀ hGamma.ne', ← hvf, zpow_natCast, ← map_pow, ← map_mul, P.valuation_le_one_iff]
    exact hPAux9
  rw [zpow_le_one_iff_right_of_lt_one₀ hGamma hGamma2] at h1 h2
  have hN1 : N = ((n + 1 : ℕ) : ℤ) := by push_cast at h2 ⊢; omega
  rw [map_mul, map_pow, hvf, ← zpow_natCast, ← zpow_add₀ hGamma.ne', hN1, neg_add_cancel, zpow_zero]

theorem mem_pole_multiple_iff_div_pow {k L : Type} [Field k] [Field L] [Algebra k L]
    (P : ValuationSubring L) (hP : P ∈ points2 k L) (π : L) (hπ : Uniform2 P π) (n : ℕ) (f : L)
    (hf : f ∈ singlePoleSpace k P π (n + 1)) (hf' : f ∉ singlePoleSpace k P π n) (m : ℕ) (g : L) :
    g ∈ singlePoleSpace k P π (m * (n + 1)) ↔ ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) →
      g ∈ O ∨ (f ∉ O ∧ g / f ^ m ∈ O) := by
  obtain ⟨hu, hfP, hO⟩ := exact_pole_properties P hP π hπ n f hf hf'
  have hImageSpec2 : π ∈ P := (P.valuation_le_one_iff π).1 hπ.2.1.le
  have hfNeZero2 : f ≠ 0 := fun h => hfP (h ▸ P.zero_mem)
  have key : g / f ^ m ∈ P ↔ g * π ^ (m * (n + 1)) ∈ P := by
    rw [← P.valuation_le_one_iff, ← P.valuation_le_one_iff]
    have e : g * π ^ (m * (n + 1)) = g / f ^ m * (f * π ^ (n + 1)) ^ m := by
      rw [mul_pow, ← pow_mul, mul_comm (n + 1) m, ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero _ hfNeZero2)]
    rw [e, map_mul, map_pow, hu, one_pow, mul_one]
  constructor
  · intro hg O hSphere
    by_cases hPRelation : O = P
    · subst O
      have h := hg P hSphere
      rw [if_pos rfl] at h
      exact Or.inr ⟨hfP, key.2 h⟩
    · have h := hg O hSphere
      rw [if_neg hPRelation, mul_one] at h
      exact Or.inl h
  · intro hg O hSphere
    by_cases hPRelation : O = P
    · subst O
      rw [if_pos rfl]
      rcases hg P hSphere with h | ⟨_, h⟩
      · exact P.mul_mem _ _ h (P.pow_mem hImageSpec2 _)
      · exact key.1 h
    · rw [if_neg hPRelation, mul_one]
      rcases hg O hSphere with h | ⟨h1, _⟩
      · exact h
      · exact absurd (hO O hSphere hPRelation) h1

theorem finrank_adjoin_eq_pole_order {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hR : EventualPoleSpaceDimension) (hC : IsCurveFunctionField k L) (P : ValuationSubring L) (hP : P ∈ points2 k L) (π : L)
    (hπ : Uniform2 P π) (n : ℕ) (f : L) (hf : f ∈ singlePoleSpace k P π (n + 1)) (hf' : f ∉ singlePoleSpace k P π n) :
    finrank k⟮f⟯ L = n + 1 := by
  obtain ⟨hu, hfP, hO⟩ := exact_pole_properties P hP π hπ n f hf hf'
  have hT : Transcendental k f := by
    intro halg
    obtain ⟨c, hc⟩ := hC.2 f halg
    exact hfP (hc ▸ hP.1 c)
  obtain ⟨m₀, hm₀⟩ := hR k L hC f hT
  obtain ⟨h0, hStep17⟩ := single_pole_dimension_bounds hC P hP π hπ
  have hInd2 : ∀ N : ℕ, finrank k (singlePoleSpace k P π N) ≤ N + 1 := by
    intro N
    induction N with
    | zero => simpa using h0
    | succ N ih => have := (hStep17 N).2; omega
  have hSize := hm₀ (max m₀ (genus2 k L + 1)) (le_max_left _ _)
    (singlePoleSpace k P π (max m₀ (genus2 k L + 1) * (n + 1)))
    (fun g => mem_pole_multiple_iff_div_pow P hP π hπ n f hf hf' _ g)
  have hLow4 := single_pole_finrank_add_genus_ge hR hC P hP π hπ (max m₀ (genus2 k L + 1) * (n + 1))
  have hFix2 := hInd2 (max m₀ (genus2 k L + 1) * (n + 1))
  have hProductBound3 : genus2 k L + 1 ≤ max m₀ (genus2 k L + 1) := le_max_right _ _
  generalize max m₀ (genus2 k L + 1) = m at hSize hLow4 hFix2 hProductBound3
  generalize finrank k⟮f⟯ L = d at hSize ⊢
  generalize genus2 k L = g at hSize hLow4 hFix2 hProductBound3
  generalize finrank k (singlePoleSpace k P π (m * (n + 1))) = r at hSize hLow4 hFix2
  have hm : 0 < m := by omega
  have ha : m * (n + 1) ≤ m * d := by linarith
  have hb : m * d < m * (n + 1 + 1) := by nlinarith
  have hBasicBound : n + 1 ≤ d := Nat.le_of_mul_le_mul_left ha hm
  have hDistLe5 : d < n + 1 + 1 := Nat.lt_of_mul_lt_mul_left hb
  omega

theorem mem_single_pole_space_def {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} {n : ℕ} {f : L} :
    f ∈ singlePoleSpace k P π n ↔ ∀ O : ValuationSubring L, (∀ c : k, algebraMap k L c ∈ O) →
      f * (if O = P then π ^ n else 1) ∈ O := Iff.rfl

theorem one_mem_single_pole_space_zero {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} : (1 : L) ∈ singlePoleSpace k P π 0 := by
  rw [mem_single_pole_space_def]
  intro O _
  split_ifs <;> simp [O.one_mem]

theorem mul_mem_single_pole_space {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} {m n : ℕ} {f g : L} (hf : f ∈ singlePoleSpace k P π m)
    (hg : g ∈ singlePoleSpace k P π n) : f * g ∈ singlePoleSpace k P π (m + n) := by
  rw [mem_single_pole_space_def] at hf hg ⊢
  intro O hO
  have h1 := O.mul_mem _ _ (hf O hO) (hg O hO)
  by_cases h : O = P
  · simp only [h, ite_true] at h1 ⊢
    convert h1 using 1
    ring
  · simp only [h, ite_false, mul_one] at h1 ⊢
    exact h1

theorem single_pole_space_mono {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} (hπ : π ∈ P) {m n : ℕ} (hmn : m ≤ n) {f : L}
    (hf : f ∈ singlePoleSpace k P π m) : f ∈ singlePoleSpace k P π n := by
  rw [mem_single_pole_space_def] at hf ⊢
  intro O hO
  have h1 := hf O hO
  by_cases h : O = P
  · simp only [h, ite_true] at h1 ⊢
    have h2 := mul_mem h1 (pow_mem hπ (n - m))
    convert h2 using 1
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hmn]
  · simpa only [h, ite_false] using h1

theorem constants_mem_and_value_eq_one {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} (hπ : Uniform2 P π) {m : ℕ} {f : L}
    (hf : f ∈ singlePoleSpace k P π (m + 1)) (hf' : f ∉ singlePoleSpace k P π m) :
    (∀ c : k, algebraMap k L c ∈ P) ∧ P.valuation (f * π ^ (m + 1)) = 1 := by
  obtain ⟨hPiNeZero, hPiValue, hU⟩ := hπ
  rw [mem_single_pole_space_def] at hf hf'
  push Not at hf'
  obtain ⟨O, hO, hfLocal⟩ := hf'
  have hPRelation : O = P := by
    by_contra h
    have h1 := hf O hO
    simp only [h, ite_false] at h1 hfLocal
    exact hfLocal h1
  subst hPRelation
  refine ⟨hO, ?_⟩
  have hfAtO := hf O hO
  simp only [ite_true] at hfAtO hfLocal
  have hfNeZero2 : f ≠ 0 := by
    rintro rfl
    simp at hfLocal
  obtain ⟨e, he⟩ := hU f hfNeZero2
  rcases lt_or_ge e ((m : ℤ) + 1) with hlt | hControl4
  · exfalso
    apply hfLocal
    rw [← O.valuation_le_one_iff]
    have h1 : f * π ^ m = f * π ^ e * π ^ ((m : ℤ) - e).toNat := by
      rw [mul_assoc, ← zpow_natCast π ((m : ℤ) - e).toNat, ← zpow_add₀ hPiNeZero,
        ← zpow_natCast π m]
      congr 2
      omega
    rw [h1, Valuation.map_mul, he, one_mul, map_pow]
    exact pow_le_one' hPiValue.le _
  · rcases eq_or_lt_of_le hControl4 with heq | hgt
    · have h1 : π ^ e = π ^ (m + 1) := by
        rw [← heq, ← zpow_natCast]
        push_cast
        rfl
      rw [h1] at he
      exact he
    · exfalso
      have h1 : f * π ^ e = f * π ^ (m + 1) * π ^ (e - ((m : ℤ) + 1)).toNat := by
        rw [mul_assoc, ← zpow_natCast π (e - ((m : ℤ) + 1)).toNat, ← zpow_natCast π (m + 1),
          ← zpow_add₀ hPiNeZero]
        congr 2
        omega
      rw [h1, Valuation.map_mul] at he
      have h2 : O.valuation (f * π ^ (m + 1)) ≤ 1 := (O.valuation_le_one_iff _).2 hfAtO
      have h3 : O.valuation (π ^ (e - ((m : ℤ) + 1)).toNat) < 1 := by
        rw [map_pow]
        exact pow_lt_one' hPiValue (by omega)
      have h4 := mul_lt_one_of_lt_of_le h3 h2
      rw [mul_comm, he] at h4
      exact lt_irrefl _ h4

theorem scalar_eq_zero_of_unit_relation {k L : Type} [Field k] [Field L] [Algebra k L]
    {P : ValuationSubring L} {π : L} (hk : ∀ c : k, algebraMap k L c ∈ P)
    (hPiValue : P.valuation π < 1) {a : k} {t r : L} (ht : P.valuation t = 1) (hr : r ∈ P)
    (h : algebraMap k L a * t + π * r = 0) : a = 0 := by
  by_contra ha
  have hA : P.valuation (algebraMap k L a) = 1 := by
    have hu : IsUnit (⟨algebraMap k L a, hk a⟩ : P) := by
      refine isUnit_iff_exists_inv.2 ⟨⟨algebraMap k L a⁻¹, hk a⁻¹⟩, ?_⟩
      ext
      simp [ha]
    exact (P.valuation_eq_one_iff _).1 hu
  have h1 : P.valuation (algebraMap k L a * t) = 1 := by
    rw [Valuation.map_mul, hA, ht, one_mul]
  have h2 : P.valuation (π * r) < 1 := by
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((P.valuation_le_one_iff _).2 hr)) hPiValue
  have h3 := Valuation.map_add_eq_of_lt_left _ (h2.trans_eq h1.symm)
  rw [h, map_zero, h1] at h3
  exact zero_ne_one h3

theorem exists_cubic_relation_of_pole_orders {k L : Type} [Field k] [Field L] [Algebra k L] {P : ValuationSubring L}
    (hP : P ∈ points2 k L) {π : L} (hπ : Uniform2 P π) (hFiniteDimSix : FiniteDimensional k (singlePoleSpace k P π 6))
    (h6 : finrank k (singlePoleSpace k P π 6) ≤ 6) (x y : L) (hx : x ∈ singlePoleSpace k P π 2) (hx' : x ∉ singlePoleSpace k P π 1)
    (hy : y ∈ singlePoleSpace k P π 3) (hy' : y ∉ singlePoleSpace k P π 2) :
    ∃ a0 a1 a2 a3 hMulLeftLe hGrowth10 : k, a0 ≠ 0 ∧
      y ^ 2 + algebraMap k L a1 * x * y + algebraMap k L a3 * y =
        algebraMap k L a0 * x ^ 3 + algebraMap k L a2 * x ^ 2 + algebraMap k L hMulLeftLe * x +
          algebraMap k L hGrowth10 := by
  obtain ⟨hk, hu⟩ := constants_mem_and_value_eq_one hπ (m := 1) hx hx'
  obtain ⟨-, hw⟩ := constants_mem_and_value_eq_one hπ (m := 2) hy hy'
  replace hu : P.valuation (x * π ^ 2) = 1 := hu
  replace hw : P.valuation (y * π ^ 3) = 1 := hw
  obtain ⟨hPiNeZero, hPiValue, -⟩ := hπ
  have hImageSpec2 : π ∈ P := (P.valuation_le_one_iff _).1 hPiValue.le
  have hKeyAux : ∀ {n : ℕ} {f : L}, n ≤ 6 → f ∈ singlePoleSpace k P π n → f ∈ singlePoleSpace k P π 6 :=
    fun h hf => single_pole_space_mono hImageSpec2 h hf
  let e : Fin 7 → singlePoleSpace k P π 6 := ![⟨1, hKeyAux (by norm_num) one_mem_single_pole_space_zero⟩,
    ⟨x, hKeyAux (by norm_num) hx⟩, ⟨y, hKeyAux (by norm_num) hy⟩,
    ⟨x * x, hKeyAux (by norm_num) (mul_mem_single_pole_space hx hx)⟩,
    ⟨x * y, hKeyAux (by norm_num) (mul_mem_single_pole_space hx hy)⟩,
    ⟨x * x * x, hKeyAux (by norm_num) (mul_mem_single_pole_space (mul_mem_single_pole_space hx hx) hx)⟩,
    ⟨y * y, hKeyAux (by norm_num) (mul_mem_single_pole_space hy hy)⟩]
  have hnot : ¬ LinearIndependent k e := fun hli => by
    have h1 := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at h1
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hnot
  have hgSpec := congrArg Subtype.val hg
  simp only [Fin.sum_univ_seven, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_zero, e,
    Matrix.cons_val, Algebra.smul_def] at hgSpec
  set A := algebraMap k L with hADef
  have R : A (g 0) + A (g 1) * x + A (g 2) * y + A (g 3) * (x * x) + A (g 4) * (x * y) +
      A (g 5) * (x * x * x) + A (g 6) * (y * y) = 0 := by
    linear_combination hgSpec
  have huMem6 : x * π ^ 2 ∈ P := (P.valuation_le_one_iff _).1 hu.le
  have hwP : y * π ^ 3 ∈ P := (P.valuation_le_one_iff _).1 hw.le
  set evalFour := A (g 1) * (x * π ^ 2) + π * (π * A (g 0)) with hrFourth
  set hImageEq2 := A (g 2) * (y * π ^ 3) + π * evalFour with hCube
  set r2 := A (g 3) * (x * π ^ 2) ^ 2 + π * hImageEq2 with hR5
  set r1 := A (g 4) * ((x * π ^ 2) * (y * π ^ 3)) + π * r2 with hr1
  have hMul2 : evalFour ∈ P := add_mem (mul_mem (hk _) huMem6) (mul_mem hImageSpec2 (mul_mem hImageSpec2 (hk _)))
  have hBound2_2 : hImageEq2 ∈ P := add_mem (mul_mem (hk _) hwP) (mul_mem hImageSpec2 hMul2)
  have rho_inv_mul_rho : r2 ∈ P := add_mem (mul_mem (hk _) (pow_mem huMem6 2)) (mul_mem hImageSpec2 hBound2_2)
  have m1 : r1 ∈ P := add_mem (mul_mem (hk _) (mul_mem huMem6 hwP)) (mul_mem hImageSpec2 rho_inv_mul_rho)
  have E : A (g 5) * (x * π ^ 2) ^ 3 + A (g 6) * (y * π ^ 3) ^ 2 + π * r1 = 0 := by
    rw [hr1, hR5, hCube, hrFourth]
    linear_combination π ^ 6 * R
  have hu3 : P.valuation ((x * π ^ 2) ^ 3) = 1 := by rw [map_pow, hu, one_pow]
  have hWeightAux4 : P.valuation ((y * π ^ 3) ^ 2) = 1 := by rw [map_pow, hw, one_pow]
  have hu2 : P.valuation ((x * π ^ 2) ^ 2) = 1 := by rw [map_pow, hu, one_pow]
  have huw : P.valuation ((x * π ^ 2) * (y * π ^ 3)) = 1 := by
    rw [Valuation.map_mul, hu, hw, one_mul]
  have hBoxEq : ∀ s : L, π * s = 0 → s = 0 := fun s hs =>
    (mul_eq_zero.1 hs).resolve_left hPiNeZero
  have hFiveLeSix : g 5 ≠ 0 ∧ g 6 ≠ 0 := by
    by_contra hcon
    have both : g 5 = 0 ∧ g 6 = 0 := by
      rcases not_and_or.1 hcon with h5 | hProduct2
      · have hFiveBound : g 5 = 0 := not_not.1 h5
        refine ⟨hFiveBound, scalar_eq_zero_of_unit_relation hk hPiValue hWeightAux4 m1 ?_⟩
        rw [hFiveBound, map_zero] at E
        linear_combination E
      · have hgSixZero : g 6 = 0 := not_not.1 hProduct2
        refine ⟨scalar_eq_zero_of_unit_relation hk hPiValue hu3 m1 ?_, hgSixZero⟩
        rw [hgSixZero, map_zero] at E
        linear_combination E
    rw [both.1, both.2, map_zero] at E
    have e1 : r1 = 0 := hBoxEq _ (by linear_combination E)
    have slotLabels : g 4 = 0 := scalar_eq_zero_of_unit_relation hk hPiValue huw rho_inv_mul_rho (by rw [← hr1]; exact e1)
    have e2 : r2 = 0 := hBoxEq _ (by rw [hr1, slotLabels, map_zero] at e1; linear_combination e1)
    have finiteness_branch_of_auxiliary_results : g 3 = 0 := scalar_eq_zero_of_unit_relation hk hPiValue hu2 hBound2_2 (by rw [← hR5]; exact e2)
    have e3 : hImageEq2 = 0 := hBoxEq _ (by rw [hR5, finiteness_branch_of_auxiliary_results, map_zero] at e2; linear_combination e2)
    have c2 : g 2 = 0 := scalar_eq_zero_of_unit_relation hk hPiValue hw hMul2 (by rw [← hCube]; exact e3)
    have hEstimate12 : evalFour = 0 := hBoxEq _ (by rw [hCube, c2, map_zero] at e3; linear_combination e3)
    have c1 : g 1 = 0 := scalar_eq_zero_of_unit_relation hk hPiValue hu (mul_mem hImageSpec2 (hk _))
      (by rw [← hrFourth]; exact hEstimate12)
    have hRelBound : A (g 0) = 0 := by
      rw [hrFourth, c1, map_zero] at hEstimate12
      exact hBoxEq _ (hBoxEq _ (by linear_combination hEstimate12))
    have c0 : g 0 = 0 := (map_eq_zero_iff A (algebraMap k L).injective).1 hRelBound
    have imported_bound_spec : ∀ j : Fin 7, g j = 0 := by
      intro j
      fin_cases j
      · exact c0
      · exact c1
      · exact c2
      · exact finiteness_branch_of_auxiliary_results
      · exact slotLabels
      · exact both.1
      · exact both.2
    exact hi (imported_bound_spec i)
  obtain ⟨h5, hNormSixLe⟩ := hFiveLeSix
  have hd : A (g 6) * (A (g 6))⁻¹ = 1 := mul_inv_cancel₀ ((map_ne_zero A).2 hNormSixLe)
  refine ⟨-(g 5) / g 6, g 4 / g 6, -(g 3) / g 6, g 2 / g 6, -(g 1) / g 6, -(g 0) / g 6,
    div_ne_zero (neg_ne_zero.2 h5) hNormSixLe, ?_⟩
  simp only [div_eq_mul_inv, map_mul, map_neg, map_inv₀]
  linear_combination (A (g 6))⁻¹ * R - y ^ 2 * hd

theorem transcendental_of_finrank_ne_zero {k L : Type} [Field k] [Field L] [Algebra k L] (hC : IsCurveFunctionField k L)
    (z : L) (hz : finrank k⟮z⟯ L ≠ 0) : Transcendental k z := by
  intro halg
  obtain ⟨⟨t, ht, _⟩, hconst⟩ := hC
  obtain ⟨c, hc⟩ := hconst z halg
  have hbot : k⟮z⟯ = ⊥ := by
    rw [IntermediateField.adjoin_simple_eq_bot_iff, ← hc]
    exact IntermediateField.algebraMap_mem _ c
  rw [hbot, IntermediateField.finrank_bot'] at hz
  have : FiniteDimensional k L := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hz)
  exact ht (Algebra.IsAlgebraic.isAlgebraic t)

theorem adjoin_eq_top_of_degrees_two_three {k L : Type} [Field k] [Field L] [Algebra k L] (x y : L)
    (hx : finrank k⟮x⟯ L = 2) (hy : finrank k⟮y⟯ L = 3) : k⟮x, y⟯ = ⊤ := by
  have h2 : finrank k⟮x, y⟯ L ∣ 2 := hx ▸ IntermediateField.finrank_dvd_of_le_left
    (IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_pair_left k x y))
  have h3 : finrank k⟮x, y⟯ L ∣ 3 := hy ▸ IntermediateField.finrank_dvd_of_le_left
    (IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_pair_right k x y))
  have h1 : finrank k⟮x, y⟯ L = 1 := by
    have := Nat.dvd_gcd h2 h3
    simpa using this
  exact IntermediateField.finrank_eq_one_iff_eq_top.mp h1

theorem rational_or_cubic_of_cubic_relation {k L : Type} [Field k] [CharZero k] [Field L] [Algebra k L]
    (hC : IsCurveFunctionField k L) (x y : L) (hx : finrank k⟮x⟯ L = 2) (hy : finrank k⟮y⟯ L = 3)
    (a0 a1 a2 a3 hMulLeftLe hGrowth10 : k) (ha0 : a0 ≠ 0)
    (hrel : y ^ 2 + algebraMap k L a1 * x * y + algebraMap k L a3 * y =
      algebraMap k L a0 * x ^ 3 + algebraMap k L a2 * x ^ 2 + algebraMap k L hMulLeftLe * x +
        algebraMap k L hGrowth10) :
    HasSimpleOrCubicModel k L := by
  have htop := adjoin_eq_top_of_degrees_two_three x y hx hy
  have hxScale := transcendental_of_finrank_ne_zero hC x (by omega)
  obtain ⟨c1, rfl⟩ : ∃ c : k, a1 = 2 * c := ⟨a1 / 2, by field_simp⟩
  obtain ⟨finiteness_branch_of_auxiliary_results, rfl⟩ : ∃ c : k, a3 = 2 * c := ⟨a3 / 2, by field_simp⟩
  set η : L := y + algebraMap k L c1 * x + algebraMap k L finiteness_branch_of_auxiliary_results with hη
  set f : k[X] := C a0 * X ^ 3 + C (a2 + c1 ^ 2) * X ^ 2 + C (hMulLeftLe + 2 * c1 * finiteness_branch_of_auxiliary_results) * X +
    C (hGrowth10 + finiteness_branch_of_auxiliary_results ^ 2) with hf
  have hfx : η ^ 2 = aeval x f := by
    simp only [hη, hf, map_add, map_mul, map_pow, aeval_X, aeval_C, map_ofNat] at hrel ⊢
    linear_combination hrel
  have hfDegree : f.natDegree = 3 := Polynomial.natDegree_cubic ha0
  have hfNeZero2 : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  by_cases hsq : Squarefree f
  · refine Or.inr ⟨f, x, η, hsq, hfDegree, hxScale, ?_, hfx, hx⟩
    rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    have hxm : x ∈ k⟮x, η⟯ := IntermediateField.mem_adjoin_pair_left k x η
    have hEtaAux11 : η ∈ k⟮x, η⟯ := IntermediateField.mem_adjoin_pair_right k x η
    intro w hw
    rcases hw with rfl | hw
    · exact hxm
    · rw [Set.mem_singleton_iff] at hw
      rw [hw]
      have : y = η - algebraMap k L c1 * x - algebraMap k L finiteness_branch_of_auxiliary_results := by rw [hη]; ring
      rw [this]
      exact sub_mem (sub_mem hEtaAux11 (mul_mem (IntermediateField.algebraMap_mem _ _) hxm))
        (IntermediateField.algebraMap_mem _ _)
  · left
    simp only [Squarefree, not_forall] at hsq
    obtain ⟨q, ⟨r, hr⟩, hQLower2⟩ := hsq
    have hqPos2 : q ≠ 0 := by rintro rfl; simp at hr; exact hfNeZero2 hr
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hfNeZero2 hr
    have hdeg : f.natDegree = q.natDegree + q.natDegree + r.natDegree := by
      rw [hr, Polynomial.natDegree_mul (mul_ne_zero hqPos2 hqPos2) hr0,
        Polynomial.natDegree_mul hqPos2 hqPos2]
    have hqLower : q.natDegree ≠ 0 := by
      intro h0
      apply hQLower2
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]
      refine Polynomial.isUnit_C.mpr (Ne.isUnit ?_)
      intro hc
      apply hqPos2
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0, hc, map_zero]
    have hr1 : r.natDegree = 1 := by omega
    have hrLinear := Polynomial.eq_X_add_C_of_natDegree_le_one hr1.le
    have he : r.coeff 1 ≠ 0 := by
      have := Polynomial.leadingCoeff_ne_zero.mpr hr0
      rwa [Polynomial.leadingCoeff, hr1] at this
    have hEvalQ2 : aeval x q ≠ 0 := fun h => hxScale ⟨q, hqPos2, h⟩
    set u : L := η / aeval x q with hu
    have hu2 : u ^ 2 = algebraMap k L (r.coeff 1) * x + algebraMap k L (r.coeff 0) := by
      have h1 : η ^ 2 = aeval x q ^ 2 * aeval x r := by
        rw [hfx, hr, map_mul, map_mul]; ring
      have h2 : aeval x r = algebraMap k L (r.coeff 1) * x + algebraMap k L (r.coeff 0) := by
        conv_lhs => rw [hrLinear]
        simp
      rw [hu, div_pow, h1, ← h2]
      field_simp
    have hxu : x ∈ k⟮u⟯ := by
      have : x = algebraMap k L (r.coeff 1)⁻¹ * (u ^ 2 - algebraMap k L (r.coeff 0)) := by
        have heBound2 : algebraMap k L (r.coeff 1) ≠ 0 := (_root_.map_ne_zero _).mpr he
        rw [hu2, add_sub_cancel_right, map_inv₀, ← mul_assoc, inv_mul_cancel₀ heBound2, one_mul]
      rw [this]
      exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (sub_mem (pow_mem (IntermediateField.mem_adjoin_simple_self k u) 2)
          (IntermediateField.algebraMap_mem _ _))
    have haevalMemAdjoin : aeval x q ∈ k⟮u⟯ := by
      exact Algebra.adjoin_le (S := (k⟮u⟯).toSubalgebra) (Set.singleton_subset_iff.mpr hxu)
        (Polynomial.aeval_mem_adjoin_singleton k x)
    have hEtaAux13 : η ∈ k⟮u⟯ := by
      have : η = u * aeval x q := by rw [hu]; field_simp
      rw [this]
      exact mul_mem (IntermediateField.mem_adjoin_simple_self k u) haevalMemAdjoin
    refine ⟨u, ?_⟩
    rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    intro w hw
    rcases hw with rfl | hw
    · exact hxu
    · rw [Set.mem_singleton_iff] at hw
      rw [hw]
      have : y = η - algebraMap k L c1 * x - algebraMap k L finiteness_branch_of_auxiliary_results := by rw [hη]; ring
      rw [this]
      exact sub_mem (sub_mem hEtaAux13 (mul_mem (IntermediateField.algebraMap_mem _ _) hxu))
        (IntermediateField.algebraMap_mem _ _)

end bounded_family_reduction

theorem bounded_family_reduction : LowGenusModelOfDimensionAndGenus := by
  intro hR _ k L _ _ _ _ hC hg hPeriod
  obtain ⟨P, hP⟩ := hPeriod
  obtain ⟨π, hπ⟩ := ArithmeticCore.PadicCubicGrowth.bounded_family_reduction.exists_uniformizer_at_point hC P hP
  obtain ⟨h0, hStep17⟩ := ArithmeticCore.PadicCubicGrowth.bounded_family_reduction.single_pole_dimension_bounds hC P hP π hπ
  have hLow4 := ArithmeticCore.PadicCubicGrowth.bounded_family_reduction.single_pole_finrank_add_genus_ge hR hC P hP π hπ
  have hdeg := ArithmeticCore.PadicCubicGrowth.bounded_family_reduction.finrank_adjoin_eq_pole_order hR hC P hP π hπ
  by_cases h1 : ∃ f ∈ ArithmeticCore.PadicCubicGrowth.bounded_family_reduction.singlePoleSpace k P π 1, f ∉ ArithmeticCore.PadicCubicGrowth.bounded_family_reduction.singlePoleSpace k P π 0
  · obtain ⟨f, hf, hf'⟩ := h1
    exact Or.inl ⟨f, IntermediateField.finrank_eq_one_iff_eq_top.mp (hdeg 0 f hf hf')⟩
  · push Not at h1
    have fin := fun n => (hStep17 n).1
    have f1 : finrank k (ArithmeticCore.PadicCubicGrowth.bounded_family_reduction.singlePoleSpace k P π 1) ≤ 1 :=
      (Submodule.finrank_mono (fun f hf => h1 f hf)).trans h0
    have f2 : finrank k (ArithmeticCore.PadicCubicGrowth.bounded_family_reduction.singlePoleSpace k P π 2) ≤ finrank k (ArithmeticCore.PadicCubicGrowth.bounded_family_reduction.singlePoleSpace k P π 1) + 1 := (hStep17 1).2
    have hCombined3 : finrank k (ArithmeticCore.PadicCubicGrowth.bounded_family_reduction.singlePoleSpace k P π 3) ≤ finrank k (ArithmeticCore.PadicCubicGrowth.bounded_family_reduction.singlePoleSpace k P π 2) + 1 := (hStep17 2).2
    have hConstraint : finrank k (ArithmeticCore.PadicCubicGrowth.bounded_family_reduction.singlePoleSpace k P π 4) ≤ finrank k (ArithmeticCore.PadicCubicGrowth.bounded_family_reduction.singlePoleSpace k P π 3) + 1 := (hStep17 3).2
    have hSpec12 : finrank k (ArithmeticCore.PadicCubicGrowth.bounded_family_reduction.singlePoleSpace k P π 5) ≤ finrank k (ArithmeticCore.PadicCubicGrowth.bounded_family_reduction.singlePoleSpace k P π 4) + 1 := (hStep17 4).2
    have hWeight4 : finrank k (ArithmeticCore.PadicCubicGrowth.bounded_family_reduction.singlePoleSpace k P π 6) ≤ finrank k (ArithmeticCore.PadicCubicGrowth.bounded_family_reduction.singlePoleSpace k P π 5) + 1 := (hStep17 5).2
    have routing_lower_bound := hLow4 2
    have routing_index_count_le_two_pow_T := hLow4 3
    obtain ⟨x, hx2, hx1⟩ : ∃ x ∈ ArithmeticCore.PadicCubicGrowth.bounded_family_reduction.singlePoleSpace k P π 2, x ∉ ArithmeticCore.PadicCubicGrowth.bounded_family_reduction.singlePoleSpace k P π 1 := by
      by_contra h
      push Not at h
      have := Submodule.finrank_mono (t := ArithmeticCore.PadicCubicGrowth.bounded_family_reduction.singlePoleSpace k P π 1) (fun f hf => h f hf)
      omega
    obtain ⟨y, hCubeBound3, hy2⟩ : ∃ y ∈ ArithmeticCore.PadicCubicGrowth.bounded_family_reduction.singlePoleSpace k P π 3, y ∉ ArithmeticCore.PadicCubicGrowth.bounded_family_reduction.singlePoleSpace k P π 2 := by
      by_contra h
      push Not at h
      have := Submodule.finrank_mono (t := ArithmeticCore.PadicCubicGrowth.bounded_family_reduction.singlePoleSpace k P π 2) (fun f hf => h f hf)
      omega
    obtain ⟨a0, a1, a2, a3, hMulLeftLe, hGrowth10, ha0, hrel⟩ :=
      ArithmeticCore.PadicCubicGrowth.bounded_family_reduction.exists_cubic_relation_of_pole_orders hP hπ (fin 6) (by omega) x y hx2 hx1 hCubeBound3 hy2
    exact ArithmeticCore.PadicCubicGrowth.bounded_family_reduction.rational_or_cubic_of_cubic_relation hC x y (hdeg 1 x hx2 hx1) (hdeg 2 y hCubeBound3 hy2)
      a0 a1 a2 a3 hMulLeftLe hGrowth10 ha0 hrel

end ArithmeticCore.PadicCubicGrowth
