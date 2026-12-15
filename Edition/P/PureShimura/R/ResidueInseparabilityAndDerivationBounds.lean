/- Reading edition
Studies truncated power sums in an element with coefficients from an integral base,
bounding term valuations, describing inseparable residue extensions of prime degree, and
constructing a derivation generator with controlled denominators.
-/

import P.PureShimura.V.ValuationDerivationAuxiliaryFacts

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.ModPFrobenius.P
open Finset

variable {Ω : Type} [Field Ω] {K L : Subfield Ω} {w : ValuationSubring Ω} {N n : ℕ} {π x y : Ω}
def IntegralCoeffsIn (K : Subfield Ω) (w : ValuationSubring Ω) (c : ℕ → Ω) : Prop := ∀ i, c i ∈ K ∧ c i ∈ w
abbrev scaleChain (c : ℕ → Ω) (x : Ω) (n : ℕ) : Ω := ∑ i ∈ range n, c i * x ^ i
theorem IntegralCoeffsIn.mem_hom_iff_intertwines {c} (h : IntegralCoeffsIn K w c) (hx : x ∈ w) (n : ℕ) : scaleChain c x n ∈ w := sum_mem fun i _ => mul_mem (h i).2 (pow_mem hx i)
theorem IntegralCoeffsIn.shiftDerivation {c} (h : IntegralCoeffsIn K w c) : IntegralCoeffsIn K w fun i => c (i + 1) * (i + 1 : ℕ) := fun i =>
  ⟨mul_mem (h _).1 (natCast_mem _ _), mul_mem (h _).2 (natCast_mem _ _)⟩

theorem eq_zero_of_zsmul_eq_zero (d : HasSpanningSetOfCard K L N) (w : ValuationSubring Ω) (hx : x ∈ L) (hy : y ∈ L) (h : N < n + n) : ∃ c c', IntegralCoeffsIn K w c ∧ IntegralCoeffsIn K w c' ∧
    (∃ i < n, w.valuation (c i) = 1 ∨ w.valuation (c' i) = 1) ∧ scaleChain c x n = -(scaleChain c' x n * y) := by
  obtain ⟨c, c1, ⟨i, c2, finiteness_branch_of_auxiliary_results⟩, slotLabels⟩ := exists_unit_coeff_linear_relation d w (fun i => if i < n then x ^ i else x ^ (i - n) * y)
    (fun i => ite_mem.2 ⟨fun _ => pow_mem hx i, fun _ => mul_mem (pow_mem hx _) hy⟩) h
  refine ⟨c, fun i => c (n + i), c1, fun i => c1 _, ?_, eq_neg_of_add_eq_zero_left (.trans ?_ slotLabels)⟩
  · obtain a | a := lt_or_ge i n
    · exact ⟨i, a, .inl finiteness_branch_of_auxiliary_results⟩
    · exact ⟨i - n, by omega, .inr (by simpa only [Nat.add_sub_cancel' a] using finiteness_branch_of_auxiliary_results)⟩
  rw [sum_range_add, sum_mul]
  exact congrArg₂ _ (sum_congr rfl fun i a => by rw [if_pos (mem_range.1 a)]) (sum_congr rfl fun i _ => by simp [mul_assoc])

theorem exists_coeffs_derivation_approx {r : ℕ} (d : K ≤ L) (h : isUniformizerFor K w π) (hx : x ∈ L ∧ x ∈ w) (D : Fin r → Derivation ℤ Ω Ω)
    (h1 : ∀ i, D i π = 0 ∧ ∀ a ∈ K, a ∈ w → D i a ∈ w) {C : ℕ} (h2 : ∀ i, ∀ y ∈ L, y ∈ w → π ^ C * D i y ∈ w)
    (sp : ∀ y ∈ L, y ∈ w → ∃ c, IntegralCoeffsIn K w c ∧ w.valuation (y - scaleChain c x (n + 1)) ≤ w.valuation π) :
    ∀ y ∈ L, y ∈ w → ∃ c, IntegralCoeffsIn K w c ∧ ∀ i, D i y - scaleChain c x n * D i x ∈ w := fun y a b => by
  have k : ∀ M, ∃ c z, IntegralCoeffsIn K w c ∧ z ∈ L ∧ z ∈ w ∧ y = scaleChain c x (n + 1) + π ^ M * z := fun M => by
    induction M with
    | zero => exact ⟨0, y, fun _ => ⟨zero_mem _, zero_mem _⟩, a, b, by simp [scaleChain]⟩
    | succ M ih =>
      obtain ⟨c, z, c1, hOneLeZ2, hTraceBound3, e⟩ := ih
      obtain ⟨c', c2, finiteness_branch_of_auxiliary_results⟩ := sp z hOneLeZ2 hTraceBound3
      refine ⟨fun i => c i + π ^ M * c' i, _, fun i => ⟨add_mem (c1 i).1 (mul_mem (pow_mem h.1 M) (c2 i).1), add_mem (c1 i).2
        (mul_mem (pow_mem (mem_of_valuation_lt_one h.2.2.1) M) (c2 i).2)⟩, div_mem (sub_mem hOneLeZ2 (sum_mem fun i _ => mul_mem (d (c2 i).1)
          (pow_mem hx.1 i))) (d h.1), coordWeight finiteness_branch_of_auxiliary_results, ?_⟩
      rw [e, pow_succ, mul_assoc, mul_div_cancel₀ _ h.2.1]
      simp only [scaleChain, add_mul, sum_add_distrib, mul_assoc, ← mul_sum]
      ring
  obtain ⟨c, z, c1, hOneLeZ2, hTraceBound3, rfl⟩ := k C
  refine ⟨_, c1.shiftDerivation, fun i => ?_⟩
  rw [map_add, derivation_poly_sum_eq, Derivation.leibniz, Derivation.leibniz_pow, (h1 i).1, add_right_comm, add_sub_cancel_right]
  simpa using add_mem (sum_mem fun j _ => mul_mem ((h1 i).2 _ (c1 j).1 (c1 j).2) (pow_mem hx.2 j)) (h2 i z hOneLeZ2 hTraceBound3)

theorem bound {D : Derivation ℤ Ω Ω} {ρ v : Ω} {c} (hρ : ρ ∈ K) (h0 : D ρ = 0) (e : x ^ (n + 1) = ρ * v) (c1 : IntegralCoeffsIn K w c)
    (c2 : D v - scaleChain c x n * D x ∈ w) (hMax2 : ∀ c : ℕ → Ω, (∀ i, c i ∈ K) → w.valuation (c n * x ^ n) ≤ w.valuation (scaleChain c x (n + 1))) :
    w.valuation ((n + 1 : ℕ) * x ^ n * D x) ≤ w.valuation ρ := by
  have a := hMax2 (fun i => if i = n then (n + 1 : ℕ) else -ρ * c i) fun i =>
    ite_mem.2 ⟨fun _ => natCast_mem _ _, fun _ => mul_mem (neg_mem hρ) (c1 i).1⟩
  rw [scaleChain, sum_range_succ, sum_congr rfl fun i a => by rw [if_neg (mem_range.1 a).ne, mul_assoc], ← mul_sum, if_pos rfl] at a
  have b := congrArg D e
  simp only [Derivation.leibniz, Derivation.leibniz_pow, h0, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel] at b
  rw [map_mul]
  refine (mul_le_mul_left a _).trans ?_
  rw [← map_mul, show (-ρ * scaleChain c x n + (n + 1 : ℕ) * x ^ n) * D x = ρ * (D v - scaleChain c x n * D x) by linear_combination b, map_mul]
  exact mul_le_of_le_one_right' (valuation_aeval_le_one c2)

open Polynomial IsLocalRing in
theorem valuation_coeff_lt_one_of_scaleChain {p : ℕ} (hp : p.Prime) (h : w.valuation p < 1) (hx : x ∈ w) {a : Ω} (a1 : a ∈ K) (a2 : w.valuation (x ^ p - a) < 1)
    (a3 : ∀ b ∈ K, 1 ≤ w.valuation (x - b)) {c} (c1 : IntegralCoeffsIn K w c) (c2 : w.valuation (scaleChain c x p) < 1) : ∀ i < p, w.valuation (c i) < 1 := by
  have := Fact.mk hp
  have := residue_eq_zero_iff10 hp h
  let F : Subfield (ResidueField w) := { (K.toSubring.comap w.subtype).map (residue w) with
    inv_mem' := by
      rintro _ ⟨b, b1, rfl⟩
      by_cases z : residue w b = 0
      · exact ⟨0, K.zero_mem, by rw [z, inv_zero]; exact map_zero _⟩
      obtain ⟨u0, -, u⟩ := valuation_eq_one_iff6.1 ((valuation_aeval_le_one b.2).antisymm (not_lt.1 (mt (residue_eq_zero_iff8 b).2 z)))
      exact ⟨⟨_, u⟩, K.inv_mem b1, eq_inv_of_mul_eq_one_left (by
        rw [← map_mul, ← map_one (residue w)]; exact congrArg _ (Subtype.ext (inv_mul_cancel₀ u0)))⟩ }
  have haMem20 : a ∈ w := sub_sub_cancel (x ^ p) a ▸ sub_mem (pow_mem hx p) (mem_of_valuation_lt_one a2)
  have e : residue w ⟨x, hx⟩ ^ p = residue w ⟨a, haMem20⟩ := by
    rw [← sub_eq_zero, ← map_pow, ← map_sub, residue_eq_zero_iff8]; exact a2
  have m := minpoly.eq_of_irreducible_of_monic (A := F) (x := residue w ⟨x, hx⟩) (X_pow_sub_C_irreducible_of_prime hp
    (a := ⟨_, ⟨a, haMem20⟩, a1, rfl⟩) fun ⟨_, b, b1, rfl⟩ z => (a3 b b1).not_gt ((residue_eq_zero_iff8 (⟨x, hx⟩ - b)).1 (by
      rw [map_sub, sub_eq_zero]; exact frobenius_inj _ p (e.trans (congrArg Subtype.val z).symm))))
    (by simp only [map_sub, aeval_X_pow, aeval_C, sub_eq_zero]; exact e) (monic_X_pow_sub_C _ hp.ne_zero)
  have li := linearIndependent_pow (K := F) (residue w ⟨x, hx⟩)
  rw [← m, natDegree_X_pow_sub_C] at li
  refine fun i hi => (residue_eq_zero_iff8 ⟨_, (c1 i).2⟩).1 (congrArg Subtype.val (Fintype.linearIndependent_iff.1 li
    (fun i => ⟨_, ⟨c i, (c1 i).2⟩, (c1 i).1, rfl⟩) ?_ ⟨i, hi⟩))
  refine .trans ?_ ((residue_eq_zero_iff8 (∑ i : Fin p, ⟨c i, (c1 i).2⟩ * (⟨x, hx⟩ : w) ^ i.1)).2 (by simpa [scaleChain, sum_range] using c2))
  simp only [map_sum, map_mul, map_pow]
  rfl

theorem valuation_scaleChain_pow_sub_lt_one {p : ℕ} (hp : p.Prime) (h : w.valuation p < 1) (hx : x ∈ w) {a : Ω} (a2 : w.valuation (x ^ p - a) < 1) {c}
    (c1 : IntegralCoeffsIn K w c) (n : ℕ) : w.valuation (scaleChain c x n ^ p - scaleChain (c · ^ p) a n) < 1 := by
  have := Fact.mk hp
  have := residue_eq_zero_iff10 hp h
  have haMem20 : a ∈ w := sub_sub_cancel (x ^ p) a ▸ sub_mem (pow_mem hx p) (mem_of_valuation_lt_one a2)
  have e := (residue_eq_zero_iff8 ((⟨x, hx⟩ : w) ^ p - ⟨a, haMem20⟩)).2 a2
  rw [map_sub, map_pow, sub_eq_zero] at e
  have := (residue_eq_zero_iff8 ((∑ i ∈ range n, ⟨c i, (c1 i).2⟩ * (⟨x, hx⟩ : w) ^ i) ^ p -
      ∑ i ∈ range n, (⟨c i, (c1 i).2⟩ : w) ^ p * (⟨a, haMem20⟩ : w) ^ i)).1 (by
    simp only [map_sub, map_pow, map_sum, map_mul, sum_pow_char, mul_pow, ← e, ← pow_mul, mul_comm p, sub_self])
  simpa [scaleChain] using this

theorem valuation_natCast_eq_one_of_not_dvd4 {p i : ℕ} (hp : p.Prime) (h : w.valuation p < 1) (d : ¬ p ∣ i) : w.valuation i = 1 := by
  have := residue_eq_zero_iff10 hp h
  exact by_contra fun n => d ((CharP.cast_eq_zero_iff _ p i).1 ((map_natCast (IsLocalRing.residue w) i).symm.trans
    ((residue_eq_zero_iff8 (w := w) i).2 (valuation_lt_one_of_ne_one (natCast_mem w i) n))))

theorem scaleChain_descent_or_pow_approx {p : ℕ} (hp : p.Prime) (h : w.valuation p < 1) (hy : y ∈ w) (n : ℕ) : n ≤ p + p → ∀ c, IntegralCoeffsIn K w c →
    (∃ i < n, w.valuation (c i) = 1) → w.valuation (scaleChain c y n) < 1 → (∃ n c, IntegralCoeffsIn K w c ∧ w.valuation (scaleChain c y (n + 1)) < 1 ∧
      w.valuation (scaleChain (fun i => c (i + 1) * (i + 1 : ℕ)) y n) = 1) ∨ ∃ a ∈ K, w.valuation (y ^ p - a) < 1 := by
  induction n with
  | zero => exact fun _ _ _ ⟨_, a, _⟩ => absurd a (by omega)
  | succ n ih =>
    rintro l c c1 ⟨j, hFirstCond, hSum8⟩ finiteness_branch_of_auxiliary_results
    refine or_iff_not_imp_left.2 fun H => by_contra fun H' => ?_
    have k : ∀ i < n + 1, i ≠ 0 → i ≠ p → w.valuation (c i) < 1 := fun i a b b' => valuation_lt_one_of_ne_one (c1 i).2 fun e => by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero b
      refine (ih (by omega) _ c1.shiftDerivation ⟨i, by omega, ?_⟩ (valuation_lt_one_of_ne_one (c1.shiftDerivation.mem_hom_iff_intertwines hy n) fun e => H ⟨n, c, c1, finiteness_branch_of_auxiliary_results, e⟩)).elim H H'
      rw [map_mul, e, valuation_natCast_eq_one_of_not_dvd4 hp h fun d => b' (Nat.eq_of_dvd_of_lt_two_mul b d (by omega)), mul_one]
    have s : ∀ t ⊆ range (n + 1), (∀ i < n + 1, i ∉ t → w.valuation (c i) < 1) → w.valuation (∑ i ∈ t, c i * y ^ i) < 1 :=
      fun t a b => by
        rw [eq_sub_of_add_eq' (sum_sdiff (f := fun i => c i * y ^ i) a)]
        exact w.valuation.map_sub_lt finiteness_branch_of_auxiliary_results (w.valuation.map_sum_lt one_ne_zero fun i e =>
          small (b i (mem_range.1 (mem_sdiff.1 e).1) (mem_sdiff.1 e).2) (pow_mem hy i))
    by_cases u : p < n + 1 ∧ w.valuation (c p) = 1
    · have := s {0, p} (by simp [insert_subset_iff, u.1]) fun i a b => k i a (fun e => b (by simp [e])) fun e => b (by simp [e])
      obtain ⟨u0, -, u⟩ := valuation_eq_one_iff6.1 u.2
      refine H' ⟨-c 0 / c p, div_mem (neg_mem (c1 0).1) (c1 p).1, .trans_eq' (small this u) (congrArg _ ?_)⟩
      rw [sum_pair hp.ne_zero.symm]
      field_simp
      ring
    have k' : ∀ i < n + 1, i ≠ 0 → w.valuation (c i) < 1 := fun i a b =>
      (eq_or_ne i p).elim (fun e => valuation_lt_one_of_ne_one (c1 i).2 fun z => u (e ▸ ⟨a, z⟩)) (k i a b)
    have := s {0} (by simp) fun i a b => k' i a (mt mem_singleton.2 b)
    exact ((eq_or_ne j 0).elim (fun e => by simpa [e] using this) (k' j hFirstCond)).ne hSum8

theorem lead (h : isUniformizerFor K w π) (hx : w.valuation x < 1) (e : w.valuation π = w.valuation x ^ n) :
    (∀ a ∈ K, ∀ b ∈ K, ∀ i < n, ∀ j < n, a ≠ 0 → w.valuation (a * x ^ i) = w.valuation (b * x ^ j) → i = j) ∧
    ∀ c : ℕ → Ω, (∀ i, c i ∈ K) → ∀ i < n, c i ≠ 0 → ∃ j < n, c j ≠ 0 ∧ w.valuation (c i * x ^ i) ≤ w.valuation (c j * x ^ j) ∧
      w.valuation (scaleChain c x n - c j * x ^ j) < w.valuation (c j * x ^ j) := by
  have x0 : ∀ i < n, 0 < w.valuation x := fun i a => zero_lt_iff.2 fun z => h.2.1 (by
    rwa [z, zero_pow (by omega), map_eq_zero] at e)
  have hK6 : ∀ a ∈ K, ∀ b ∈ K, ∀ i j, i < j → j < n → b ≠ 0 → w.valuation (a * x ^ i) ≠ w.valuation (b * x ^ j) :=
    fun a a1 b b1 i j l l' exists_injective_family_of_distinct_fibers z => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt l
      rw [add_assoc, pow_add, mul_left_comm, mul_comm a, map_mul, map_mul, map_pow, mul_right_inj' (pow_pos (x0 _ l') i).ne',
        mul_comm b, map_mul, ← div_eq_iff (by simpa using exists_injective_family_of_distinct_fibers), ← map_div₀, map_pow] at z
      have := h.2.2.2.1 _ (div_mem a1 b1) (z ▸ pow_lt_one₀ zero_le hx (by omega))
      rw [z, e] at this
      exact this.not_gt (pow_lt_pow_right_of_lt_one₀ (x0 _ l') hx (by omega))
  have k : ∀ a ∈ K, ∀ b ∈ K, ∀ i < n, ∀ j < n, a ≠ 0 → w.valuation (a * x ^ i) = w.valuation (b * x ^ j) → i = j :=
    fun a a1 b b1 i one_le_I_two j hFirstCond a0 z => (lt_trichotomy i j).elim (fun l => absurd z (hK6 a a1 b b1 i j l hFirstCond fun exists_injective_family_of_distinct_fibers => by
      simp [exists_injective_family_of_distinct_fibers, a0, (x0 i one_le_I_two).ne'] at z)) fun l => l.elim id fun l => absurd z.symm (hK6 b b1 a a1 j i l one_le_I_two a0)
  refine ⟨k, fun c c1 i one_le_I_two c0 => ?_⟩
  obtain ⟨j, hFirstCond, hSum8⟩ := exists_max_image (range n) (fun i => w.valuation (c i * x ^ i)) ⟨i, mem_range.2 one_le_I_two⟩
  have p0 : w.valuation (c j * x ^ j) ≠ 0 := fun z => by simpa [z, c0, (x0 i one_le_I_two).ne'] using hSum8 i (mem_range.2 one_le_I_two)
  have hNeZero43 : c j ≠ 0 := fun z => p0 (by simp [z])
  refine ⟨j, mem_range.1 hFirstCond, hNeZero43, hSum8 i (mem_range.2 one_le_I_two), ?_⟩
  rw [scaleChain, ← sum_erase_eq_sub hFirstCond]
  exact w.valuation.map_sum_lt p0 fun l a => (hSum8 l (mem_of_mem_erase a)).lt_of_ne fun z =>
    (mem_erase.1 a).1 (k _ (c1 j) _ (c1 l) j (mem_range.1 hFirstCond) l (mem_range.1 (mem_of_mem_erase a)) hNeZero43 z.symm).symm

theorem term_val_le_sum_of_reduced_indep (hx : w.valuation x = 1) (I : ∀ c, IntegralCoeffsIn K w c → w.valuation (scaleChain c x n) < 1 → ∀ i < n, w.valuation (c i) < 1)
    (c : ℕ → Ω) (c1 : ∀ i, c i ∈ K) (i : ℕ) (hi : i < n) : w.valuation (c i * x ^ i) ≤ w.valuation (scaleChain c x n) := by
  obtain ⟨j, hFirstCond, hSum8⟩ := exists_max_image (range n) (fun i => w.valuation (c i)) ⟨i, mem_range.2 hi⟩
  rw [map_mul, map_pow, hx, one_pow, mul_one]
  refine (hSum8 i (mem_range.2 hi)).trans (not_lt.1 fun H => ?_)
  have hNeZero43 := zero_le.trans_lt H
  refine (I (fun i => if i < n then c i / c j else 0) (fun i => ⟨ite_mem.2 ⟨fun _ => div_mem (c1 i) (c1 j), fun _ => zero_mem _⟩,
    ite_mem.2 ⟨fun a => coordWeight (hSum8 i (mem_range.2 a)), fun _ => zero_mem _⟩⟩) ?_ j (mem_range.1 hFirstCond)).ne ?_
  · rw [scaleChain, sum_congr rfl fun i a => by rw [if_pos (mem_range.1 a), div_mul_eq_mul_div], ← sum_div, map_div₀, div_lt_one₀ hNeZero43]
    exact H
  · rw [if_pos (mem_range.1 hFirstCond), map_div₀, div_self hNeZero43.ne']

theorem uniformizer_and_pth_power_residues (hp : (n + 1).Prime) (d : HasSpanningSetOfCard K L (n + 1 + 1)) (h : isUniformizerFor K w π) (hWitness : w.valuation (n + 1 : ℕ) < 1) (hx : x ∈ L ∧ x ∈ w)
    {a : Ω} (a1 : a ∈ K) (a2 : w.valuation (x ^ (n + 1) - a) < 1) (a3 : ∀ b ∈ K, 1 ≤ w.valuation (x - b)) :
    (∀ y ∈ L, w.valuation y < 1 → w.valuation y ≤ w.valuation π) ∧ ∀ y ∈ L, y ∈ w →
      (∃ a ∈ K, w.valuation (y ^ (n + 1) - a) < 1) ∧ ∃ c, IntegralCoeffsIn K w c ∧ w.valuation (y - scaleChain c x (n + 1)) < 1 := by
  have I := fun c => valuation_coeff_lt_one_of_scaleChain (c := c) hp hWitness hx.2 a1 a2 a3
  have haMem20 : a ∈ w := sub_sub_cancel (x ^ (n + 1)) a ▸ sub_mem (pow_mem hx.2 _) (mem_of_valuation_lt_one a2)
  have k : ∀ y ∈ L, y ∈ w → ∃ c c', IntegralCoeffsIn K w c ∧ IntegralCoeffsIn K w c' ∧ w.valuation (scaleChain c' x (n + 1)) = 1 ∧
      scaleChain c x (n + 1) = scaleChain c' x (n + 1) * y := fun y b b' => by
    obtain ⟨c, c', c1, c2, ⟨i, finiteness_branch_of_auxiliary_results, slotLabels⟩, e⟩ := eq_zero_of_zsmul_eq_zero d w hx.1 (neg_mem b) (show _ < n + 1 + (n + 1) by have := hp.one_lt; omega)
    rw [mul_neg, neg_neg] at e
    exact ⟨c, c', c1, c2, by_contra fun z => slotLabels.elim (I c c1 (e ▸ small (valuation_lt_one_of_ne_one (c2.mem_hom_iff_intertwines hx.2 _) z) b') i finiteness_branch_of_auxiliary_results).ne
      (I c' c2 (valuation_lt_one_of_ne_one (c2.mem_hom_iff_intertwines hx.2 _) z) i finiteness_branch_of_auxiliary_results).ne, e⟩
  let S : Ω → Prop := fun y => ∃ c, IntegralCoeffsIn K w c ∧ w.valuation (y - scaleChain c x (n + 1)) < 1
  have s1 : ∀ b ∈ K, b ∈ w → ∀ y, S y → S (b * y) := fun b b1 b2 y ⟨c, c1, c2⟩ => ⟨fun i => b * c i, fun i =>
    ⟨mul_mem b1 (c1 i).1, mul_mem b2 (c1 i).2⟩, by simpa only [scaleChain, mul_comm _ b, mul_sub, mul_sum, mul_assoc] using small c2 b2⟩
  have s2 : ∀ y, S y → S (x * y) := fun y ⟨c, c1, c2⟩ => ⟨fun i => i.casesOn (c n * a) c, fun i => i.casesOn
    ⟨mul_mem (c1 n).1 a1, mul_mem (c1 n).2 haMem20⟩ c1, .trans_eq' (w.valuation.map_add_lt (small c2 hx.2) (small a2 (c1 n).2))
      (congrArg _ (by
        rw [scaleChain, scaleChain, sum_range_succ fun i => c i * x ^ i, sum_range_succ']
        simp only [pow_succ, ← mul_assoc, ← sum_mul, Nat.rec_zero]
        ring))⟩
  have hMulClosed : ∀ c, IntegralCoeffsIn K w c → ∀ y, S y → S (scaleChain c x (n + 1) * y) := fun c c1 y s => by
    rw [sum_mul]
    refine sum_induction _ S (fun y z ⟨c, c1, c2⟩ ⟨c', finiteness_branch_of_auxiliary_results, slotLabels⟩ => ⟨c + c', fun i => ⟨add_mem (c1 i).1 (finiteness_branch_of_auxiliary_results i).1,
      add_mem (c1 i).2 (finiteness_branch_of_auxiliary_results i).2⟩, ?_⟩) ⟨0, fun _ => ⟨zero_mem _, zero_mem _⟩, by simp [scaleChain]⟩ fun i _ => ?_
    · simpa only [scaleChain, Pi.add_apply, add_mul, sum_add_distrib, add_sub_add_comm] using w.valuation.map_add_lt c2 slotLabels
    · rw [mul_assoc]
      exact s1 _ (c1 i).1 (c1 i).2 _ (i.rec (by simpa) fun i ih => by rw [pow_succ', mul_assoc]; exact s2 _ ih)
  refine ⟨fun y b b' => ?_, fun y b b' => ?_⟩
  · obtain ⟨c, c', c1, c2, finiteness_branch_of_auxiliary_results, e⟩ := k y b (mem_of_valuation_lt_one b')
    have v : w.valuation (scaleChain c x (n + 1)) = w.valuation y := by rw [e, map_mul, finiteness_branch_of_auxiliary_results, one_mul]
    exact v ▸ w.valuation.map_sum_le fun i hi => (map_mul _ _ _).trans_le ((mul_le_of_le_one_right' (valuation_aeval_le_one (pow_mem hx.2 i))).trans
      (h.2.2.2.1 _ (c1 i).1 (I c c1 (v ▸ b') i (mem_range.1 hi))))
  obtain ⟨c, c', c1, c2, finiteness_branch_of_auxiliary_results, e⟩ := k y b b'
  have f1 := valuation_scaleChain_pow_sub_lt_one hp hWitness hx.2 a2 c1 (n + 1)
  have f2 := valuation_scaleChain_pow_sub_lt_one hp hWitness hx.2 a2 c2 (n + 1)
  have m : ∀ {c}, IntegralCoeffsIn K w c → scaleChain (c · ^ (n + 1)) a (n + 1) ∈ K := fun c1 => sum_mem fun i _ => mul_mem (pow_mem (c1 i).1 _) (pow_mem a1 i)
  obtain ⟨u0, -, u⟩ := valuation_eq_one_iff6.1 (controlled_approx_of_same_point (by rw [map_pow, finiteness_branch_of_auxiliary_results, one_pow]) (w.valuation.map_sub_swap _ _ ▸ f2))
  obtain ⟨c'', d1, d2⟩ := s1 _ (inv_mem (m c2)) u _ (n.rec (motive := fun j => S (scaleChain c' x (n + 1) ^ j * scaleChain c x (n + 1)))
    ⟨c, c1, by simp⟩ fun j ih => by rw [pow_succ', mul_assoc]; exact hMulClosed _ c2 _ ih)
  rw [e] at f1 d2
  refine ⟨⟨_, div_mem (m c1) (m c2), .trans_eq' (small (w.valuation.map_sub_lt f1 (small f2 (pow_mem b' (n + 1)))) u) (congrArg _ ?_)⟩,
    c'', d1, .trans_eq' (w.valuation.map_sub_lt d2 (small (small f2 u) b')) (congrArg _ ?_)⟩ <;> field_simp <;> ring

theorem exists_controlled_derivation_generator [CharZero Ω] {r : ℕ} (hp : (n + 1).Prime) (d : HasSpanningSetOfCard K L (n + 1 + 1)) (h : isUniformizerFor K w π) (hWitness : w.valuation (n + 1 : ℕ) < 1)
    (H : ∀ x ∈ L, x ∈ w → ∀ a ∈ K, w.valuation (x ^ (n + 1) - a) < 1 → ∃ b ∈ K, w.valuation (x - b) < 1) (D : Fin r → Derivation ℤ Ω Ω)
    (h1 : ∀ i, D i π = 0 ∧ ∀ a ∈ K, a ∈ w → D i a ∈ w) {C : ℕ} (h2 : ∀ i, ∀ y ∈ L, y ∈ w → π ^ C * D i y ∈ w) :
    ∃ x, ∃ q ∈ w, w.valuation (n + 1 : ℕ) < w.valuation q ∧ (∀ i, q * D i x ∈ w) ∧ ∀ y ∈ L, y ∈ w → ∃ c ∈ w, ∀ i, D i y - c * D i x ∈ w := by
  obtain ⟨x, x1, hXBound21, hxSpec, e, e1, e2⟩ := exists_uniformizer4 d h
  have p1 := hp.one_lt
  have x0 : x ≠ 0 := fun z => h.2.1 (by simpa [z] using hxSpec π (d.1 h.1) h.2.2.1)
  have v0 := w.valuation.pos_iff.2 x0
  have hValBound := mem_of_valuation_lt_one hXBound21
  have st : ∀ y ∈ L, y ∈ w → ∃ z ∈ L, z ∈ w ∧ ∃ u ∈ w, ∀ i, D i y - u * (z * D i x + x * D i z) ∈ w := fun y a b => by
    obtain ⟨c, c1, c2, finiteness_branch_of_auxiliary_results⟩ := exists_unit_coeff_linear_relation d w (y ^ ·) (pow_mem a) (Nat.lt_succ_self _)
    obtain ⟨m, c, c1, c2, finiteness_branch_of_auxiliary_results⟩ := (scaleChain_descent_or_pow_approx hp hWitness b _ (by omega) c c1 c2 (by simp [scaleChain, finiteness_branch_of_auxiliary_results])).elim id fun ⟨a', a1, a2⟩ =>
      (H y a b a' a1 a2).elim fun c c' => ⟨1, fun i => i.casesOn (-c) fun _ => 1, fun i => i.casesOn ⟨neg_mem c'.1, neg_mem
        (sub_sub_cancel y c ▸ sub_mem b (mem_of_valuation_lt_one c'.2))⟩ fun _ => ⟨one_mem _, one_mem _⟩, by
          simpa [scaleChain, sum_range_succ, neg_add_eq_sub] using c'.2, by simp [scaleChain]⟩
    have m1 : scaleChain c y (m + 1) ∈ L := sum_mem fun i _ => mul_mem (d.1 (c1 i).1) (pow_mem a i)
    obtain ⟨u0, -, u⟩ := valuation_eq_one_iff6.1 finiteness_branch_of_auxiliary_results
    refine ⟨_, div_mem m1 x1, coordWeight (hxSpec _ m1 c2), _, u, fun i => ?_⟩
    rw [← smul_eq_mul _ (D i x), ← smul_eq_mul x, ← Derivation.leibniz, div_mul_cancel₀ _ x0, derivation_poly_sum_eq, mul_add,
      inv_mul_cancel_left₀ u0, sub_add_cancel_right]
    exact neg_mem (mul_mem u (sum_mem fun j _ => mul_mem ((h1 i).2 _ (c1 j).1 (c1 j).2) (pow_mem b j)))
  have lin : ∀ y ∈ L, y ∈ w → ∃ c ∈ w, ∀ i, D i y - c * D i x ∈ w := by
    have k : ∀ M, ∀ y ∈ L, y ∈ w → ∃ z ∈ L, z ∈ w ∧ ∃ c ∈ w, ∃ u ∈ w, ∀ i, D i y - c * D i x - u * (x ^ M * D i z) ∈ w := fun M y a b =>
      M.rec ⟨y, a, b, 0, zero_mem _, 1, one_mem _, by simp⟩ fun M ⟨z, hOneLeZ2, hTraceBound3, c, c1, u, u1, ih⟩ => by
        obtain ⟨z', hzMemL, hzMemW, u', huMemW, f⟩ := st z hOneLeZ2 hTraceBound3
        refine ⟨z', hzMemL, hzMemW, _, add_mem c1 (mul_mem (mul_mem u1 (pow_mem hValBound M)) (mul_mem huMemW hzMemW)), _, mul_mem u1 huMemW, fun i => ?_⟩
        convert add_mem (ih i) (mul_mem (mul_mem u1 (pow_mem hValBound M)) (f i)) using 1
        rw [pow_succ]
        ring
    intro y a b
    obtain ⟨z, hOneLeZ2, hTraceBound3, c, c1, u, u1, f⟩ := k (e * C) y a b
    refine ⟨c, c1, fun i => ?_⟩
    have : x ^ (e * C) * D i z ∈ w := (w.valuation_le_one_iff _).1 (le_of_eq_of_le (by
      simp only [map_mul, map_pow, e2, pow_mul]) (valuation_aeval_le_one (h2 i z hOneLeZ2 hTraceBound3)))
    simpa only [sub_add_cancel] using add_mem (f i) (mul_mem u1 this)
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 from fun z => h.2.2.1.ne (by rw [e2, z, pow_zero]))
  replace e2 : w.valuation π = w.valuation x ^ (e + 1) := e2
  have hPowDivMem := div_mem (pow_mem x1 (e + 1)) (d.1 h.1)
  have hPowDivW : x ^ (e + 1) / π ∈ w := coordWeight (by rw [map_pow, e2])
  have ev := (mul_div_cancel₀ (x ^ (e + 1)) h.2.1).symm
  by_cases t : n + 1 ∣ e + 1
  · obtain rfl : e = n := Nat.succ_injective (Nat.eq_of_dvd_of_lt_two_mul e.succ_ne_zero t (by omega))
    obtain ⟨l1, hLead⟩ := lead h hXBound21 e2
    have f1 : ∀ y ∈ L, y ∈ w → ∃ b, (b ∈ K ∧ b ∈ w) ∧ w.valuation (y - b) < 1 := fun y a b => by
      by_cases u : w.valuation y = 1
      swap
      · exact ⟨0, ⟨zero_mem _, zero_mem _⟩, (sub_zero y).symm ▸ valuation_lt_one_of_ne_one b u⟩
      obtain ⟨c, c', c1, c2, ⟨i, finiteness_branch_of_auxiliary_results, slotLabels⟩, f⟩ := eq_zero_of_zsmul_eq_zero d w x1 (neg_mem a) (show _ < e + 1 + (e + 1) by omega)
      rw [mul_neg, neg_neg] at f
      have v : w.valuation (scaleChain c x (e + 1)) = w.valuation (scaleChain c' x (e + 1)) := by rw [f, map_mul, u, mul_one]
      have nz : ∀ {c}, IntegralCoeffsIn K w c → (w.valuation (scaleChain c x (e + 1)) ≠ 0 ↔ ∃ i < e + 1, c i ≠ 0) := fun {c} c1 =>
        ⟨fun z => by_contra fun z' => z (by
          rw [scaleChain, sum_eq_zero fun i a => by rw [not_not.1 fun b => z' ⟨i, mem_range.1 a, b⟩, zero_mul], map_zero]),
          fun ⟨i, a, b⟩ => (hLead c (c1 · |>.1) i a b).elim fun j g => by
            rw [w.valuation.map_eq_of_sub_lt g.2.2.2]; exact (zero_le.trans_lt g.2.2.2).ne'⟩
      have n1 : w.valuation (scaleChain c x (e + 1)) ≠ 0 := slotLabels.elim (fun z => (nz c1).2 ⟨i, finiteness_branch_of_auxiliary_results, (valuation_eq_one_iff6.1 z).1⟩)
        fun z => v ▸ (nz c2).2 ⟨i, finiteness_branch_of_auxiliary_results, (valuation_eq_one_iff6.1 z).1⟩
      obtain ⟨_, g1, g2⟩ := (nz c1).1 n1
      obtain ⟨_, hCompLeft, hCompRight⟩ := (nz c2).1 (v ▸ n1)
      obtain ⟨j, hFirstCond, hNeZero43, -, hSum8⟩ := hLead c (c1 · |>.1) _ g1 g2
      obtain ⟨k, hkFirstCond, hK6, -, hkSum⟩ := hLead c' (c2 · |>.1) _ hCompLeft hCompRight
      rw [w.valuation.map_eq_of_sub_lt hSum8, w.valuation.map_eq_of_sub_lt hkSum] at v
      obtain rfl := l1 _ (c1 j).1 _ (c2 k).1 j hFirstCond k hkFirstCond hNeZero43 v
      have g := w.valuation.map_sub_lt (hSum8.trans_eq v) (show w.valuation ((scaleChain c' x (e + 1) - c' j * x ^ j) * y) < _ by
        rwa [map_mul, u, mul_one])
      rw [← div_lt_one₀ (zero_le.trans_lt hkSum), ← map_div₀, f, show (scaleChain c' x (e + 1) * y - c j * x ^ j -
        (scaleChain c' x (e + 1) - c' j * x ^ j) * y) / (c' j * x ^ j) = y - c j / c' j by field_simp; ring] at g
      exact ⟨_, ⟨div_mem (c1 j).1 (c2 j).1, sub_sub_cancel y (c j / c' j) ▸ sub_mem b (mem_of_valuation_lt_one g)⟩, g⟩
    obtain ⟨c, c1, c2⟩ := exists_coeffs_derivation_approx (n := e) d.1 h ⟨x1, hValBound⟩ D h1 h2 (fun y a b => by
      rw [e2]
      induction e + 1 generalizing y with
      | zero => exact ⟨0, fun _ => ⟨zero_mem _, zero_mem _⟩, by simpa [scaleChain] using b⟩
      | succ M ih =>
        obtain ⟨c, c1, c2⟩ := f1 y a b
        obtain ⟨c', finiteness_branch_of_auxiliary_results, slotLabels⟩ := ih _ (div_mem (sub_mem a (d.1 c1.1)) x1) (coordWeight (hxSpec _ (sub_mem a (d.1 c1.1)) c2))
        refine ⟨fun i => i.casesOn c c', fun i => i.casesOn c1 finiteness_branch_of_auxiliary_results, le_of_eq_of_le ?_ ((mul_le_mul_left slotLabels _).trans_eq (pow_succ _ _).symm)⟩
        rw [← map_mul, sub_mul, div_mul_cancel₀ _ x0, scaleChain, sum_range_succ', sum_mul]
        simp [pow_succ, mul_assoc, sub_sub, add_comm]) _ hPowDivMem hPowDivW
    refine ⟨x, _, coordWeight (hxSpec _ (natCast_mem L _) hWitness), ?_, fun i => (w.valuation_le_one_iff _).1 ?_, lin⟩
    · rw [map_div₀, lt_div_iff₀ v0]
      exact mul_lt_of_lt_one_right (w.valuation.pos_iff.2 (Nat.cast_ne_zero.2 e.succ_ne_zero)) hXBound21
    have := bound h.1 (h1 i).1 ev c1 (c2 i) fun c a => by
      by_cases z : c e = 0
      · simp [z]
      exact (hLead c a e e.lt_succ_self z).elim fun j g => g.2.2.1.trans_eq (w.valuation.map_eq_of_sub_lt g.2.2.2).symm
    rw [div_mul_eq_mul_div, map_div₀, div_le_one₀ v0, ← mul_le_mul_iff_left₀ (pow_pos v0 e), ← pow_succ', ← e2, ← map_pow,
      ← map_mul, mul_right_comm]
    exact this
  obtain ⟨c, c1, c2⟩ := lin _ hPowDivMem hPowDivW
  refine ⟨x, 1, one_mem _, by rwa [map_one], fun i => (w.valuation_le_one_iff _).1 ?_, lin⟩
  have b := congrArg (D i) ev
  simp only [Derivation.leibniz, Derivation.leibniz_pow, (h1 i).1, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel] at b
  have q : w.valuation (π / x ^ e) < 1 := by rwa [map_div₀, e2, map_pow, pow_succ, mul_div_cancel_left₀ _ (pow_pos v0 e).ne']
  have u1 : w.valuation ((e + 1 : ℕ) - π / x ^ e * c) = 1 := controlled_approx_of_same_point (valuation_natCast_eq_one_of_not_dvd4 hp hWitness t) (by
    rw [sub_sub_cancel_left, Valuation.map_neg]; exact small q c1)
  refine le_of_eq_of_le (b := w.valuation (((e + 1 : ℕ) - π / x ^ e * c) * D i x)) (by rw [map_mul, map_mul, u1, map_one])
    (le_of_eq_of_le (congrArg _ ?_) (small q (c2 i)).le)
  generalize D i (x ^ (e + 1) / π) = z at b ⊢
  field_simp
  linear_combination b

open Matrix in
theorem biquadratic_eval_difference_bounds : galoisApprox := by
  intro Ω _ _ K L w π p hp d h hWitness r D t H
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have lt : ∀ {a : w.ValueGroup} {P : Prop}, a < 1 → a ≤ 1 ∧ (a = 1 → P) := fun a => ⟨a.le, fun e => absurd e a.ne⟩
  obtain _ | r := r
  · exact lt (by rwa [det_isEmpty, mul_one])
  have h1 := fun i => And.intro (H i).1 (H i).2.2.2
  obtain ⟨C, h2⟩ : ∃ C : ℕ, ∀ i, ∀ y ∈ L, y ∈ w → π ^ C * D i y ∈ w := by
    choose C hC using fun i => boundedStepPoints Ω K L w π _ d h (D i).toLinearMap.toAddMonoidHom (fun a _ b _ _ _ => by simp) (h1 i).2
    refine ⟨univ.sup C, fun i y a b => ?_⟩
    obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le' (le_sup (f := C) (mem_univ i))
    rw [e, pow_add, mul_assoc]
    exact mul_mem (pow_mem (mem_of_valuation_lt_one h.2.2.1) j) (hC i y a b)
  by_cases I : ∀ x ∈ L, x ∈ w → ∀ a ∈ K, w.valuation (x ^ (n + 1) - a) < 1 → ∃ b ∈ K, w.valuation (x - b) < 1
  · obtain ⟨x, q, hxBounded, hqFormula, hAdEq, hTensor⟩ := exists_controlled_derivation_generator hp d h hWitness I D h1 h2
    obtain ⟨D', a, -, b⟩ := exists_scaled_derivations D hxBounded hAdEq
    have := valuation_aeval_le_one (det_mem3 (A := of fun i b => D' i (t b)) fun i j => b _ (hTensor _ (H j).2.1 (H j).2.2.1) i)
    rw [a, map_mul] at this
    rw [map_mul]
    obtain z | z := (zero_le (a := w.valuation (of fun i b => D i (t b)).det)).eq_or_lt
    · exact lt (by rw [← z, mul_zero]; exact zero_lt_one)
    · exact lt ((mul_lt_mul_of_pos_right hqFormula z).trans_le this)
  push Not at I
  obtain ⟨x, x1, hXBound21, a, a1, a2, a3⟩ := I
  obtain ⟨e1, e2⟩ := uniformizer_and_pth_power_residues hp d h hWitness ⟨x1, hXBound21⟩ a1 a2 a3
  have ex := exists_coeffs_derivation_approx d.1 h ⟨x1, hXBound21⟩ D h1 h2 fun y a b => (e2 y a b).2.imp fun c g => ⟨g.1, e1 _ (sub_mem a (sum_mem fun i _ =>
    mul_mem (d.1 (g.1 i).1) (pow_mem x1 i))) g.2⟩
  have hValXOne : w.valuation x = 1 := (valuation_aeval_le_one hXBound21).antisymm (sub_zero x ▸ a3 0 (zero_mem _))
  have hScaledDerivMem : ∀ i, (n + 1 : ℕ) * D i x ∈ w := fun i => by
    obtain ⟨c, c1, c2⟩ := ex _ (pow_mem x1 (n + 1)) (pow_mem hXBound21 _)
    have := bound (one_mem K) (D i).map_one_eq_zero (one_mul _).symm c1 (c2 i) fun c g =>
      term_val_le_sum_of_reduced_indep hValXOne (fun c => valuation_coeff_lt_one_of_scaleChain hp hWitness hXBound21 a1 a2 a3) c g n n.lt_succ_self
    rwa [mul_right_comm, map_mul, map_pow, hValXOne, one_pow, mul_one, map_one, w.valuation_le_one_iff] at this
  have lin : ∀ y ∈ L, y ∈ w → ∃ c ∈ w, ∀ i, D i y - c * D i x ∈ w := fun y a b => (ex y a b).elim fun c g => ⟨_, g.1.mem_hom_iff_intertwines hXBound21 n, g.2⟩
  obtain ⟨D', b1, b2, hDPrimeSpec⟩ := exists_scaled_derivations D (natCast_mem w _) hScaledDerivMem
  have hCardLe := fun i j => hDPrimeSpec _ (lin _ (H j).2.1 (H j).2.2.1) i
  have dp : ∀ (D : Derivation ℤ Ω Ω) y, D π = 0 → D y = π * D (y / π) := fun D y z => by
    rw [← smul_eq_mul, ← add_zero (π • _), ← smul_zero (y / π), ← z, ← Derivation.leibniz, mul_div_cancel₀ _ h.2.1]
  refine ⟨b1 t ▸ valuation_aeval_le_one (det_mem3 hCardLe), fun e => ⟨⟨e1, fun y a b => (e2 y a b).1, by_contra fun z => ?_⟩,
    prime_dvd_coeff_of_valuation_lt_one hp hWitness D' t (fun i => ⟨(H i).2.1, (H i).2.2.1⟩) hCardLe (fun i y a b => ?_) (b1 t ▸ e)⟩⟩
  · push Not at z
    obtain ⟨D'', c1, -, c2⟩ := exists_scaled_derivations (x := π * x) D (coordWeight (e1 _ (natCast_mem L _) hWitness)) fun i => by
      rw [dp _ _ (H i).1, mul_div_cancel_left₀ _ h.2.1, ← mul_assoc, div_mul_cancel₀ _ h.2.1]; exact hScaledDerivMem i
    have := small h.2.2.1 (det_mem3 (A := of fun i b => D'' i (t b)) fun i j => c2 _ (by
      obtain ⟨a, a1, a2⟩ := z j
      have m := sub_mem (H j).2.1 (d.1 a1)
      obtain ⟨c, g1, g2⟩ := lin _ (div_mem m (d.1 h.1)) (coordWeight (e1 _ m a2))
      refine ⟨c, g1, fun i => ?_⟩
      convert add_mem ((h1 i).2 a a1 (sub_sub_cancel (t j) a ▸ sub_mem (H j).2.2.1 (mem_of_valuation_lt_one a2))) (mul_mem (mem_of_valuation_lt_one h.2.2.1) (g2 i)) using 1
      rw [mul_sub, ← dp _ _ (H i).1, dp _ (π * x) (H i).1, mul_div_cancel_left₀ _ h.2.1, map_sub]
      ring) i)
    rw [c1, ← mul_assoc, mul_div_cancel₀ _ h.2.1] at this
    exact this.ne e
  · rw [dp _ y (b2 π (fun i => (H i).1) i)]
    exact small h.2.2.1 (hDPrimeSpec _ (lin _ (div_mem a (d.1 h.1)) (coordWeight (e1 y a b))) i)

end PureShimura2.ModPFrobenius.P
