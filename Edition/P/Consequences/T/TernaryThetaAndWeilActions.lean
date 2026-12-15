/- Reading edition
Establishes cyclotomic character identities, bounds small ternary norm sets, computes Weil
tensor actions, and controls upper triangular elements in Cartan normalizers.
-/

module
public import P.Consequences.D.DiscriminantRatiosAndThetaNonvanishing

@[expose] public section

namespace ArithmeticResults.TernaryThetaWeilTheory

open ArithmeticResults StatementData Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime]

section Reduce

variable {K : Type} [Field K] (χ : cyclotomicIntegers p →+* K)

noncomputable def extendedChar (z : ℂ) : K :=
  if h : z ∈ cyclotomicIntegers p then χ ⟨z, h⟩ else 0

theorem cyclotomic_eval_of_mem {z : ℂ} (h : z ∈ cyclotomicIntegers p) : extendedChar χ z = χ ⟨z, h⟩ := by
  simp [extendedChar, h]

theorem extended_char_add {z w : ℂ} (hz : z ∈ cyclotomicIntegers p) (hw : w ∈ cyclotomicIntegers p) :
    extendedChar χ (z + w) = extendedChar χ z + extendedChar χ w := by
  rw [cyclotomic_eval_of_mem χ (add_mem hz hw), cyclotomic_eval_of_mem χ hz, cyclotomic_eval_of_mem χ hw, ← map_add]
  rfl

theorem extended_char_mul {z w : ℂ} (hz : z ∈ cyclotomicIntegers p) (hw : w ∈ cyclotomicIntegers p) :
    extendedChar χ (z * w) = extendedChar χ z * extendedChar χ w := by
  rw [cyclotomic_eval_of_mem χ (mul_mem hz hw), cyclotomic_eval_of_mem χ hz, cyclotomic_eval_of_mem χ hw, ← map_mul]
  rfl

theorem cyclotomic_eval_natCast (m : ℕ) : extendedChar χ (m : ℂ) = m := by
  rw [cyclotomic_eval_of_mem χ (natCast_mem _ m), ← map_natCast χ m]
  rfl

theorem cyclotomic_eval_intCast (m : ℤ) : extendedChar χ (m : ℂ) = m := by
  rw [cyclotomic_eval_of_mem χ (intCast_mem _ m), ← map_intCast χ m]
  rfl

theorem extended_char_zero : extendedChar χ 0 = 0 := by exact_mod_cast cyclotomic_eval_natCast χ 0

theorem extended_char_one : extendedChar χ 1 = 1 := by exact_mod_cast cyclotomic_eval_natCast χ 1

theorem cyclotomic_eval_sum {ι : Type*} (t : Finset ι) (f : ι → ℂ)
    (h : ∀ i ∈ t, f i ∈ cyclotomicIntegers p) :
    extendedChar χ (∑ i ∈ t, f i) = ∑ i ∈ t, extendedChar χ (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [extended_char_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      extended_char_add χ (h a (Finset.mem_insert_self a t))
        (sum_mem fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

end Reduce

theorem stdAddChar_one_mem_cyclotomic : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ cyclotomicIntegers p := by
  unfold cyclotomicIntegers
  exact Subring.subset_closure (Set.mem_singleton _)

theorem scaled_add_char_add (s t : ZMod p) : scaledAddChar (s + t) = scaledAddChar s * scaledAddChar t := by
  simp only [scaledAddChar, mul_add, AddChar.map_add_eq_mul]

theorem scaled_add_char_zero : scaledAddChar (0 : ZMod p) = 1 := by
  simp [scaledAddChar]

theorem scaled_add_char_mem_cyclotomic_integers (t : ZMod p) : scaledAddChar t ∈ cyclotomicIntegers p := by
  have h : scaledAddChar t = (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ ((48 : ZMod p)⁻¹ * t).val := by
    rw [scaledAddChar, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [h]
  exact pow_mem stdAddChar_one_mem_cyclotomic _

theorem scaled_phase_mul_neg (t : ZMod p) : scaledAddChar t * scaledAddChar (-t) = 1 := by
  rw [← scaled_add_char_add, add_neg_cancel, scaled_add_char_zero]

theorem sum_scaled_phase_eq_zero (hFortyEightNe : (48 : ZMod p) ≠ 0) : ∑ t : ZMod p, scaledAddChar t = 0 := by
  have hNonzero : (ZMod.stdAddChar (N := p)).mulShift (48 : ZMod p)⁻¹ ≠ 1 :=
    ZMod.isPrimitive_stdAddChar p (inv_ne_zero hFortyEightNe)
  simpa [AddChar.mulShift_apply, scaledAddChar] using AddChar.sum_eq_zero_of_ne_one hNonzero

theorem star_mem_cyclotomic_integers {z : ℂ} (hz : z ∈ cyclotomicIntegers p) :
    starRingEnd ℂ z ∈ cyclotomicIntegers p := by
  have hgen : starRingEnd ℂ (ZMod.stdAddChar (1 : ZMod p)) ∈ cyclotomicIntegers p := by
    rw [← AddChar.map_neg_eq_conj]
    have h : (ZMod.stdAddChar (-1 : ZMod p) : ℂ) =
        (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (-1 : ZMod p).val := by
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [h]
    exact pow_mem stdAddChar_one_mem_cyclotomic _
  have hCyclotomicStarStable : (cyclotomicIntegers p).map (starRingEnd ℂ) ≤ cyclotomicIntegers p := by
    unfold cyclotomicIntegers
    rw [RingHom.map_closure, Subring.closure_le]
    rintro _ ⟨y, hy, rfl⟩
    rw [Set.mem_singleton_iff.1 hy]
    exact hgen
  exact hCyclotomicStarStable ⟨z, hz, rfl⟩

theorem tensor_action_mul2 (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) (g h : SL(2, ZMod p))
    (f : (Fin 3 → ZMod p) → ℂ) : tensorAction ρ (g * h) f = tensorAction ρ g (tensorAction ρ h f) := by
  funext x
  simp only [tensorAction, map_mul, Matrix.mul_apply]
  rw [Finset.sum_congr rfl fun y _ => by rw [Finset.prod_univ_sum]]
  simp only [Fintype.piFinset_univ, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

def boundedNormTriples (n : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-6 : ℤ) 6).filter
    fun w => w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 2 * n ∧ (6 : ℤ) ∣ w 0 + w 1 + w 2

theorem vectors_of_norm_card_bounds {n : ℕ} (hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19) :
    (boundedNormTriples n).card ≤ 36 ∧ 0 < (boundedNormTriples n).card := by
  rcases hn with rfl | rfl | rfl | rfl <;> decide +kernel

theorem mem_vectors_of_norm_iff {n : ℕ} {w : Fin 3 → ℤ} : w ∈ boundedNormTriples n ↔ (∀ i, -6 ≤ w i ∧ w i ≤ 6) ∧
    w 0 * w 0 + w 1 * w 1 + w 2 * w 2 = 2 * n ∧ (6 : ℤ) ∣ w 0 + w 1 + w 2 := by
  simp [boundedNormTriples, Fintype.mem_piFinset]

theorem mem_bounded_norm_triples {n : ℕ} (hn : n ≤ 19) {w : Fin 3 → ℤ} (hw : w ⬝ᵥ w = 2 * n)
    (hSixDvd2 : (6 : ℤ) ∣ ∑ i, w i) : w ∈ boundedNormTriples n := by
  simp only [dotProduct, Fin.sum_univ_three] at hw hSixDvd2
  have hn' : (n : ℤ) ≤ 19 := by exact_mod_cast hn
  refine mem_vectors_of_norm_iff.2 ⟨fun i => ?_, hw, hSixDvd2⟩
  fin_cases i <;> simp <;> constructor <;>
    nlinarith [mul_self_nonneg (w 0), mul_self_nonneg (w 1), mul_self_nonneg (w 2)]

theorem vectors_of_norm_cast_injective (hp : 13 ≤ p) {n : ℕ} {w w' : Fin 3 → ℤ} (hw : w ∈ boundedNormTriples n)
    (hw' : w' ∈ boundedNormTriples n) (h : (fun i => (w i : ZMod p)) = fun i => (w' i : ZMod p)) : w = w' := by
  funext i
  have hi := congrFun h i
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hi
  have b := (mem_vectors_of_norm_iff.1 hw).1 i
  have b' := (mem_vectors_of_norm_iff.1 hw').1 i
  have hlt : |w' i - w i| < (p : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hi hlt
  omega

theorem theta_kernel_eq_one_or_neg_one {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsTernaryThetaKernel n κ)
    {w : Fin 3 → ℤ} (hw : w ∈ boundedNormTriples n) : κ w = 1 ∨ κ w = -1 := by
  obtain ⟨-, hsq, hSixDvd2⟩ := mem_vectors_of_norm_iff.1 hw
  have h := hκ.1 w
  have hc : (6 : ℤ) ∣ ∑ i, w i ∧ w ⬝ᵥ w ≡ 2 * n [ZMOD 48] := by
    refine ⟨by simpa [Fin.sum_univ_three] using hSixDvd2, ?_⟩
    simp only [dotProduct, Fin.sum_univ_three]
    rw [hsq]
  simp only [hc, and_self, ite_true] at h
  have h2 : (κ w - 1) * (κ w + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h1 | h1
  · left; linarith
  · right; linarith

theorem theta_sum_eq_norm_finset_sum {n : ℕ} (hn : n ≤ 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : IsTernaryThetaKernel n κ) (x : Fin 3 → ZMod p) :
    thetaShellSum n κ x = ∑ w ∈ boundedNormTriples n, if (fun i => (w i : ZMod p)) = x then κ w else 0 := by
  classical
  unfold thetaShellSum
  have hFinsumWeight : ∀ w : Fin 3 → ℤ, (∑ᶠ (_ : w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x), κ w) =
      if w ⬝ᵥ w = 2 * n ∧ (fun i => (w i : ZMod p)) = x then κ w else 0 := fun w => finsum_eq_if
  simp_rw [hFinsumWeight]
  rw [finsum_eq_sum_of_support_subset (s := boundedNormTriples n)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have hsq : w ⬝ᵥ w = 2 * n := by
      simp only [dotProduct, Fin.sum_univ_three]
      exact (mem_vectors_of_norm_iff.1 hw).2.1
    simp [hsq]
  · intro w hw
    rw [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hw
    obtain ⟨⟨hsq, -⟩, hWeightNeZero⟩ := hw
    refine mem_bounded_norm_triples hn hsq ?_
    have h := hκ.1 w
    have hNonzero : κ w ^ 2 ≠ 0 := pow_ne_zero 2 hWeightNeZero
    rw [h] at hNonzero
    by_contra hSixDvd2
    exact hNonzero (ite_eq_right_iff.2 fun hc => absurd hc.1 hSixDvd2)

section Cube

variable {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ}

theorem tensor_action_on_norm_shell (hρ : IsWeilRepresentation ρ) {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0)
    (V : Finset (Fin 3 → ZMod p)) (ν : ZMod p) (φ : (Fin 3 → ZMod p) → ℂ) (hφ : ∀ y ∉ V, φ y = 0)
    (hV : ∀ y ∈ V, y ⬝ᵥ y = ν) (x : Fin 3 → ZMod p) :
    tensorAction ρ g φ x = ∑ y ∈ V, (ρ g 0 0 ^ 3 * scaledAddChar (g 1 1 * ν / g 1 0) * φ y) *
      scaledAddChar ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := by
  obtain ⟨C, hC⟩ := hρ.2.2.1 g hg
  have hTopLeftVal : ρ g 0 0 = C := by rw [hC]; simp [scaled_add_char_zero]
  unfold tensorAction
  rw [← Finset.sum_subset (Finset.subset_univ V) fun y _ hy => by rw [hφ y hy, mul_zero]]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [hTopLeftVal]
  simp only [hC, Fin.prod_univ_three]
  have key : scaledAddChar ((g 0 0 * x 0 ^ 2 - 2 * x 0 * y 0 + g 1 1 * y 0 ^ 2) / g 1 0) *
      scaledAddChar ((g 0 0 * x 1 ^ 2 - 2 * x 1 * y 1 + g 1 1 * y 1 ^ 2) / g 1 0) *
      scaledAddChar ((g 0 0 * x 2 ^ 2 - 2 * x 2 * y 2 + g 1 1 * y 2 ^ 2) / g 1 0) =
      scaledAddChar (g 1 1 * ν / g 1 0) * scaledAddChar ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := by
    rw [← scaled_add_char_add, ← scaled_add_char_add, ← scaled_add_char_add]
    congr 1
    rw [← hV y hy]
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  linear_combination (C ^ 3 * φ y) * key

theorem tensor_action_zero_of_triangular (hρ : IsWeilRepresentation ρ) {g : SL(2, ZMod p)} (hg : g 1 0 = 0)
    (φ : (Fin 3 → ZMod p) → ℂ) (x : Fin 3 → ZMod p) (hx : φ (fun i => g 0 0 * x i) = 0) :
    tensorAction ρ g φ x = 0 := by
  classical
  obtain ⟨C, -, hC⟩ := hρ.2.2.2 g hg
  unfold tensorAction
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases hy : y = fun i => g 0 0 * x i
  · rw [hy, hx, mul_zero]
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ g 0 0 * x i := by
      by_contra h
      push Not at h
      exact hy (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [hC]; exact ite_eq_right_iff.2 fun h => absurd h hi), zero_mul]

theorem weil_entry_norm_sq_mul_prime (hρ : IsWeilRepresentation ρ) {g : SL(2, ZMod p)} (hg : g 1 0 ≠ 0) :
    (p : ℂ) * (ρ g 0 0 * starRingEnd ℂ (ρ g 0 0)) = 1 := by
  obtain ⟨C, hC⟩ := hρ.2.2.1 g hg
  have hTopLeftVal : ρ g 0 0 = C := by rw [hC]; simp [scaled_add_char_zero]
  have h1 := congrFun (congrFun (hρ.1 g) 0) 0
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have hRowProdConstant : ∀ y, ρ g 0 y * (ρ g)ᴴ y 0 = C * starRingEnd ℂ C := fun y => by
    rw [Matrix.conjTranspose_apply, hC]
    simp only [star_mul', RCLike.star_def]
    have hw : ∀ t : ZMod p, scaledAddChar t * starRingEnd ℂ (scaledAddChar t) = 1 := fun t => by
      rw [scaledAddChar, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, add_neg_cancel,
        AddChar.map_zero_eq_one]
    linear_combination (C * starRingEnd ℂ C) *
      hw ((g 0 0 * 0 ^ 2 - 2 * 0 * y + g 1 1 * y ^ 2) / g 1 0)
  simp only [hRowProdConstant, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h1
  rw [hTopLeftVal]
  exact h1

end Cube

theorem natCast_ne_zero_of_pos_lt {m : ℕ} (h0 : 0 < m) (hm : m < p) : (m : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => absurd (Nat.le_of_dvd h0 h) (by omega)

theorem exists_nontriangular_normalizer (hp : 5 ≤ p) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hTraceZero17 : J.trace = 0) (hJBottomLeftNe : J 1 0 ≠ 0) : ∃ g ∈ cartanNormalizer J, g 1 0 ≠ 0 := by
  classical
  have hTraceRel4 : J 1 1 = -J 0 0 := by
    rw [Matrix.trace_fin_two] at hTraceZero17
    linear_combination hTraceZero17
  set d : ZMod p := -J 0 0 ^ 2 - J 0 1 * J 1 0 with hd
  have h2 : (2 : ZMod p) ≠ 0 := by
    exact_mod_cast natCast_ne_zero_of_pos_lt (p := p) (m := 2) (by omega) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast natCast_ne_zero_of_pos_lt (p := p) (m := 3) (by omega) (by omega)
  obtain ⟨a, ha, hN⟩ : ∃ a : ZMod p, a ≠ 0 ∧ a ^ 2 + d ≠ 0 := by
    by_cases h1 : (1 : ZMod p) + d = 0
    · refine ⟨2, h2, fun h => h3 ?_⟩
      linear_combination h - h1
    · exact ⟨1, one_ne_zero, by simpa using h1⟩
  set N := a ^ 2 + d
  let M : Matrix (Fin 2) (Fin 2) (ZMod p) :=
    !![N⁻¹ * (a ^ 2 - d + 2 * a * J 0 0), N⁻¹ * (2 * a * J 0 1);
      N⁻¹ * (2 * a * J 1 0), N⁻¹ * (a ^ 2 - d - 2 * a * J 0 0)]
  have hM : M.det = 1 := by
    rw [Matrix.det_fin_two_of]
    field_simp
    rw [hd]
    ring
  refine ⟨⟨M, hM⟩, ?_, ?_⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Or.inl ?_⟩
    change M * J = J * M
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two, hTraceRel4] <;> ring
  · change N⁻¹ * (2 * a * J 1 0) ≠ 0
    exact mul_ne_zero (inv_ne_zero hN) (mul_ne_zero (mul_ne_zero h2 ha) hJBottomLeftNe)

theorem trace_det_of_opposite_eigenvalues {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : Fin 2 → ZMod p}
    {c : ZMod p} (hp : p ≠ 2) (hc : c ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (haJ : a ᵥ* J = c • a)
    (hbEigen : b ᵥ* J = -c • b) : J.trace = 0 ∧ J.det = -c ^ 2 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  have e1 := congrFun haJ 0
  have e2 := congrFun haJ 1
  have hFirstCoordEq := congrFun hbEigen 0
  have hSecondCoordEq := congrFun hbEigen 1
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul] at e1 e2 hFirstCoordEq hSecondCoordEq
  have hDetMulJTopLeft : (a 0 * b 1 - a 1 * b 0) * J 0 0 = c * (a 0 * b 1 + a 1 * b 0) := by
    linear_combination b 1 * e1 - a 1 * hFirstCoordEq
  have hTraceRel4 : (a 0 * b 1 - a 1 * b 0) * J 1 1 = -c * (a 1 * b 0 + a 0 * b 1) := by
    linear_combination -b 0 * e2 + a 0 * hSecondCoordEq
  have hEntryTopRight : (a 0 * b 1 - a 1 * b 0) * J 0 1 = 2 * c * a 1 * b 1 := by
    linear_combination b 1 * e2 - a 1 * hSecondCoordEq
  have hJBottomLeftNe : (a 0 * b 1 - a 1 * b 0) * J 1 0 = -2 * c * a 0 * b 0 := by
    linear_combination -b 0 * e1 + a 0 * hFirstCoordEq
  have hd : a 0 * b 1 - a 1 * b 0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hDetMulJTopLeft hEntryTopRight hJBottomLeftNe
    have s1 : a 0 * b 1 + a 1 * b 0 = 0 := (mul_eq_zero.mp hDetMulJTopLeft.symm).resolve_left hc
    have hAZeroBOneZero : a 0 * b 1 = 0 := by
      have h' : 2 * (a 0 * b 1) = 0 := by linear_combination s1 + h0
      exact (mul_eq_zero.mp h').resolve_left h2
    have hAOneBZeroZero : a 1 * b 0 = 0 := by linear_combination s1 - hAZeroBOneZero
    have hAOneBOneZero : a 1 * b 1 = 0 := by
      have h' : (2 * c) * (a 1 * b 1) = 0 := by linear_combination -hEntryTopRight
      exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero h2 hc)
    have hAZeroBZeroZero : a 0 * b 0 = 0 := by
      have h' : (2 * c) * (a 0 * b 0) = 0 := by linear_combination hJBottomLeftNe
      exact (mul_eq_zero.mp h').resolve_left (mul_ne_zero h2 hc)
    apply hb
    by_cases ha0 : a 0 = 0
    · have haNe5 : a 1 ≠ 0 := by
        intro haNe5
        apply ha
        ext i
        fin_cases i <;> simp [ha0, haNe5]
      ext i
      fin_cases i
      · simpa using (mul_eq_zero.mp hAOneBZeroZero).resolve_left haNe5
      · simpa using (mul_eq_zero.mp hAOneBOneZero).resolve_left haNe5
    · ext i
      fin_cases i
      · simpa using (mul_eq_zero.mp hAZeroBZeroZero).resolve_left ha0
      · simpa using (mul_eq_zero.mp hAZeroBOneZero).resolve_left ha0
  constructor
  · rw [trace_fin_two]
    refine mul_left_cancel₀ hd ?_
    linear_combination hDetMulJTopLeft + hTraceRel4
  · rw [det_fin_two]
    refine mul_left_cancel₀ (pow_ne_zero 2 hd) ?_
    linear_combination ((a 0 * b 1 - a 1 * b 0) * J 1 1) * hDetMulJTopLeft +
      (c * (a 0 * b 1 + a 1 * b 0)) * hTraceRel4 - ((a 0 * b 1 - a 1 * b 0) * J 1 0) * hEntryTopRight -
      (2 * c * a 1 * b 1) * hJBottomLeftNe

theorem normalizer_triangular_card_le_four {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (hJBottomLeftNe : J 1 0 ≠ 0)
    {R : Finset SL(2, ZMod p)} (hR : R ⊆ cartanNormalizer J) :
    (R.filter fun g => g 1 0 = 0).card ≤ 4 := by
  have key : ∀ g ∈ R.filter (fun g : SL(2, ZMod p) => g 1 0 = 0), g 1 0 = 0 ∧
      g 0 0 ^ 4 = 1 ∧ g 0 0 * g 1 1 = 1 ∧
      g 0 1 * J 1 0 = (g 0 0 ^ 2 - 1) * g 0 0 * J 0 0 := by
    intro g hg
    rw [Finset.mem_filter] at hg
    obtain ⟨hGMem, hg10⟩ := hg
    have hN := hR hGMem
    simp only [cartanNormalizer, Finset.mem_filter, Finset.mem_univ, true_and] at hN
    have hDetGEqOne : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      have h' := g.2
      rwa [det_fin_two] at h'
    rw [hg10, mul_zero, sub_zero] at hDetGEqOne
    rcases hN with h | h
    · have hEntryTopLeft3 := congrFun (congrFun h 0) 0
      have hEntryBottomLeft3 := congrFun (congrFun h 1) 0
      simp only [mul_apply, Fin.sum_univ_two] at hEntryTopLeft3 hEntryBottomLeft3
      have hDiagEq7 : g 1 1 = g 0 0 :=
        mul_right_cancel₀ hJBottomLeftNe (by linear_combination hEntryBottomLeft3 - J 0 0 * hg10 + J 1 1 * hg10)
      have hTopRightMulJZero : g 0 1 * J 1 0 = 0 := by linear_combination hEntryTopLeft3 + J 0 1 * hg10
      have sq : g 0 0 ^ 2 = 1 := by linear_combination hDetGEqOne - g 0 0 * hDiagEq7
      refine ⟨hg10, ?_, hDetGEqOne, ?_⟩
      · linear_combination (g 0 0 ^ 2 + 1) * sq
      · rw [hTopRightMulJZero, sq]; ring
    · have hEntryTopLeft3 := congrFun (congrFun h 0) 0
      have hEntryBottomLeft3 := congrFun (congrFun h 1) 0
      simp only [mul_apply, Fin.sum_univ_two, Matrix.neg_apply] at hEntryTopLeft3 hEntryBottomLeft3
      have hDiagEq7 : g 1 1 = -g 0 0 :=
        mul_right_cancel₀ hJBottomLeftNe (by linear_combination hEntryBottomLeft3 - J 0 0 * hg10 - J 1 1 * hg10)
      have sq : g 0 0 ^ 2 = -1 := by
        linear_combination -hDetGEqOne + g 0 0 * hDiagEq7
      refine ⟨hg10, ?_, hDetGEqOne, ?_⟩
      · linear_combination (g 0 0 ^ 2 - 1) * sq
      · linear_combination hEntryTopLeft3 - J 0 1 * hg10 - (g 0 0 * J 0 0) * sq
  calc (R.filter fun g => g 1 0 = 0).card
      ≤ (Polynomial.nthRoots 4 (1 : ZMod p)).toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun g => g 0 0) ?_ ?_
        · intro g hg
          simp only [Finset.mem_coe, Multiset.mem_toFinset]
          rw [Polynomial.mem_nthRoots (by norm_num)]
          exact (key g hg).2.1
        · intro g hg h hh e
          obtain ⟨hGFirst, -, hGThird, hGFourth⟩ := key g hg
          obtain ⟨hHFirst, -, hd, hEntryTopRight⟩ := key h hh
          simp only at e
          have hg0 : g 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hGThird
          have hEntryZeroOne : g 0 1 = h 0 1 := mul_right_cancel₀ hJBottomLeftNe (by rw [hGFourth, hEntryTopRight, e])
          have triple_T_pow_le_two_pow_l_succ : g 1 1 = h 1 1 := mul_left_cancel₀ hg0 (by rw [hGThird, e, hd])
          apply Subtype.ext
          rw [eta_fin_two g.1, eta_fin_two h.1]
          rw [e, hEntryZeroOne, triple_T_pow_le_two_pow_l_succ, hGFirst, hHFirst]
    _ ≤ 4 := (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots 4 1)

theorem conj_mem_cartan_normalizer (δ : SL(2, ZMod p)) {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {g : SL(2, ZMod p)} (hg : g ∈ cartanNormalizer J) :
    δ⁻¹ * g * δ ∈ cartanNormalizer ((δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1) := by
  have hδ : δ.1 * (δ⁻¹ : SL(2, ZMod p)).1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  unfold cartanNormalizer at hg ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  have e1 : (δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * (g.1 * J) * δ.1 := by
    rw [show (δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * g.1 * (δ.1 * (δ⁻¹ : SL(2, ZMod p)).1) * J * δ.1 by
        simp only [Matrix.mul_assoc], hδ, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  have e2 : (δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * (J * g.1) * δ.1 := by
    rw [show (δ⁻¹ : SL(2, ZMod p)).1 * J * δ.1 * ((δ⁻¹ : SL(2, ZMod p)).1 * g.1 * δ.1) =
      (δ⁻¹ : SL(2, ZMod p)).1 * J * (δ.1 * (δ⁻¹ : SL(2, ZMod p)).1) * g.1 * δ.1 by
        simp only [Matrix.mul_assoc], hδ, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [e1, e2]
  rcases hg with h | h
  · exact Or.inl (by rw [h])
  · exact Or.inr (by rw [h, Matrix.mul_neg, Matrix.neg_mul])

theorem tensor_action_sum (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (h : SL(2, ZMod p)) {ι : Type*} (t : Finset ι) (f : ι → (Fin 3 → ZMod p) → ℂ)
    (x : Fin 3 → ZMod p) :
    tensorAction ρ h (fun y => ∑ i ∈ t, f i y) x = ∑ i ∈ t, tensorAction ρ h (f i) x := by
  unfold tensorAction
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

end ArithmeticResults.TernaryThetaWeilTheory
