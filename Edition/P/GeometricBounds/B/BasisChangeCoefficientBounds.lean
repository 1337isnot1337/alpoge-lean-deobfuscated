/- Reading edition
Expresses generators after a basis change through an adjugate of the gap minor matrix and
a recursion, then propagates seminorm growth bounds to all low generators and to the
binary input value.
-/

import P.GeometricBounds.C.CellDecompositionStepInterfaces

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator

open LaurentFiltrations
open HahnSeries (single)

section Exponential

private theorem sq_le_ex3 (y : ℕ) : (y + 2) ^ 2 ≤ ex y :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem eight_mul_le_ex (y : ℕ) : 8 * y ≤ ex y := by
  have := sq_le_ex3 y
  zify at this ⊢
  nlinarith [sq_nonneg ((y : ℤ) - 2)]

private theorem ex_monotone4 : Monotone ex := fun x y h =>
  (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

private theorem iterate_ex_mono2 (s : ℕ) {m n : ℕ} (h : m ≤ n) : ex^[m] s ≤ ex^[n] s := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [Function.iterate_succ_apply']
    have := eight_mul_le_ex (ex^[n] s)
    omega

end Exponential

variable {R : Type} [CommRing R] {g : ℕ}

section GapSets

private def IsTailZero (N : ℕ) (y : R⸨X⸩) : Prop := ∀ k : ℕ, N ≤ k → y.coeff (-(k : ℤ)) = 0

private theorem IsTailZero.coeff_eq_zero_of_lt2 {N : ℕ} {y : R⸨X⸩} (h : IsTailZero N y) (m : ℤ)
    (hm : m + N < 1) : y.coeff m = 0 := by
  have := h (-m).toNat (by omega)
  rwa [show (-(((-m).toNat : ℕ) : ℤ)) = m by omega] at this

private theorem isTailZero_map {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsLeadingScaledAuto μ Φ) {N : ℕ}
    {y : R⸨X⸩} (hy : IsTailZero N y) : IsTailZero N (Φ y) := fun k hk =>
  (hΦ (1 - N) y fun m hm => hy.coeff_eq_zero_of_lt2 m (by omega)).1 _ (by omega)

private theorem count_nonGaps_eq {G : Finset ℕ} (hG : IsGapSet g G) :
    Nat.count (· ∉ G) (2 * g) = g := by
  rw [Nat.count_eq_card_filter_range]
  have hsub : (Finset.range (2 * g)).filter (· ∈ G) = G := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
    exact fun hi => (hG.2 i hi).2
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * g)) (· ∈ G)
  rw [hsub, Finset.card_range, hG.1] at h
  omega

private theorem nth_nonGap_not_mem (G : Finset ℕ) (n : ℕ) : Nat.nth (· ∉ G) n ∉ G :=
  Nat.nth_mem_of_infinite G.finite_toSet.infinite_compl n

private theorem nth_nonGap_lt {G : Finset ℕ} (hG : IsGapSet g G) (a : Fin g) :
    Nat.nth (· ∉ G) a < 2 * g :=
  Nat.nth_lt_of_lt_count (by rw [count_nonGaps_eq hG]; exact a.2)

private theorem nth_nonGap_inj (G : Finset ℕ) {a b : Fin g} :
    Nat.nth (· ∉ G) a = Nat.nth (· ∉ G) b ↔ a = b :=
  (Nat.nth_injective G.finite_toSet.infinite_compl).eq_iff.trans Fin.val_inj

private theorem exists_nth_nonGap_eq {G : Finset ℕ} (hG : IsGapSet g G) {k : ℕ} (hk : k ∉ G)
    (hkLt7 : k < 2 * g) : ∃ a : Fin g, Nat.nth (· ∉ G) a = k :=
  ⟨⟨Nat.count (· ∉ G) k, count_nonGaps_eq hG ▸ Nat.count_strict_mono hk hkLt7⟩, Nat.nth_count hk⟩

private theorem isGapSet_of_standard {C : SaturatedFiltration R g} (hC : C.IsStandard) : IsGapSet g C.order_nonpos_and_gap_encard_eq :=
  ⟨hC.card, hC.range⟩

private theorem f_mem_ring2 (C : SaturatedFiltration R g) (l : ℕ) : C.f l ∈ C.ring :=
  Algebra.subset_adjoin (Set.mem_range_self l)

private theorem isTailZero_generator {C : SaturatedFiltration R g} (hC : C.IsStandard) {j N : ℕ} (hj : j ∉ C.order_nonpos_and_gap_encard_eq)
    (hjLtN : j < N) (hN : 2 * g ≤ N) : IsTailZero N (C.f j) := by
  intro k hk
  have hk' : k ∉ C.order_nonpos_and_gap_encard_eq := fun h => by have := (hC.range k h).2; omega
  have hjk : k ≠ j := by omega
  simp [hC.coeffSingle j hj k hk', hjk]

private theorem eq_zero_of_coeff_eq_zero {C : SaturatedFiltration R g} (hB : BasisReduction) (hC : C.IsStandard) {y : R⸨X⸩}
    (hy : y ∈ C.ring) (h : ∀ k ∉ C.order_nonpos_and_gap_encard_eq, y.coeff (-(k : ℤ)) = 0) : y = 0 := by
  rw [((hB R g C hC).1 y).1 hy]
  have : (fun l : ℕ => y.coeff (-(l : ℤ)) • C.f l) = fun _ => 0 := by
    funext l
    by_cases hl : l ∈ C.order_nonpos_and_gap_encard_eq
    · rw [hC.zero l hl, smul_zero]
    · rw [h l hl, zero_smul]
  rw [this, finsum_zero]

private theorem generator_coeff_nonGap {C : SaturatedFiltration R g} (hC : C.IsStandard) (l : ℕ) {k : ℕ} (hk : k ∉ C.order_nonpos_and_gap_encard_eq) :
    (C.f l).coeff (-(k : ℤ)) = if k = l then 1 else 0 := by
  by_cases hl : l ∈ C.order_nonpos_and_gap_encard_eq
  · rw [hC.zero l hl, HahnSeries.coeff_zero]
    split_ifs with h
    · subst h
      exact absurd hl hk
    · rfl
  · exact hC.coeffSingle l hl k hk

end GapSets

section FieldScaling

private theorem mul_coeff_eq_zero_of_lt {x y : R⸨X⸩} {a b : ℤ} (hx : ∀ n < a, x.coeff n = 0)
    (hy : ∀ n < b, y.coeff n = 0) : ∀ n < a + b, (x * y).coeff n = 0 := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun idxPair hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : idxPair.1 < a
  · rw [hx _ h, zero_mul]
  · rw [hy _ (by omega), mul_zero]

private theorem derivative_coeff_eq_zero_of_lt {y : R⸨X⸩} {a : ℤ} (hy : ∀ n < a, y.coeff n = 0) :
    ∀ n < a - 1, (LaurentSeries.derivative R y).coeff n = 0 := by
  intro n hn
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, hy _ (by push_cast; omega), smul_zero]

end FieldScaling

section Identities

variable {C C' : SaturatedFiltration R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}

private def gapMinorMatrix (C : SaturatedFiltration R g) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (S : Finset ℕ) : Matrix (Fin g) (Fin g) R :=
  Matrix.of fun a b : Fin g => (Φ (C.f (Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a))).coeff (-(Nat.nth (· ∉ S) b : ℤ))

private theorem map_generator_mem {μ : Rˣ} (hiso : C.EquivariantBasisChanges C' μ Φ) (l : ℕ) : Φ (C.f l) ∈ C'.ring := by
  rw [← hiso.2]
  exact Subalgebra.mem_map.2 ⟨_, f_mem_ring2 C l, rfl⟩

private theorem nonGap_generator_eq_adjugate_sum (hB : BasisReduction) (hC : C.IsStandard) (hC' : C'.IsStandard) (hiso : C.EquivariantBasisChanges C' 1 Φ)
    {t : R} (ht : C.gapMinorDet Φ C'.order_nonpos_and_gap_encard_eq * t = 1) (b : Fin g) :
    C'.f (Nat.nth (· ∉ C'.order_nonpos_and_gap_encard_eq) b) = ∑ a : Fin g,
      (t * (gapMinorMatrix C Φ C'.order_nonpos_and_gap_encard_eq).adjugate b a) • Φ (C.f (Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a)) := by
  rw [← sub_eq_zero]
  refine eq_zero_of_coeff_eq_zero hB hC' (sub_mem (f_mem_ring2 C' _) (sum_mem fun a _ =>
    Genus2.smul_mem_laurent_subalgebra _ _ (map_generator_mem hiso _))) fun k hk => ?_
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul]
  by_cases hkLt7 : k < 2 * g
  · obtain ⟨b', rfl⟩ := exists_nth_nonGap_eq (isGapSet_of_standard hC') hk hkLt7
    have hM : ∑ a : Fin g, t * (gapMinorMatrix C Φ C'.order_nonpos_and_gap_encard_eq).adjugate b a *
        (Φ (C.f (Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a))).coeff (-(Nat.nth (· ∉ C'.order_nonpos_and_gap_encard_eq) b' : ℤ)) =
        t * ((gapMinorMatrix C Φ C'.order_nonpos_and_gap_encard_eq).adjugate * gapMinorMatrix C Φ C'.order_nonpos_and_gap_encard_eq) b b' := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      simp only [gapMinorMatrix, Matrix.of_apply, mul_assoc]
    rw [hM, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ← mul_assoc,
      mul_comm t, show (gapMinorMatrix C Φ C'.order_nonpos_and_gap_encard_eq).det = C.gapMinorDet Φ C'.order_nonpos_and_gap_encard_eq from rfl, ht, one_mul,
      generator_coeff_nonGap hC' _ (nth_nonGap_not_mem _ _), sub_eq_zero]
    exact if_congr ((nth_nonGap_inj _).trans eq_comm) rfl rfl
  · rw [not_lt] at hkLt7
    rw [isTailZero_generator hC' (nth_nonGap_not_mem _ _) (nth_nonGap_lt (isGapSet_of_standard hC') b) le_rfl k hkLt7,
      Finset.sum_eq_zero, sub_zero]
    intro a _
    rw [isTailZero_map hiso.1 (isTailZero_generator hC (nth_nonGap_not_mem _ _)
      (nth_nonGap_lt (isGapSet_of_standard hC) a) le_rfl) k hkLt7, mul_zero]

private theorem generator_recursion_after_basis_change (hB : BasisReduction) (hC : C.IsStandard) (hC' : C'.IsStandard) (hiso : C.EquivariantBasisChanges C' 1 Φ)
    {j : ℕ} (hj : 2 * g ≤ j) :
    C'.f j = Φ (C.f j) - ∑ l ∈ Finset.range j, (Φ (C.f j)).coeff (-(l : ℤ)) • C'.f l := by
  have hjNotMem : j ∉ C.order_nonpos_and_gap_encard_eq := fun h => by have := (hC.range j h).2; omega
  have hjNotCorner : j ∉ C'.order_nonpos_and_gap_encard_eq := fun h => by have := (hC'.range j h).2; omega
  have hGrid := isTailZero_generator hC hjNotMem (Nat.lt_succ_self j) (by omega)
  have hlead : (Φ (C.f j)).coeff (-(j : ℤ)) = 1 := by
    rw [(hiso.1 (-(j : ℤ)) (C.f j) fun m hm => hGrid.coeff_eq_zero_of_lt2 m (by push_cast; omega)).2,
      generator_coeff_nonGap hC j hjNotMem]
    simp
  rw [← sub_eq_zero]
  refine eq_zero_of_coeff_eq_zero hB hC' (sub_mem (f_mem_ring2 C' _) (sub_mem (map_generator_mem hiso _)
    (sum_mem fun l _ => Genus2.smul_mem_laurent_subalgebra _ _ (f_mem_ring2 C' _)))) fun k hk => ?_
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_sub, HahnSeries.coeff_sum]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, generator_coeff_nonGap hC' _ hk, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  rcases lt_trichotomy k j with h | rfl | h
  · simp [h, h.ne]
  · simp [hlead]
  · simp [h.ne', show ¬k < j by omega, isTailZero_map hiso.1 hGrid k h]

end Identities

section Bounds

variable {ν : RingSeminorm R} {C C' : SaturatedFiltration R g} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} {s : ℕ} {t : R}

private theorem hasBoundedCoeffs_zero (ν : RingSeminorm R) (s : ℕ) : HasBoundedCoeffs ν s 0 :=
  ⟨fun _ _ => HahnSeries.coeff_zero, fun w => by rw [HahnSeries.coeff_zero, map_zero]; positivity⟩

private theorem le_two_pow_of_le2 {n m : ℕ} (h : n ≤ m) : n ≤ 2 ^ m :=
  h.trans (Nat.lt_two_pow_self).le

private theorem nonGap_generator_bound (hB : BasisReduction) (hL : SeminormBoundRules) (hNuOne4 : ν 1 ≤ 1) (hs : 4 * g + 2 ≤ s)
    (hC : C.IsStandard) (hC' : C'.IsStandard) (hiso : C.EquivariantBasisChanges C' 1 Φ) (ht : C.gapMinorDet Φ C'.order_nonpos_and_gap_encard_eq * t = 1)
    (hNuLe13 : ν t ≤ 2 ^ s) (hΦ : ∀ j ≤ 4 * g + 1, HasBoundedCoeffs ν s (Φ (C.f j))) (b : Fin g) :
    HasBoundedCoeffs ν (ex^[3] s) (C'.f (Nat.nth (· ∉ C'.order_nonpos_and_gap_encard_eq) b)) := by
  obtain ⟨-, hy, hsum, -, hLinearAdj⟩ := hL R ν hNuOne4
  set σ := 2 * ex (ex s) with hσ
  have hs1 : s ≤ ex s := by have := eight_mul_le_ex s; omega
  have hExMono : ex s ≤ ex (ex s) := by have := eight_mul_le_ex (ex s); omega
  have hLinear : ∀ a : Fin g, HasBoundedCoeffs ν s (Φ (C.f (Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a))) := fun a =>
    hΦ _ (by have := nth_nonGap_lt (isGapSet_of_standard hC) a; omega)
  have hM : ∀ a b', ν (gapMinorMatrix C Φ C'.order_nonpos_and_gap_encard_eq a b') ≤ 2 ^ ex s := fun a b' =>
    (hy s _ (hLinear a)).2.2.2.2.2 _ (by omega)
  have hadj := (hLinearAdj (Fin g) (gapMinorMatrix C Φ C'.order_nonpos_and_gap_encard_eq) (ex s) (by simp; omega) hM).2
  have hAdjBound : ∀ a, ν (t * (gapMinorMatrix C Φ C'.order_nonpos_and_gap_encard_eq).adjugate b a) ≤ 2 ^ σ := fun a => by
    calc ν (t * _) ≤ ν t * ν _ := map_mul_le_mul ν _ _
      _ ≤ 2 ^ s * 2 ^ ex (ex s) := mul_le_mul hNuLe13 (hadj b a) (apply_nonneg ν _) (by positivity)
      _ = 2 ^ (s + ex (ex s)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ σ := pow_le_pow_right₀ one_le_two (by omega)
  rw [nonGap_generator_eq_adjugate_sum hB hC hC' hiso ht b]
  have h4 := hsum (Fin g) Finset.univ _ (2 * σ)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact le_two_pow_of_le2 (by omega)) fun a _ =>
    (hy σ _ ((hy s _ (hLinear a)).1 σ (by omega))).2.2.2.1 _ (hAdjBound a)
  refine (hy _ _ h4).1 _ ?_
  show 2 * (2 * σ) ≤ ex (ex (ex s))
  have := eight_mul_le_ex (ex (ex s))
  omega

private theorem generator_bounds_upto (hB : BasisReduction) (hL : SeminormBoundRules) (hNuOne4 : ν 1 ≤ 1) (hs : 4 * g + 2 ≤ s)
    (hC : C.IsStandard) (hC' : C'.IsStandard) (hiso : C.EquivariantBasisChanges C' 1 Φ) (ht : C.gapMinorDet Φ C'.order_nonpos_and_gap_encard_eq * t = 1)
    (hNuLe13 : ν t ≤ 2 ^ s) (hΦ : ∀ j ≤ 4 * g + 1, HasBoundedCoeffs ν s (Φ (C.f j))) :
    ∀ j ≤ 4 * g + 1, HasBoundedCoeffs ν (ex^[j + 3] s) (C'.f j) := by
  obtain ⟨-, hy, hsum, -, -⟩ := hL R ν hNuOne4
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro hj
  by_cases hjCorner : j ∈ C'.order_nonpos_and_gap_encard_eq
  · rw [hC'.zero j hjCorner]
    exact hasBoundedCoeffs_zero ν _
  by_cases hj2 : j < 2 * g
  · obtain ⟨b, rfl⟩ := exists_nth_nonGap_eq (isGapSet_of_standard hC') hjCorner hj2
    exact (hy _ _ (nonGap_generator_bound hB hL hNuOne4 hs hC hC' hiso ht hNuLe13 hΦ b)).1 _
      (iterate_ex_mono2 s (by omega))
  rw [not_lt] at hj2
  set σ := ex^[j + 2] s with hσ
  have hsLe : s ≤ σ := iterate_ex_mono2 s (m := 0) (by omega)
  have hExLeSigma : ex s ≤ σ := iterate_ex_mono2 s (m := 1) (by omega)
  have hTermLinear : ∀ l ∈ Finset.range j, HasBoundedCoeffs ν (2 * σ) ((Φ (C.f j)).coeff (-(l : ℤ)) • C'.f l) := by
    intro l hl
    rw [Finset.mem_range] at hl
    exact (hy σ _ ((hy _ _ (ih l hl (by omega))).1 σ (iterate_ex_mono2 s (by omega)))).2.2.2.1 _
      (((hy s _ (hΦ j hj)).2.2.2.2.2 _ (by omega)).trans (pow_le_pow_right₀ one_le_two hExLeSigma))
  have hSumLinear := hsum ℕ (Finset.range j) _ (2 * σ)
    (by rw [Finset.card_range]; exact le_two_pow_of_le2 (by omega)) hTermLinear
  have hPhiLinear : HasBoundedCoeffs ν (2 * (2 * σ)) (Φ (C.f j)) := (hy s _ (hΦ j hj)).1 _ (by omega)
  have htwo := hsum (Fin 2) Finset.univ ![Φ (C.f j), -∑ l ∈ Finset.range j,
    (Φ (C.f j)).coeff (-(l : ℤ)) • C'.f l] (2 * (2 * σ))
    (by rw [Finset.card_univ, Fintype.card_fin]; exact le_two_pow_of_le2 (by omega)) fun i _ => by
      fin_cases i
      · simpa using hPhiLinear
      · simpa using (hy _ _ hSumLinear).2.1
  rw [Fin.sum_univ_two] at htwo
  rw [generator_recursion_after_basis_change hB hC hC' hiso hj2, sub_eq_add_neg]
  refine (hy _ _ (by simpa using htwo)).1 _ ?_
  rw [show j + 3 = (j + 2) + 1 from rfl, Function.iterate_succ_apply', ← hσ]
  have := eight_mul_le_ex σ
  omega

private theorem binary_input_seminorm_le (hL : SeminormBoundRules) (hNuOne4 : ν 1 ≤ 1) (hC' : C'.IsStandard) {L : ℕ} (hLLarge3 : 4 * g + 2 ≤ L)
    (hf : ∀ j ≤ 4 * g + 1, HasBoundedCoeffs ν L (C'.f j)) : ν C'.base_scale_input ≤ 2 ^ ex (3 * ex (4 * L + 3)) := by
  obtain ⟨hRLe, hy, -, -, hLinearAdj⟩ := hL R ν hNuOne4
  set E := ex (4 * L + 3) with hE
  have hLLe : L ≤ ex L := by have := eight_mul_le_ex L; omega
  have hLE : ex L ≤ E := ex_monotone4 (by omega)
  unfold SaturatedFiltration.base_scale_input
  refine (hLinearAdj _ _ (3 * E) ((Fintype.card_subtype_le _).trans (by simp; omega)) ?_).1
  intro h h'
  rw [Matrix.of_apply]
  have hg : 2 * g ≠ 0 := fun h0 => by have := h.1.2; omega
  have htop : C'.top < 2 * g :=
    (Finset.sup_lt_iff (by rw [Nat.bot_eq_zero]; omega)).2 fun i hi => (hC'.range i hi).2
  have hTopLt : C'.top + 2 * g - (h.1 : ℕ) < 4 * g := by omega
  set m := C'.top + 2 * g - (h.1 : ℕ) with hm
  set y := single (2 * g + 1 : ℤ) (1 : R) * C'.f (h'.1 : ℕ) * LaurentSeries.derivative R (C'.f m) with hyDef2
  have hyLinear : HasBoundedCoeffs ν (4 * L + 3) y := by
    have h1 := hRLe L (2 * g + 1) 1 (by omega) (hNuOne4.trans (one_le_pow₀ one_le_two))
    have h2 := (hy _ _ h1).2.2.2.2.1 _ (hf (h'.1 : ℕ) (by omega))
    have h3 := (hy _ _ h2).2.2.2.2.1 _ ((hy _ _ (hf m (by omega))).2.2.1)
    exact (hy _ _ h3).1 _ (by omega)
  have hCoeffZero : ∀ l : ℕ, 4 * g ≤ l → y.coeff (-(l : ℤ)) = 0 := by
    intro l hl
    have hA : ∀ n < (2 * g + 1 : ℤ), (single (2 * g + 1 : ℤ) (1 : R)).coeff n = 0 := fun n hn => by
      rw [HahnSeries.coeff_single_of_ne (by omega)]
    have hB : ∀ n < (1 - 2 * g : ℤ), (C'.f (h'.1 : ℕ)).coeff n = 0 := fun n hn =>
      (isTailZero_generator hC' h'.2 h'.1.2 le_rfl).coeff_eq_zero_of_lt2 n (by omega)
    have hD : ∀ n < (1 - 4 * g : ℤ), (C'.f m).coeff n = 0 := by
      by_cases hmCorner : m ∈ C'.order_nonpos_and_gap_encard_eq
      · intro n _
        rw [hC'.zero m hmCorner, HahnSeries.coeff_zero]
      · exact fun n hn => (isTailZero_generator hC' hmCorner hTopLt (by omega)).coeff_eq_zero_of_lt2 n (by push_cast; omega)
    exact mul_coeff_eq_zero_of_lt (mul_coeff_eq_zero_of_lt hA hB) (derivative_coeff_eq_zero_of_lt hD) _ (by omega)
  have hSlotEq : C'.partner_orientation_spec C'.top y = y.coeff (-(C'.top : ℤ)) -
      ∑ l ∈ Finset.range (4 * g), y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(C'.top : ℤ)) := by
    unfold SaturatedFiltration.partner_orientation_spec
    rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (4 * g)) ?_]
    intro l hl
    rw [Function.mem_support] at hl
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra hl'
    exact hl (by rw [hCoeffZero l (by omega), zero_mul])
  rw [hSlotEq]
  have hCoeffBound2 : ∀ n ≤ ((4 * L + 3 : ℕ) : ℤ), ν (y.coeff n) ≤ 2 ^ E := (hy _ _ hyLinear).2.2.2.2.2
  have hcf : ∀ l ∈ Finset.range (4 * g), ν ((C'.f l).coeff (-(C'.top : ℤ))) ≤ 2 ^ E := fun l hl =>
    ((hy _ _ (hf l (by rw [Finset.mem_range] at hl; omega))).2.2.2.2.2 _ (by omega)).trans
      (pow_le_pow_right₀ one_le_two hLE)
  have hB1 : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  have hCastLe : ((4 * g + 1 : ℕ) : ℝ) ≤ 2 ^ E := by exact_mod_cast le_two_pow_of_le2 (by omega)
  push_cast at hCastLe
  calc ν (y.coeff (-(C'.top : ℤ)) - ∑ l ∈ Finset.range (4 * g), y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(C'.top : ℤ)))
      ≤ ν (y.coeff (-(C'.top : ℤ))) + ν (∑ l ∈ Finset.range (4 * g), y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(C'.top : ℤ))) :=
        map_sub_le_add ν _ _
    _ ≤ 2 ^ E + ∑ l ∈ Finset.range (4 * g), 2 ^ E * 2 ^ E :=
        add_le_add (hCoeffBound2 _ (by omega)) ((Finset.le_sum_of_subadditive ν (map_zero ν).le (map_add_le_add ν) _ _).trans (Finset.sum_le_sum fun l hl =>
          (map_mul_le_mul ν _ _).trans (mul_le_mul (hCoeffBound2 _ (by omega)) (hcf l hl) (apply_nonneg ν _) (by positivity))))
    _ = 2 ^ E + (4 * g : ℕ) * (2 ^ E * 2 ^ E) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 2 ^ (3 * E) := by
        rw [pow_mul', show (2 : ℝ) ^ E * 2 ^ E = (2 ^ E) ^ 2 by ring]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right hCastLe (sq_nonneg ((2 : ℝ) ^ E)), hB1]

end Bounds

theorem basis_change_coefficient_bounds : BasisChangeBoundStep := by
  intro hS hL R _ ν g s t C C' Φ hNuOne4 hs hC hC' hiso ht hNuLe13 hΦ
  have hf := generator_bounds_upto hS.hReduce hL hNuOne4 hs hC hC' hiso ht hNuLe13 hΦ
  have hmono := (hL R ν hNuOne4).2.1
  have hFLinear : ∀ j ≤ 4 * g + 1, HasBoundedCoeffs ν (ex^[4 * g + 4] s) (C'.f j) := fun j hj =>
    (hmono _ _ (hf j hj)).1 _ (iterate_ex_mono2 s (by omega))
  refine ⟨fun j hj => (hmono _ _ (hFLinear j hj)).1 _ (iterate_ex_mono2 s (by omega)), ?_⟩
  refine (binary_input_seminorm_le hL hNuOne4 hC' ((iterate_ex_mono2 s (m := 0) (by omega)).trans' hs) hFLinear).trans
    (pow_le_pow_right₀ one_le_two ?_)
  set L := ex^[4 * g + 4] s with hLDef
  have h1 : 4 * L + 3 ≤ ex L := by
    have := sq_le_ex3 L
    nlinarith
  have h3 : 3 * ex (ex L) ≤ ex (ex (ex L)) := by
    have := eight_mul_le_ex (ex (ex L))
    omega
  have h4 : ex (3 * ex (4 * L + 3)) ≤ ex (ex (ex (ex L))) :=
    ex_monotone4 ((Nat.mul_le_mul_left 3 (ex_monotone4 h1)).trans h3)
  calc ex (3 * ex (4 * L + 3)) ≤ ex (ex (ex (ex L))) := h4
    _ = ex^[4 + (4 * g + 4)] s := by rw [Function.iterate_add_apply, hLDef]; rfl
    _ ≤ ex^[9 * (g + 2)] s := iterate_ex_mono2 s (by omega)

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator
