/- Reading edition
Establishes polynomial degree and height bounds for arithmetic and matrix operations,
computes field traces through monic remainders, and bounds coefficients of exact
polynomial quotients.
-/

module
public import P.Consequences.E.EffectiveIntegralBasisReductions
import P.Consequences.N.NormalizedHeightsAndPrimeSupport

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2.PolynomialGrowthBounds
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds

section NumberField4
variable {F : Type} [Field F] [NumberField F]

def PolynomialBound3 (p : F[X]) (D : ℕ) (c : ℝ) : Prop :=
  p.natDegree ≤ D ∧ ∀ j, ht (p.coeff j) ≤ c

def BivariatePolynomialBound2 (A : F[X][X]) (hYBound8 Datum2 : ℕ) (c : ℝ) : Prop :=
  A.natDegree ≤ hYBound8 ∧ ∀ i, PolynomialBound3 (A.coeff i) Datum2 c

theorem polynomial_bound_nonneg {p : F[X]} {D : ℕ} {c : ℝ} (h : PolynomialBound3 p D c) : 0 ≤ c :=
  (ht_nonneg _).trans (h.2 0)

theorem ht_sum_le_sum_add_one {ι : Type} (s : Finset ι) (g : ι → F) :
    ht (∑ i ∈ s, g i) ≤ ∑ i ∈ s, (ht (g i) + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h2 := Real.log_two_lt_d9
    linarith [ht_add_le (g a) (∑ i ∈ s, g i)]

theorem ht_nat_cast_le_self2 (n : ℕ) : ht (n : F) ≤ n := by
  have h := ht_intCast2 (F := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  have h1 : (0 : ℝ) < max |((n : ℤ) : ℝ)| 1 := lt_max_of_lt_right one_pos
  refine (Real.log_le_sub_one_of_pos h1).trans ?_
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg n)]
  rcases le_total (n : ℝ) 1 with h2 | h2
  · rw [max_eq_right h2]; simp
  · rw [max_eq_left h2]; linarith

theorem polynomial_bound_mono4 {p : F[X]} {D D' : ℕ} {c c' : ℝ} (h : PolynomialBound3 p D c) (hD : D ≤ D')
    (hc : c ≤ c') : PolynomialBound3 p D' c' := by
  exact ⟨h.1.trans hD, fun j => (h.2 j).trans hc⟩

theorem polynomial_bound_zero2 {D : ℕ} {c : ℝ} (hc : 0 ≤ c) : PolynomialBound3 (0 : F[X]) D c := by
  exact ⟨by simp, fun j => by simp [hc]⟩

theorem polynomial_bound_C {a : F} {D : ℕ} {c : ℝ} (ha : ht a ≤ c) (hc : 0 ≤ c) :
    PolynomialBound3 (C a) D c := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_C]
  split_ifs <;> simp [ha, hc]

theorem polynomial_bound_sub {p q : F[X]} {D : ℕ} {c c' : ℝ} (hp : PolynomialBound3 p D c)
    (hq : PolynomialBound3 q D c') : PolynomialBound3 (p - q) D (c + c' + 1) := by
  refine ⟨(natDegree_sub_le _ _).trans (max_le hp.1 hq.1), fun j => ?_⟩
  rw [coeff_sub]
  have := ht_sub_le (p.coeff j) (q.coeff j)
  have h2 := Real.log_two_lt_d9
  linarith [hp.2 j, hq.2 j]

theorem polynomial_bound_neg2 {p : F[X]} {D : ℕ} {c : ℝ} (hp : PolynomialBound3 p D c) :
    PolynomialBound3 (-p) D c := by
  exact ⟨(natDegree_neg p).le.trans hp.1, fun j => by rw [coeff_neg, ht_neg]; exact hp.2 j⟩

theorem polynomial_bound_mul3 {p q : F[X]} {D E : ℕ} {c c' : ℝ} (hp : PolynomialBound3 p D c)
    (hq : PolynomialBound3 q E c') : PolynomialBound3 (p * q) (D + E) ((E + 1) * (c + c' + 1)) := by
  classical
  have hc := polynomial_bound_nonneg hp
  have hc' := polynomial_bound_nonneg hq
  refine ⟨natDegree_mul_le.trans (add_le_add hp.1 hq.1), fun j => ?_⟩
  rw [coeff_mul]
  rw [← Finset.sum_filter_of_ne (p := fun x : ℕ × ℕ => x.2 ≤ E) (fun x _ hx => by
    by_contra hlt
    exact hx (by rw [coeff_eq_zero_of_natDegree_lt (hq.1.trans_lt (not_le.1 hlt)), mul_zero]))]
  refine (ht_sum_le_sum_add_one _ _).trans ?_
  set S := (Finset.HasAntidiagonal.antidiagonal j).filter (fun x : ℕ × ℕ => x.2 ≤ E) with hS
  have hcard : S.card ≤ E + 1 := by
    have := Finset.card_le_card_of_injOn (fun x : ℕ × ℕ => x.2) (s := S)
      (t := Finset.range (E + 1))
      (fun x hx => by
        simp only [hS, Finset.coe_filter, Set.mem_ofPred_eq] at hx
        simp only [Finset.coe_range, Set.mem_Iio]
        omega)
      (fun x hx x' hx' hxx => by
        have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1
          (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1
        have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1
          (Finset.mem_filter.1 (Finset.mem_coe.1 hx')).1
        simp only at hxx
        ext <;> omega)
    simpa using this
  calc ∑ x ∈ S, (ht (p.coeff x.1 * q.coeff x.2) + 1)
      ≤ ∑ _x ∈ S, (c + c' + 1) :=
        Finset.sum_le_sum fun x _ => by
          linarith [ht_mul_le (p.coeff x.1) (q.coeff x.2), hp.2 x.1, hq.2 x.2]
    _ = (S.card : ℝ) * (c + c' + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (E + 1) * (c + c' + 1) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact_mod_cast hcard

theorem polynomial_bound_nat_cast_mul {p : F[X]} {D : ℕ} {c : ℝ} (n : ℕ) (hp : PolynomialBound3 p D c) :
    PolynomialBound3 ((n : F[X]) * p) D (c + n) := by
  have hC : ((n : F[X])) = C (n : F) := (map_natCast C n).symm
  rw [hC]
  refine ⟨(natDegree_C_mul_le _ _).trans hp.1, fun j => ?_⟩
  rw [coeff_C_mul]
  linarith [ht_mul_le (n : F) (p.coeff j), ht_nat_cast_le_self2 (F := F) n, hp.2 j]

theorem polynomial_bound_sum {ι : Type} (s : Finset ι) (f : ι → F[X]) {D : ℕ} {c : ℝ}
    (h : ∀ i ∈ s, PolynomialBound3 (f i) D c) : PolynomialBound3 (∑ i ∈ s, f i) D (s.card * (c + 1)) := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (h i hi).1, fun j => ?_⟩
  rw [finsetSum_coeff]
  refine (ht_sum_le_sum_add_one _ _).trans ?_
  have : ∑ i ∈ s, (ht ((f i).coeff j) + 1) ≤ ∑ _i ∈ s, (c + 1) :=
    Finset.sum_le_sum fun i hi => by linarith [(h i hi).2 j]
  rw [Finset.sum_const, nsmul_eq_mul] at this
  exact this

theorem polynomial_bound_prod {ι : Type} (s : Finset ι) (f : ι → F[X]) {D : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i ∈ s, PolynomialBound3 (f i) D c) :
    PolynomialBound3 (∏ i ∈ s, f i) (s.card * D) ((2 * D + 4) ^ s.card * (c + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, zero_mul, pow_zero, one_mul]
    refine ⟨by simp, fun j => ?_⟩
    rw [coeff_one]
    split_ifs <;> simp <;> linarith
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_comm, Finset.card_insert_of_notMem ha]
    have h1 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h2 := polynomial_bound_mul3 h1 (h a (Finset.mem_insert_self a s))
    refine polynomial_bound_mono4 h2 (by rw [add_mul, one_mul]) ?_
    have hX : (1 : ℝ) ≤ (2 * D + 4) ^ s.card := one_le_pow₀ (by linarith)
    rw [pow_succ]
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    nlinarith [mul_nonneg (mul_nonneg hD (sub_nonneg.2 hX)) (by linarith : (0 : ℝ) ≤ c + 1),
      mul_nonneg (sub_nonneg.2 hX) (by linarith : (0 : ℝ) ≤ c + 1)]

theorem polynomial_bound_det {k : ℕ} (M : Matrix (Fin k) (Fin k) F[X]) {D : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i j, PolynomialBound3 (M i j) D c) :
    PolynomialBound3 M.det (k * D) (k.factorial * ((2 * D + 4) ^ k * (c + 1) + 1)) := by
  rw [Matrix.det_apply]
  have hcard : ((Finset.univ : Finset (Equiv.Perm (Fin k))).card : ℝ) = k.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [← hcard]
  refine polynomial_bound_sum _ _ fun σ _ => ?_
  have hp : PolynomialBound3 (∏ i, M (σ i) i) (k * D) ((2 * D + 4) ^ k * (c + 1)) := by
    have := polynomial_bound_prod (Finset.univ : Finset (Fin k)) (fun i => M (σ i) i) hc
      (fun i _ => h (σ i) i)
    simpa [Finset.card_univ, Fintype.card_fin] using this
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact polynomial_bound_neg2 hp

theorem polynomial_bound_adjugate_entry {k : ℕ} (M : Matrix (Fin k) (Fin k) F[X]) {D : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i j, PolynomialBound3 (M i j) D c) (i j : Fin k) :
    PolynomialBound3 (M.adjugate i j) (k * D) (k.factorial * ((2 * D + 4) ^ k * (c + 1) + 1)) := by
  rw [Matrix.adjugate_apply]
  refine polynomial_bound_det _ hc fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rcases eq_or_ne b i with hb | hb
    · subst hb
      rw [Pi.single_eq_same, ← C_1]
      exact polynomial_bound_C (by simpa using hc) hc
    · rw [Pi.single_eq_of_ne hb]
      exact polynomial_bound_zero2 hc
  · exact h a b

theorem bivariate_bound_mul {A B : F[X][X]} {hYBound8 Datum2 inverseExponentialWeight EtaleIdentityChart : ℕ} {c c' : ℝ} (hA : BivariatePolynomialBound2 A hYBound8 Datum2 c)
    (hB : BivariatePolynomialBound2 B inverseExponentialWeight EtaleIdentityChart c') :
    BivariatePolynomialBound2 (A * B) (hYBound8 + inverseExponentialWeight) (Datum2 + EtaleIdentityChart) ((hYBound8 + inverseExponentialWeight + 1) * ((EtaleIdentityChart + 1) * (c + c' + 1) + 1)) := by
  have hc := polynomial_bound_nonneg (hA.2 0)
  have hc' := polynomial_bound_nonneg (hB.2 0)
  have hIndexWeightEq : (A * B).natDegree ≤ hYBound8 + inverseExponentialWeight :=
    natDegree_mul_le.trans (add_le_add hA.1 hB.1)
  refine ⟨hIndexWeightEq, fun i => ?_⟩
  have hx : 0 ≤ (EtaleIdentityChart + 1 : ℝ) * (c + c' + 1) := by positivity
  rcases le_or_gt i (hYBound8 + inverseExponentialWeight) with hi | hi
  · rw [coeff_mul]
    refine polynomial_bound_mono4 (polynomial_bound_sum _ _ fun (x : ℕ × ℕ) _ => polynomial_bound_mul3 (hA.2 x.1) (hB.2 x.2))
      le_rfl ?_
    rw [Finset.Nat.card_antidiagonal]
    have : ((i + 1 : ℕ) : ℝ) ≤ (hYBound8 + inverseExponentialWeight + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hi
    push_cast at this ⊢
    exact mul_le_mul_of_nonneg_right this (by positivity)
  · rw [coeff_eq_zero_of_natDegree_lt (hIndexWeightEq.trans_lt hi)]
    exact polynomial_bound_zero2 (by positivity)

theorem bivariate_bound_C_mul {p : F[X]} {A : F[X][X]} {D hYBound8 Datum2 : ℕ} {c c' : ℝ}
    (hp : PolynomialBound3 p D c) (hA : BivariatePolynomialBound2 A hYBound8 Datum2 c') :
    BivariatePolynomialBound2 (C p * A) hYBound8 (D + Datum2) ((Datum2 + 1) * (c + c' + 1)) :=
  ⟨(natDegree_C_mul_le p A).trans hA.1, fun i => by
    rw [coeff_C_mul]; exact polynomial_bound_mul3 hp (hA.2 i)⟩

theorem bivariate_bound_sum {ι : Type} (s : Finset ι) (f : ι → F[X][X]) {hYBound8 Datum2 : ℕ} {c : ℝ}
    (h : ∀ i ∈ s, BivariatePolynomialBound2 (f i) hYBound8 Datum2 c) :
    BivariatePolynomialBound2 (∑ i ∈ s, f i) hYBound8 Datum2 (s.card * (c + 1)) :=
  ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (h i hi).1, fun j => by
    rw [finsetSum_coeff]; exact polynomial_bound_sum s _ fun i hi => (h i hi).2 j⟩

end NumberField4

section Trace
variable {F : Type} [Field F]

def tracePolynomial (P A : F[X][X]) : F[X] :=
  ∑ i ∈ Finset.range P.natDegree, ((X ^ i * A) %ₘ P).coeff i

theorem coe_aeval_adjoin_gen2 {K : Type} [Field K] [Algebra F K] (t : K) (r : F[X]) :
    ((aeval (AdjoinSimple.gen F t) r : F⟮t⟯) : K) = aeval t r := by
  have h := aeval_algHom_apply (F⟮t⟯).val (AdjoinSimple.gen F t) r
  simp only [IntermediateField.coe_val, AdjoinSimple.coe_gen] at h
  exact h.symm

theorem trace_eval_eq_aeval_trace_polynomial {K : Type} [Field K] [Algebra F K] {P : F[X][X]} {t y : K}
    (hM : importedIsModel P t y) (hm : P.Monic) (A : F[X][X]) :
    ((Algebra.trace F⟮t⟯ K
      (A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) : F⟮t⟯) : K) =
      aeval t (tracePolynomial P A) := by
  classical
  set φ : F[X] →+* K := (aeval t : F[X] →ₐ[F] K).toRingHom
  set ψ : F[X] → F⟮t⟯ := fun r => aeval (AdjoinSimple.gen F t) r
  have hψφ : ∀ r, ((ψ r : F⟮t⟯) : K) = φ r := fun r => coe_aeval_adjoin_gen2 t r
  have hE : F⟮t⟯⟮y⟯ = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := F),
      IntermediateField.adjoin_simple_adjoin_simple]
    exact hM.adjoin_eq
  have hn : 0 < finrank F⟮t⟯ K := hM.natDegree_eq ▸ hM.natDegree_pos
  have : FiniteDimensional F⟮t⟯ K := Module.finite_of_finrank_pos hn
  have hy : IsIntegral F⟮t⟯ y := Algebra.IsIntegral.isIntegral y
  set pb := PowerBasis.ofAdjoinSimpleEqTop hy hE
  have hdim : pb.dim = P.natDegree := by rw [hM.natDegree_eq, pb.finrank]
  have hgen : pb.gen = y := PowerBasis.ofAdjoinSimpleEqTop_gen hy hE
  have hDecomp2 : ∀ (R : F[X][X]), R.natDegree < P.natDegree → ∀ i : Fin pb.dim,
      pb.basis.repr (R.eval₂ φ y) i = ψ (R.coeff i) := by
    intro R hR i
    have hsum : R.eval₂ φ y = ∑ j : Fin pb.dim, ψ (R.coeff j) • pb.basis j := by
      rw [eval₂_eq_sum_range' φ (hdim ▸ hR), ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [PowerBasis.coe_basis, hgen, Algebra.smul_def]
      change φ _ * y ^ (j : ℕ) = algebraMap F⟮t⟯ K (ψ _) * y ^ (j : ℕ)
      rw [← hψφ]
      rfl
    rw [hsum, pb.basis.repr_sum_self]
  have hRoot5 : P.eval₂ φ y = 0 := hM.root
  have hP1 : P ≠ 1 := by
    rintro rfl
    simpa using hM.natDegree_pos
  have hmul : ∀ i : ℕ, A.eval₂ φ y * y ^ i = ((X ^ i * A) %ₘ P).eval₂ φ y := by
    intro i
    have h := modByMonic_add_div (X ^ i * A) P
    conv_lhs => rw [← eval₂_X_pow (f := φ) (x := y) (n := i), mul_comm, ← eval₂_mul, ← h]
    rw [eval₂_add, eval₂_mul, hRoot5, zero_mul, add_zero]
  rw [Algebra.trace_eq_matrix_trace pb.basis, Matrix.trace]
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]
  have hPointwise : ∀ i : Fin pb.dim, pb.basis.repr (A.eval₂ φ y * pb.basis i) i =
      ψ (((X ^ (i : ℕ) * A) %ₘ P).coeff i) := by
    intro i
    rw [PowerBasis.coe_basis, hgen]
    simp only
    rw [hmul, hDecomp2 _ (natDegree_modByMonic_lt _ hm hP1)]
  simp only [hPointwise]
  rw [tracePolynomial, map_sum, IntermediateField.coe_sum, ← hdim,
    ← Fin.sum_univ_eq_sum_range (fun i => aeval t (((X ^ i * A) %ₘ P).coeff i))]
  exact Finset.sum_congr rfl fun i _ => hψφ _

end Trace

section WeightedEstimates
variable {F : Type} [Field F] [NumberField F]

theorem X_pow_succ_mod_monic {R : Type} [CommRing R] [Nontrivial R] {P : R[X]} (hm : P.Monic)
    (hn : 0 < P.natDegree) (m : ℕ) :
    X ^ (m + 1) %ₘ P = X * (X ^ m %ₘ P) - C ((X ^ m %ₘ P).coeff (P.natDegree - 1)) * P := by
  have hIndexWeightEq : (X ^ m %ₘ P).degree < P.natDegree := by
    rw [← degree_eq_natDegree hm.ne_zero]; exact degree_modByMonic_lt _ hm
  have hlt : (X * (X ^ m %ₘ P) - C ((X ^ m %ₘ P).coeff (P.natDegree - 1)) * P).degree <
      P.degree := by
    rw [degree_eq_natDegree hm.ne_zero, degree_lt_iff_coeff_zero]
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [coeff_sub, coeff_X_mul, coeff_C_mul]
    rcases (Nat.le_of_lt_succ (Nat.lt_succ_of_le hk)).eq_or_lt with h | h
    · have hk' : k = P.natDegree - 1 := by omega
      rw [← h, hm.coeff_natDegree, hk', mul_one, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt h, coeff_eq_zero_of_degree_lt
        (hIndexWeightEq.trans_le (by exact_mod_cast (by omega : P.natDegree ≤ k))), mul_zero, sub_zero]
  have hDivEq2 := modByMonic_add_div (X ^ m) P
  rw [modByMonic_eq_of_dvd_sub hm (p₂ := X * (X ^ m %ₘ P) -
    C ((X ^ m %ₘ P).coeff (P.natDegree - 1)) * P), (modByMonic_eq_self_iff hm).2 hlt]
  exact ⟨X * (X ^ m /ₘ P) + C ((X ^ m %ₘ P).coeff (P.natDegree - 1)),
    by linear_combination (-X) * hDivEq2⟩

theorem polynomial_bound_X_pow_mod_monic_coeff {P : F[X][X]} {g : ℕ} {H : ℝ} (hm : P.Monic) (hn : 0 < P.natDegree)
    (hIndexWeightEq : DegreeLe2 P g) (hH : ∀ i j, ht ((P.coeff i).coeff j) ≤ H) (hHNonneg : 0 ≤ H)
    (m i : ℕ) :
    PolynomialBound3 ((X ^ m %ₘ P).coeff i) (m * g) ((2 * g + 6) ^ m * (1 + H)) := by
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hpos : ∀ k : ℕ, (0 : ℝ) ≤ (2 * g + 6) ^ k * (1 + H) := fun k =>
    mul_nonneg (pow_nonneg (by linarith) k) (by linarith)
  induction m generalizing i with
  | zero =>
    have h1 : (X ^ 0 : F[X][X]) %ₘ P = 1 := by
      rw [pow_zero, modByMonic_eq_self_iff hm, degree_one, degree_eq_natDegree hm.ne_zero]
      exact_mod_cast hn
    rw [h1, coeff_one]
    split_ifs
    · have h := polynomial_bound_C (F := F) (a := 1) (D := 0 * g) (c := (2 * g + 6) ^ 0 * (1 + H))
        (by rw [ht_one]; exact hpos 0) (hpos 0)
      rwa [C_1] at h
    · exact polynomial_bound_zero2 (hpos 0)
  | succ m ih =>
    rw [X_pow_succ_mod_monic hm hn m, coeff_sub, coeff_C_mul]
    have hc := ih (P.natDegree - 1)
    have hPi : PolynomialBound3 (P.coeff i) g H := ⟨hIndexWeightEq.2 i, hH i⟩
    have hProdBound := polynomial_bound_mul3 hc hPi
    have hb : (1 : ℝ) ≤ (2 * g + 6) ^ m := one_le_pow₀ (by linarith)
    have hX : PolynomialBound3 ((X * (X ^ m %ₘ P)).coeff i) (m * g) ((2 * g + 6) ^ m * (1 + H)) := by
      cases i with
      | zero => rw [coeff_X_mul_zero]; exact polynomial_bound_zero2 (hpos m)
      | succ i => rw [coeff_X_mul]; exact ih i
    have hProductBound3 : m * g ≤ (m + 1) * g := Nat.mul_le_mul_right _ (Nat.le_succ m)
    have hGLe13 : m * g + g ≤ (m + 1) * g := by rw [add_mul, one_mul]
    have hs := polynomial_bound_sub (polynomial_bound_mono4 hX hProductBound3 le_rfl) (polynomial_bound_mono4 hProdBound hGLe13 le_rfl)
    refine polynomial_bound_mono4 hs le_rfl ?_
    set X' := (2 * (g : ℝ) + 6) ^ m * (1 + H) with hX'
    have hu : 1 + H ≤ X' := by nlinarith
    have h1 : (1 : ℝ) ≤ X' := by linarith
    rw [pow_succ, mul_comm ((2 * (g : ℝ) + 6) ^ m) _, mul_assoc, ← hX']
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ g + 1)
      (by linarith : (0 : ℝ) ≤ X' - (1 + H))]

theorem coeff_X_pow_mul_mod_monic_eq_sum {R : Type} [CommRing R] {P A : R[X]} {hYBound8 : ℕ}
    (hA : A.natDegree ≤ hYBound8) (i k : ℕ) :
    ((X ^ i * A) %ₘ P).coeff k =
      ∑ j ∈ Finset.range (hYBound8 + 1), A.coeff j * (X ^ (i + j) %ₘ P).coeff k := by
  have hsum : X ^ i * A = ∑ j ∈ Finset.range (hYBound8 + 1), A.coeff j • X ^ (i + j) := by
    conv_lhs => rw [A.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hA)]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_C_mul, pow_add]; ring
  rw [hsum, ← modByMonicHom_apply, map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, modByMonicHom_apply, coeff_smul, smul_eq_mul]

theorem polynomial_bound_trace_polynomial {P A : F[X][X]} {g hYBound8 Datum2 : ℕ} {H c : ℝ} (hm : P.Monic)
    (hn : 0 < P.natDegree) (hIndexWeightEq : DegreeLe2 P g) (hH : ∀ i j, ht ((P.coeff i).coeff j) ≤ H)
    (hHNonneg : 0 ≤ H) (hA : BivariatePolynomialBound2 A hYBound8 Datum2 c) :
    PolynomialBound3 (tracePolynomial P A) (Datum2 + (P.natDegree + hYBound8) * g)
      ((P.natDegree + 1) * (hYBound8 + 2) * ((P.natDegree + hYBound8) * g + 2) *
        (2 * g + 6) ^ (P.natDegree + hYBound8) * (c + H + 2)) := by
  have hc : 0 ≤ c := polynomial_bound_nonneg (hA.2 0)
  set n := P.natDegree with hn'
  set b : ℝ := (2 * g + 6) ^ (n + hYBound8) with hb'
  have hb : 1 ≤ b := one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  have hDiff3 : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range (hYBound8 + 1),
      PolynomialBound3 ((X ^ (i + j) %ₘ P).coeff i) ((n + hYBound8) * g) (b * (1 + H)) := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    refine polynomial_bound_mono4 (polynomial_bound_X_pow_mod_monic_coeff hm hn hIndexWeightEq hH hHNonneg (i + j) i)
      (Nat.mul_le_mul_right _ (by omega)) ?_
    have hg : (1 : ℝ) ≤ 2 * g + 6 := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hg (by omega)) (by linarith)
  have hinner : ∀ i ∈ Finset.range n, PolynomialBound3 (((X ^ i * A) %ₘ P).coeff i) (Datum2 + (n + hYBound8) * g)
      ((hYBound8 + 1) * ((((n + hYBound8) * g : ℕ) + 1) * (c + b * (1 + H) + 1) + 1)) := by
    intro i hi
    rw [coeff_X_pow_mul_mod_monic_eq_sum hA.1]
    have h := polynomial_bound_sum (Finset.range (hYBound8 + 1)) _
      (fun j hj => polynomial_bound_mul3 (hA.2 j) (hDiff3 i hi j hj))
    rwa [Finset.card_range, Nat.cast_add, Nat.cast_one] at h
  have hDegree := polynomial_bound_sum (Finset.range n) _ hinner
  rw [Finset.card_range] at hDegree
  unfold tracePolynomial
  refine polynomial_bound_mono4 hDegree le_rfl ?_
  push_cast
  set Q : ℝ := ((n : ℝ) + hYBound8) * g with hQ
  have hQNonneg : 0 ≤ Q := by positivity
  set Z : ℝ := (Q + 2) * b * (c + H + 2) with hDataZ
  have h1 : c + b * (1 + H) + 1 ≤ b * (c + H + 2) := by nlinarith
  have h2 : 1 ≤ b * (c + H + 2) := by nlinarith
  have hT : (Q + 1) * (c + b * (1 + H) + 1) + 1 ≤ Z := by
    rw [hDataZ, mul_assoc]; nlinarith
  have hOneLeZ : 1 ≤ Z := by
    have : 2 ≤ Q + 2 := by linarith
    rw [hDataZ, mul_assoc]; nlinarith
  have hS : ((hYBound8 : ℝ) + 1) * ((Q + 1) * (c + b * (1 + H) + 1) + 1) + 1 ≤ (hYBound8 + 2) * Z := by
    nlinarith [(Nat.cast_nonneg hYBound8 : (0 : ℝ) ≤ hYBound8)]
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc (n : ℝ) * (((hYBound8 : ℝ) + 1) * ((Q + 1) * (c + b * (1 + H) + 1) + 1) + 1)
      ≤ n * ((hYBound8 + 2) * Z) := mul_le_mul_of_nonneg_left hS hnNonneg
    _ ≤ (n + 1) * ((hYBound8 + 2) * Z) := by nlinarith [(Nat.cast_nonneg hYBound8 : (0 : ℝ) ≤ hYBound8)]
    _ = _ := by rw [hDataZ]; ring

theorem ht_sum_le_sum_add_log_two8 {ι : Type} (s : Finset ι) (f : ι → F) :
    ht (∑ i ∈ s, f i) ≤ ∑ i ∈ s, (ht (f i) + Real.log 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    linarith [ht_add_le (f a) (∑ i ∈ s, f i)]

omit [NumberField F] in
theorem coeff_mul_add_trailing_degree (D Q : F[X]) (j : ℕ) :
    (D * Q).coeff (j + D.natTrailingDegree) =
      ∑ i ∈ Finset.range (j + 1), D.coeff (D.natTrailingDegree + i) * Q.coeff (j - i) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h : (j + D.natTrailingDegree).succ = D.natTrailingDegree + (j + 1) := by omega
  rw [h, Finset.sum_range_add]
  have h0 : ∑ k ∈ Finset.range D.natTrailingDegree,
      D.coeff k * Q.coeff (j + D.natTrailingDegree - k) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      rw [coeff_eq_zero_of_lt_natTrailingDegree (Finset.mem_range.mp hk), zero_mul]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  omega

theorem sum_reverse_pow_two (j : ℕ) :
    ∑ i ∈ Finset.range j, (2 : ℝ) ^ (j - (i + 1)) = 2 ^ j - 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ']
    have h : ∀ i ∈ Finset.range j, (2 : ℝ) ^ (j + 1 - (i + 1 + 1)) = 2 ^ (j - (i + 1)) := by
      intro i _
      congr 1
      omega
    rw [Finset.sum_congr rfl h, ih, show j + 1 - (0 + 1) = j by omega, pow_succ]
    ring

theorem polynomial_bound_exact_quotient {D N Q : F[X]} {e : ℕ} {c c' : ℝ} (hD0 : D ≠ 0)
    (hD : ∀ j, ht (D.coeff j) ≤ c) (hN : ∀ j, ht (N.coeff j) ≤ c') (hQ : Q.natDegree ≤ e)
    (hDAux7 : D * Q = N) : PolynomialBound3 Q e (2 ^ e * (c' + (e + 1) * (c + 1) + 1)) := by
  set v := D.natTrailingDegree with hWitness
  have hd : D.coeff v ≠ 0 := mt trailingCoeff_eq_zero.mp hD0
  have hc : 0 ≤ c := (ht_nonneg _).trans (hD 0)
  have hc' : 0 ≤ c' := (ht_nonneg _).trans (hN 0)
  set K := c' + (e + 1) * (c + 1) + 1 with hK
  have hK0 : 0 ≤ K := by positivity
  have hLogNonneg : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have key : ∀ j, j ≤ e → ht (Q.coeff j) ≤ 2 ^ j * K := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    have auxiliaryBlockCompatibility := coeff_mul_add_trailing_degree D Q j
    rw [hDAux7, Finset.sum_range_succ', Nat.add_zero, Nat.sub_zero] at auxiliaryBlockCompatibility
    set S := ∑ i ∈ Finset.range j, D.coeff (v + (i + 1)) * Q.coeff (j - (i + 1)) with hS
    have hjAux3 : Q.coeff j = (N.coeff (j + v) - S) / D.coeff v := by
      rw [eq_div_iff hd, auxiliaryBlockCompatibility]
      ring
    have hSumBound2 : ht S ≤ ∑ i ∈ Finset.range j, (c + 2 ^ (j - (i + 1)) * K + Real.log 2) := by
      refine (ht_sum_le_sum_add_log_two8 _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      have hi' := Finset.mem_range.mp hi
      have h1 := ht_mul_le (D.coeff (v + (i + 1))) (Q.coeff (j - (i + 1)))
      have h2 := ih (j - (i + 1)) (by omega) (by omega)
      linarith [hD (v + (i + 1))]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, sum_reverse_pow_two,
      Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul] at hSumBound2
    have h1 := ht_div_le (N.coeff (j + v) - S) (D.coeff v)
    have h2 := ht_sub_le (N.coeff (j + v)) S
    have hjProp : (j : ℝ) + 1 ≤ e + 1 := by exact_mod_cast (by omega : j + 1 ≤ e + 1)
    have hProdBound : ((j : ℝ) + 1) * (c + Real.log 2) ≤ (e + 1) * (c + 1) :=
      mul_le_mul hjProp (by linarith) (by positivity) (by positivity)
    rw [hjAux3]
    nlinarith [hN (j + v), hD v]
  refine ⟨hQ, fun j => ?_⟩
  by_cases hj : j ≤ e
  · exact (key j hj).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) hK0)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), ht_zero]
    positivity

end WeightedEstimates

end ArithmeticResults.Curves2.PolynomialGrowthBounds
