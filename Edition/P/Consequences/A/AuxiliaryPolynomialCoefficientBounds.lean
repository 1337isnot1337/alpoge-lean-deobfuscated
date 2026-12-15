/- Reading edition
Constructs factorial-scaled auxiliary power series with polynomial coefficients, controls
their degrees and truncated coefficient norms, and bounds evaluations on the unit circle
by an explicit height below 2^2^160.
-/

module
public import P.Consequences.A.AuxiliaryPolynomialHeightCriteria

@[expose] public section

namespace ArithmeticResults.AuxiliaryPolynomialBounds

open StatementData Real PowerSeries Matrix

def factorialScale (n : ℕ) : ℕ := 6 * (3 * n + 1).factorial

noncomputable def scaledSeries (P : ℕ → Polynomial ℤ) (M : ℕ) : (Polynomial ℤ)⟦X⟧ :=
  PowerSeries.mk fun n => Polynomial.C (((factorialScale M / factorialScale n) ^ (100 * n) : ℕ) : ℤ) * P n

noncomputable def auxMonomialSeries (P : ℕ → Polynomial ℤ) (M : ℕ) (j₀ : ℤ) (k : ℕ × ℕ) :
    (Polynomial ℤ)⟦X⟧ :=
  (C (Polynomial.C j₀) + C (Polynomial.C ((factorialScale M : ℤ) ^ 100)) * X) ^ k.1 *
    (C (Polynomial.C j₀) + scaledSeries P M) ^ k.2

noncomputable def auxMonomialCoeff (P : ℕ → Polynomial ℤ) (M : ℕ) (j₀ : ℤ) (k : ℕ × ℕ) (m : ℕ) :
    Polynomial ℤ :=
  coeff m (auxMonomialSeries P M j₀ k)

noncomputable def homogenizedPoly (p h : ℕ) (a b : ℤ) (w : Polynomial ℤ) (m : ℕ) :
    Polynomial ℤ :=
  ∑ i ∈ Finset.range (m + 1), Polynomial.C (w.coeff i * (p : ℤ) ^ (h * (m - i))) *
    (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ (2 * h * i)

noncomputable def truncNormSum (m : ℕ) (f : ℂ⟦X⟧) : ℝ :=
  ∑ n ∈ Finset.range (m + 1), ‖coeff n f‖

def coeffHeightBound3 (M : ℕ) : ℕ :=
  1728 + factorialScale M ^ 100 + (M + 1) ^ 2 * factorialScale M ^ (300 * M)

theorem nat_degree_coeff_mul_le {f g : (Polynomial ℤ)⟦X⟧}
    (hf : ∀ n, (coeff n f).natDegree ≤ n) (hg : ∀ n, (coeff n g).natDegree ≤ n) (n : ℕ) :
    (coeff n (f * g)).natDegree ≤ n := by
  rw [coeff_mul]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  refine (Polynomial.natDegree_mul_le).trans ?_
  have := hf x.1
  have := hg x.2
  omega

theorem add_coeff_natDegree_le {f g : (Polynomial ℤ)⟦X⟧}
    (hf : ∀ n, (coeff n f).natDegree ≤ n) (hg : ∀ n, (coeff n g).natDegree ≤ n) (n : ℕ) :
    (coeff n (f + g)).natDegree ≤ n := by
  rw [map_add]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le (hf n) (hg n))

theorem pow_coeff_natDegree_le {f : (Polynomial ℤ)⟦X⟧}
    (hf : ∀ n, (coeff n f).natDegree ≤ n) (k n : ℕ) :
    (coeff n (f ^ k)).natDegree ≤ n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih => rw [pow_succ]; exact nat_degree_coeff_mul_le ih hf n

theorem const_coeff_natDegree_le (c : ℤ) (n : ℕ) :
    (coeff n (C (Polynomial.C c) : (Polynomial ℤ)⟦X⟧)).natDegree ≤ n := by
  rw [coeff_C]
  split_ifs <;> simp

theorem constMulX_coeff_natDegree_le (c : ℤ) (n : ℕ) :
    (coeff n (C (Polynomial.C c) * X : (Polynomial ℤ)⟦X⟧)).natDegree ≤ n := by
  rw [coeff_C_mul, coeff_X]
  split_ifs <;> simp

theorem auxMonomialCoeff_natDegree_le (P : ℕ → Polynomial ℤ) (hP : ∀ n, (P n).natDegree ≤ n)
    (M : ℕ) (j₀ : ℤ) (k : ℕ × ℕ) (m : ℕ) : (auxMonomialCoeff P M j₀ k m).natDegree ≤ m := by
  have hs : ∀ n, (coeff n (scaledSeries P M)).natDegree ≤ n := fun n => by
    rw [scaledSeries, coeff_mk]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hP n)
  exact nat_degree_coeff_mul_le
    (pow_coeff_natDegree_le (add_coeff_natDegree_le (const_coeff_natDegree_le j₀)
      (constMulX_coeff_natDegree_le _)) _)
    (pow_coeff_natDegree_le (add_coeff_natDegree_le (const_coeff_natDegree_le j₀) hs) _) m

theorem rescale_C {K : Type} [Field K] (t r : K) : rescale t (C r) = C r := by
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

theorem aeval_bivariateOfCoeffs {K : Type} [Field K] [CharZero K] (D : ℕ)
    (c : Fin (D + 1) × Fin (D + 1) → ℚ) (x y : K⟦X⟧) :
    MvPolynomial.aeval ![x, y] (bivariateOfCoeffs3 D c) =
      ∑ k, C (c k : K) * x ^ (k.1 : ℕ) * y ^ (k.2 : ℕ) := by
  simp only [bivariateOfCoeffs3, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, PowerSeries.algebraMap_apply]
  rfl

theorem X_pow_dvd_iff_coeff_relations (P : ℕ → Polynomial ℤ) (M D : ℕ) (j₀ : ℤ)
    {K : Type} [Field K] [CharZero K] (u : K) (φ : K⟦X⟧)
    (hφ : ∀ n < M, ((factorialScale n : ℕ) : K) ^ (100 * n) * coeff n φ = Polynomial.aeval u (P n))
    (c : Fin (D + 1) × Fin (D + 1) → ℚ) :
    (X : K⟦X⟧) ^ M ∣ MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] (bivariateOfCoeffs3 D c) ↔
      ∀ m < M, ∑ k, (c k : K) * Polynomial.aeval u (auxMonomialCoeff P M j₀ ((k.1 : ℕ), (k.2 : ℕ)) m) = 0 := by
  classical
  have hGPos : ((factorialScale M : ℕ) : K) ≠ 0 := by
    have : 0 < factorialScale M := by unfold factorialScale; positivity
    exact_mod_cast this.ne'
  set g : K := ((factorialScale M : ℕ) : K) ^ 100 with hg
  have hg0 : g ≠ 0 := pow_ne_zero _ hGPos
  set t : K := g⁻¹ with ht
  have hPos12 : t ≠ 0 := inv_ne_zero hg0
  have hTagSpec : t * g = 1 := inv_mul_cancel₀ hg0
  have key : ∀ n, t ^ n * ((factorialScale M : ℕ) : K) ^ (100 * n) = 1 := by
    intro n
    rw [pow_mul, ← hg, ← mul_pow, hTagSpec, one_pow]
  set ev : Polynomial ℤ →+* K := (Polynomial.aeval u : Polynomial ℤ →ₐ[ℤ] K).toRingHom with hRealization
  have hEvalC2 : ∀ z : ℤ, ev (Polynomial.C z) = (z : K) := by
    intro z; simp [hRealization]
  set ψ : K⟦X⟧ := PowerSeries.map ev (scaledSeries P M) with hψ
  have h1 : (X : K⟦X⟧) ^ M ∣ φ - rescale t ψ := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro n hn
    rw [map_sub, coeff_rescale, hψ, coeff_map, scaledSeries, coeff_mk, map_mul, hEvalC2]
    have hDivEq2 : factorialScale n ∣ factorialScale M := by
      simp only [factorialScale]
      exact Nat.mul_dvd_mul_left 6 (Nat.factorial_dvd_factorial (by omega))
    have hcast : ((factorialScale M / factorialScale n : ℕ) : K) * (factorialScale n : K) = factorialScale M := by
      rw [← Nat.cast_mul, Nat.div_mul_cancel hDivEq2]
    have hEvalEq5 : ev (P n) = Polynomial.aeval u (P n) := rfl
    rw [hEvalEq5, ← hφ n hn]
    have hfin : t ^ n * (((factorialScale M / factorialScale n : ℕ) : K) ^ (100 * n) *
        ((factorialScale n : K) ^ (100 * n) * coeff n φ)) = coeff n φ := by
      rw [← mul_assoc (((factorialScale M / factorialScale n : ℕ) : K) ^ (100 * n)), ← mul_pow, hcast,
        ← mul_assoc,
        key, one_mul]
    simp only [Int.cast_pow, Int.cast_natCast, Nat.cast_pow] at hfin ⊢
    rw [hfin, sub_self]
  have h2 : (X : K⟦X⟧) ^ M ∣
      MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] (bivariateOfCoeffs3 D c) -
        MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + rescale t ψ] (bivariateOfCoeffs3 D c) := by
    rw [aeval_bivariateOfCoeffs, aeval_bivariateOfCoeffs, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro k _
    rw [← mul_sub]
    apply dvd_mul_of_dvd_right
    refine h1.trans ?_
    have := sub_dvd_pow_sub_pow (C (j₀ : K) + φ) (C (j₀ : K) + rescale t ψ) (k.2 : ℕ)
    rwa [add_sub_add_left_eq_sub] at this
  have h3 : (X : K⟦X⟧) ^ M ∣
      MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] (bivariateOfCoeffs3 D c) ↔
      (X : K⟦X⟧) ^ M ∣
        MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + rescale t ψ] (bivariateOfCoeffs3 D c) := by
    constructor
    · intro hb
      have := dvd_sub hb h2
      rwa [sub_sub_cancel] at this
    · intro hc
      have := dvd_add h2 hc
      rwa [sub_add_cancel] at this
  set F : K⟦X⟧ := ∑ k : Fin (D + 1) × Fin (D + 1),
    C (c k : K) * PowerSeries.map ev (auxMonomialSeries P M j₀ ((k.1 : ℕ), (k.2 : ℕ))) with hF
  have hmono : ∀ k : ℕ × ℕ, PowerSeries.map ev (auxMonomialSeries P M j₀ k) =
      (C (j₀ : K) + C g * X) ^ k.1 * (C (j₀ : K) + ψ) ^ k.2 := by
    intro k
    simp only [auxMonomialSeries, map_mul, map_pow, map_add, PowerSeries.map_C, PowerSeries.map_X, hEvalC2,
      hψ]
    congr 3
    simp [hg]
  have h4 : rescale t F =
      MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + rescale t ψ] (bivariateOfCoeffs3 D c) := by
    rw [aeval_bivariateOfCoeffs, hF, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hX : C g * (C t * X) = (X : K⟦X⟧) := by
      rw [← mul_assoc, ← map_mul, mul_comm g t, hTagSpec, map_one, one_mul]
    rw [hmono]
    simp only [map_mul, map_pow, map_add, rescale_C, rescale_X, hX]
    ring
  rw [h3, ← h4, PowerSeries.X_pow_dvd_iff]
  refine forall₂_congr fun m _ => ?_
  rw [coeff_rescale, hF, map_sum]
  simp only [coeff_C_mul, coeff_map]
  rw [mul_eq_zero, or_iff_right (pow_ne_zero _ hPos12)]
  rfl

theorem homogenizedPoly_aeval {K : Type} [Field K] (p h : ℕ) (a b : ℤ) (w : Polynomial ℤ)
    (m : ℕ) (hw : w.natDegree ≤ m) (θ : K) (hp : (p : K) ≠ 0) :
    (p : K) ^ (h * m) * Polynomial.aeval (((a : K) + b * θ) ^ (2 * h) / (p : K) ^ h) w =
      Polynomial.aeval θ (homogenizedPoly p h a b w m) := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hw), Finset.mul_sum]
  simp only [homogenizedPoly, map_sum, map_mul, map_pow, map_add, Polynomial.aeval_X,
    eq_intCast, map_intCast, map_natCast]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hPowBound8 : (p : K) ^ (h * m) = (p : K) ^ (h * (m - i)) * ((p : K) ^ h) ^ i := by
    rw [← pow_mul, ← pow_add]
    congr 1
    rw [← Nat.mul_add, Nat.sub_add_cancel hi']
  have hph : ((p : K) ^ h) ^ i ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hp)
  rw [zsmul_eq_mul, hPowBound8, div_pow, ← pow_mul, ← pow_mul]
  field_simp

theorem aeval_eq_mod_quadratic {K : Type} [CommRing K] (mp R : Polynomial ℤ)
    (hmp : mp.Monic) (hMpSpec : mp.natDegree = 2) (θ : K) (hθ : Polynomial.aeval θ mp = 0) :
    Polynomial.aeval θ R = ((R %ₘ mp).coeff 0 : K) + ((R %ₘ mp).coeff 1 : K) * θ := by
  rw [← Polynomial.aeval_modByMonic_eq_self_of_root hθ]
  have hdeg : (R %ₘ mp).degree ≤ 1 := by
    have hNonzero : mp ≠ 1 := by
      rintro rfl
      simp at hMpSpec
    have h1 := Polynomial.natDegree_modByMonic_lt R hmp hNonzero
    have h2 : (R %ₘ mp).natDegree ≤ 1 := by omega
    simpa using Polynomial.degree_le_of_natDegree_le h2
  conv_lhs => rw [Polynomial.eq_X_add_C_of_degree_le_one hdeg]
  simp only [map_add, map_mul, Polynomial.aeval_X, eq_intCast, map_intCast]
  ring

theorem mod_coeffs_le_three_mul_norm (mp R : Polynomial ℤ) (hmp : mp.Monic)
    (hMpSpec : mp.natDegree = 2) (thetaParam : ℂ) (hContAux : Polynomial.aeval thetaParam mp = 0)
    (hImHalf : 1 / 2 ≤ |thetaParam.im|) (hEstimate47 : ‖thetaParam‖ = 1) :
    |((R %ₘ mp).coeff 0 : ℝ)| ≤ 3 * ‖Polynomial.aeval thetaParam R‖ ∧
      |((R %ₘ mp).coeff 1 : ℝ)| ≤ 3 * ‖Polynomial.aeval thetaParam R‖ := by
  have key := aeval_eq_mod_quadratic mp R hmp hMpSpec thetaParam hContAux
  set z := Polynomial.aeval thetaParam R
  set α := (R %ₘ mp).coeff 0
  set β := (R %ₘ mp).coeff 1
  have hMapAux4 : z.im = (β : ℝ) * thetaParam.im := by rw [key]; simp
  have hβ : |(β : ℝ)| ≤ 2 * ‖z‖ := by
    have h1 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
    rw [hMapAux4, abs_mul] at h1
    nlinarith [mul_le_mul_of_nonneg_left hImHalf (abs_nonneg (β : ℝ))]
  have hα : |(α : ℝ)| ≤ 3 * ‖z‖ := by
    have hz : (α : ℂ) = z - β * thetaParam := by rw [key]; ring
    calc |(α : ℝ)| = ‖(α : ℂ)‖ := (Complex.norm_intCast α).symm
      _ = ‖z - β * thetaParam‖ := by rw [hz]
      _ ≤ ‖z‖ + ‖(β : ℂ) * thetaParam‖ := norm_sub_le _ _
      _ = ‖z‖ + |(β : ℝ)| := by rw [norm_mul, hEstimate47, mul_one, Complex.norm_intCast]
      _ ≤ 3 * ‖z‖ := by linarith
  exact ⟨hα, hβ.trans (by linarith [norm_nonneg z])⟩

theorem truncNormSum_mul_le (m : ℕ) (f g : ℂ⟦X⟧) :
    truncNormSum m (f * g) ≤ truncNormSum m f * truncNormSum m g := by
  unfold truncNormSum
  have hdisj : ((Finset.range (m + 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun n => Finset.HasAntidiagonal.antidiagonal n) := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxa hxb
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hxa hxb
    exact hab (hxa.symm.trans hxb)
  calc ∑ n ∈ Finset.range (m + 1), ‖coeff n (f * g)‖
      ≤ ∑ n ∈ Finset.range (m + 1), ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
          ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := by
        gcongr with n hn
        rw [coeff_mul]
        exact (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => norm_mul _ _))
    _ = ∑ x ∈ (Finset.range (m + 1)).biUnion (fun n => Finset.HasAntidiagonal.antidiagonal n),
          ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ x ∈ Finset.range (m + 1) ×ˢ Finset.range (m + 1), ‖coeff x.1 f‖ * ‖coeff x.2 g‖ := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          simp only [Finset.mem_biUnion, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hx
          obtain ⟨n, hn, hx⟩ := hx
          simp only [Finset.mem_product, Finset.mem_range]
          omega
        · intros; positivity
    _ = _ := by rw [Finset.sum_product, Finset.sum_mul_sum]

lemma norm_aeval_le_of_coeff_bound {f : Polynomial ℤ} {c : ℝ} (hc : ∀ i, |(f.coeff i : ℝ)| ≤ c)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Polynomial.aeval z f‖ ≤ (f.natDegree + 1) * c := by
  rw [Polynomial.aeval_eq_sum_range]
  calc _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), ‖f.coeff i • z ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), c := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [zsmul_eq_mul, norm_mul, norm_pow]
        calc _ ≤ |(f.coeff i : ℝ)| * 1 := by
              gcongr
              · simp [Complex.norm_intCast]
              · exact pow_le_one₀ (norm_nonneg _) hz
          _ ≤ c := by simpa using hc i
    _ = _ := by simp

noncomputable abbrev evalCoeffMap (u : ℂ) : (Polynomial ℤ)⟦X⟧ →+* ℂ⟦X⟧ :=
  PowerSeries.map (Polynomial.aeval u).toRingHom

lemma truncNormSum_nonneg (m : ℕ) (f : ℂ⟦X⟧) : 0 ≤ truncNormSum m f :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

lemma norm_coeff_le_truncNormSum {m n : ℕ} (h : n ≤ m) (f : ℂ⟦X⟧) :
    ‖coeff n f‖ ≤ truncNormSum m f :=
  Finset.single_le_sum (f := fun n => ‖coeff n f‖) (fun _ _ => norm_nonneg _)
    (show n ∈ Finset.range (m + 1) from Finset.mem_range.mpr (by omega))

lemma truncNormSum_add_le (m : ℕ) (f g : ℂ⟦X⟧) :
    truncNormSum m (f + g) ≤ truncNormSum m f + truncNormSum m g := by
  unfold truncNormSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => by rw [map_add]; exact norm_add_le _ _

lemma truncNormSum_C (m : ℕ) (a : ℂ) : truncNormSum m (C a) = ‖a‖ := by
  unfold truncNormSum
  rw [Finset.sum_eq_single 0]
  · simp
  · intro n _ hn; simp [coeff_C, hn]
  · intro h; simp at h

lemma truncNormSum_C_mul_X_le (m : ℕ) (a : ℂ) : truncNormSum m (C a * X) ≤ ‖a‖ := by
  unfold truncNormSum
  calc _ ≤ ∑ n ∈ Finset.range (m + 2), ‖coeff n (C a * X)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
          fun _ _ _ => norm_nonneg _
    _ = ‖coeff 1 (C a * X)‖ := by
        refine Finset.sum_eq_single_of_mem 1 (Finset.mem_range.mpr (by omega)) fun n _ hn => ?_
        simp [coeff_C_mul, coeff_X, hn]
    _ = ‖a‖ := by simp

lemma truncNormSum_one (m : ℕ) : truncNormSum m (1 : ℂ⟦X⟧) = 1 := by
  rw [← map_one (C (R := ℂ)), truncNormSum_C, norm_one]

lemma truncNormSum_pow_le (m : ℕ) (f : ℂ⟦X⟧) (k : ℕ) :
    truncNormSum m (f ^ k) ≤ truncNormSum m f ^ k := by
  induction k with
  | zero => simp [truncNormSum_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (truncNormSum_mul_le m _ _).trans
      (mul_le_mul_of_nonneg_right ih (truncNormSum_nonneg m f))

lemma one_le_factorialScale (n : ℕ) : 1 ≤ factorialScale n := by
  unfold factorialScale; have := Nat.factorial_pos (3 * n + 1); omega

lemma factorialScale_mono {n M : ℕ} (h : n ≤ M) : factorialScale n ≤ factorialScale M := by
  unfold factorialScale
  exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega))

lemma scaled_coeff_bound_le {n M : ℕ} (hn : n ≤ M) :
    (factorialScale M / factorialScale n) ^ (100 * n) * ((n + 1) * factorialScale n ^ (200 * n)) ≤
      (M + 1) * factorialScale M ^ (300 * M) := by
  have hc := one_le_factorialScale M
  calc _ ≤ factorialScale M ^ (100 * n) * ((M + 1) * factorialScale M ^ (200 * n)) := by
        gcongr
        all_goals first | exact Nat.div_le_self _ _ | omega | exact factorialScale_mono hn
    _ ≤ factorialScale M ^ (100 * M) * ((M + 1) * factorialScale M ^ (200 * M)) := by
        gcongr
    _ = (M + 1) * factorialScale M ^ (300 * M) := by ring_nf

theorem norm_auxMonomialCoeff_le (P : ℕ → Polynomial ℤ)
    (hPdeg : ∀ n, (P n).natDegree ≤ n)
    (hPCoeff2 : ∀ n i, ((P n).coeff i).natAbs ≤ factorialScale n ^ (200 * n))
    (M : ℕ) (j₀ : ℤ) (hjZero : |j₀| ≤ 1728) (D : ℕ) (k : ℕ × ℕ) (hkBound5 : k.1 ≤ D) (hkBound6 : k.2 ≤ D)
    (m : ℕ) (hm : m < M) (u : ℂ) (hu : ‖u‖ = 1) :
    ‖Polynomial.aeval u (auxMonomialCoeff P M j₀ k m)‖ ≤ (coeffHeightBound3 M : ℝ) ^ (2 * D) := by
  have hc1 : (1 : ℝ) ≤ factorialScale M := by exact_mod_cast one_le_factorialScale M
  have hc0 : (0 : ℝ) ≤ factorialScale M := zero_le_one.trans hc1
  have hPowerAux6 := pow_nonneg hc0 100
  have hcPowNonneg := pow_nonneg hc0 (300 * M)
  have hB1 : (1 : ℝ) ≤ coeffHeightBound3 M := by
    unfold coeffHeightBound3; push_cast; nlinarith
  have hj : ‖((j₀ : ℤ) : ℂ)‖ ≤ 1728 := by rw [Complex.norm_intCast]; exact_mod_cast hjZero
  have hg : ∀ a : ℤ, (Polynomial.aeval u).toRingHom (Polynomial.C a) = (a : ℂ) := by
    intro a; simp
  have h1 : truncNormSum m (evalCoeffMap u (C (Polynomial.C j₀) +
      C (Polynomial.C ((factorialScale M : ℤ) ^ 100)) * X)) ≤ coeffHeightBound3 M := by
    rw [map_add, map_mul, PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_X, hg, hg]
    calc _ ≤ _ := truncNormSum_add_le m _ _
      _ ≤ 1728 + (factorialScale M : ℝ) ^ 100 := by
          rw [truncNormSum_C]
          gcongr
          refine (truncNormSum_C_mul_X_le m _).trans (le_of_eq ?_)
          push_cast; rw [norm_pow, Complex.norm_natCast]
      _ ≤ coeffHeightBound3 M := by
          unfold coeffHeightBound3; push_cast; nlinarith
  have hPointwise : ∀ n ≤ m, ‖coeff n (evalCoeffMap u (scaledSeries P M))‖ ≤
      ((M + 1) * factorialScale M ^ (300 * M) : ℕ) := by
    intro n hn
    rw [PowerSeries.coeff_map, scaledSeries, coeff_mk]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, eq_intCast, Int.cast_natCast,
      norm_mul]
    have hPrimePowLe : ‖Polynomial.aeval u (P n)‖ ≤ (n + 1) * (factorialScale n ^ (200 * n) : ℕ) := by
      calc _ ≤ ((P n).natDegree + 1) * ((factorialScale n ^ (200 * n) : ℕ) : ℝ) :=
            norm_aeval_le_of_coeff_bound (fun i => by
              rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast hPCoeff2 n i) hu.le
        _ ≤ _ := by gcongr; exact_mod_cast hPdeg n
    calc _ ≤ (((factorialScale M / factorialScale n) ^ (100 * n) : ℕ) : ℝ) *
          ((n + 1) * (factorialScale n ^ (200 * n) : ℕ)) := by
          gcongr
          all_goals simp [map_natCast]
      _ ≤ _ := by exact_mod_cast scaled_coeff_bound_le (M := M) (n := n) (by omega)
  have h2 : truncNormSum m (evalCoeffMap u (C (Polynomial.C j₀) + scaledSeries P M)) ≤ coeffHeightBound3 M := by
    rw [map_add, PowerSeries.map_C, hg]
    calc _ ≤ _ := truncNormSum_add_le m _ _
      _ ≤ 1728 + ((M + 1) * ((M + 1) * factorialScale M ^ (300 * M) : ℕ) : ℝ) := by
          rw [truncNormSum_C]
          gcongr
          unfold truncNormSum
          calc _ ≤ ∑ n ∈ Finset.range (m + 1), (((M + 1) * factorialScale M ^ (300 * M) : ℕ) : ℝ) :=
                Finset.sum_le_sum fun n hn => hPointwise n (by simp at hn; omega)
            _ = (m + 1) * (((M + 1) * factorialScale M ^ (300 * M) : ℕ) : ℝ) := by simp
            _ ≤ _ := by gcongr
      _ ≤ coeffHeightBound3 M := by
          unfold coeffHeightBound3; push_cast; nlinarith
  have hF : Polynomial.aeval u (auxMonomialCoeff P M j₀ k m) =
      coeff m (evalCoeffMap u (auxMonomialSeries P M j₀ k)) := by
    rw [PowerSeries.coeff_map]; rfl
  rw [hF, auxMonomialSeries, map_mul (evalCoeffMap u), map_pow (evalCoeffMap u), map_pow (evalCoeffMap u)]
  calc _ ≤ truncNormSum m _ := norm_coeff_le_truncNormSum le_rfl _
    _ ≤ _ := truncNormSum_mul_le m _ _
    _ ≤ (coeffHeightBound3 M : ℝ) ^ k.1 * (coeffHeightBound3 M : ℝ) ^ k.2 := by
        gcongr
        · exact truncNormSum_nonneg _ _
        · exact (truncNormSum_pow_le m _ _).trans (pow_le_pow_left₀ (truncNormSum_nonneg _ _) h1 _)
        · exact (truncNormSum_pow_le m _ _).trans (pow_le_pow_left₀ (truncNormSum_nonneg _ _) h2 _)
    _ ≤ (coeffHeightBound3 M : ℝ) ^ D * (coeffHeightBound3 M : ℝ) ^ D := by
        gcongr
    _ = _ := by ring

theorem three_mul_height_pow_le_huge (M D : ℕ) (hM : M ≤ 10 ^ 16) (hD : D ≤ 10 ^ 9) :
    3 * coeffHeightBound3 M ^ (2 * D) ≤ 2 ^ 2 ^ 160 := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = 2 ^ 160 := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 3 * 10 ^ 16 + 1 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ, G = 300 * 10 ^ 16 := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℕ, W = 2 * 10 ^ 9 := ⟨_, rfl⟩
  rw [← hT]
  have hMN : 3 * M + 1 ≤ N := by omega
  have hFiveAux : 3 * M + 1 ≤ 2 ^ 55 := by omega
  have hf : (3 * M + 1).factorial ≤ 2 ^ (55 * N) := by
    calc (3 * M + 1).factorial ≤ (3 * M + 1) ^ (3 * M + 1) := Nat.factorial_le_pow _
      _ ≤ (2 ^ 55) ^ (3 * M + 1) := Nat.pow_le_pow_left hFiveAux _
      _ ≤ (2 ^ 55) ^ N := Nat.pow_le_pow_right (by positivity) hMN
      _ = 2 ^ (55 * N) := by rw [← pow_mul]
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 3 + 55 * N := ⟨_, rfl⟩
  have hc : factorialScale M ≤ 2 ^ E := by
    unfold factorialScale
    rw [hE, pow_add]
    have h6 : (6 : ℕ) ≤ 2 ^ 3 := by norm_num
    exact Nat.mul_le_mul h6 hf
  have hEBound : E * 100 ≤ E * G := Nat.mul_le_mul_left _ (by omega)
  have hTwoLeE : E * (300 * M) ≤ E * G := Nat.mul_le_mul_left _ (by omega)
  have t1 : factorialScale M ^ 100 ≤ 2 ^ (E * G) := by
    calc factorialScale M ^ 100 ≤ (2 ^ E) ^ 100 := Nat.pow_le_pow_left hc _
      _ = 2 ^ (E * 100) := by rw [← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hEBound
  have t2 : factorialScale M ^ (300 * M) ≤ 2 ^ (E * G) := by
    calc factorialScale M ^ (300 * M) ≤ (2 ^ E) ^ (300 * M) := Nat.pow_le_pow_left hc _
      _ = 2 ^ (E * (300 * M)) := by rw [← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hTwoLeE
  have hEstimate13 : (M + 1) ^ 2 ≤ 2 ^ 108 := by
    have hArith3 : M + 1 ≤ 2 ^ 54 := by omega
    calc (M + 1) ^ 2 ≤ (2 ^ 54) ^ 2 := Nat.pow_le_pow_left hArith3 2
      _ = 2 ^ 108 := by rw [← pow_mul]
  have zilber_pink_of_orthogonal_to_both : (1 : ℕ) ≤ 2 ^ (E * G) := Nat.one_le_two_pow
  have hB : coeffHeightBound3 M ≤ 2 ^ (E * G + 110) := by
    unfold coeffHeightBound3
    rw [pow_add]
    have all_statements_of_orthogonal_to_both : (M + 1) ^ 2 * factorialScale M ^ (300 * M) ≤ 2 ^ 108 * 2 ^ (E * G) :=
      Nat.mul_le_mul hEstimate13 t2
    generalize 2 ^ (E * G) = Y at t1 zilber_pink_of_orthogonal_to_both all_statements_of_orthogonal_to_both ⊢
    have hTwoPow108 : (2 : ℕ) ^ 108 = 324518553658426726783156020576256 := by norm_num
    have hEqAux3 : (2 : ℕ) ^ 110 = 1298074214633706907132624082305024 := by norm_num
    rw [hTwoPow108] at all_statements_of_orthogonal_to_both
    rw [hEqAux3]
    omega
  have hBoundD : 2 * D ≤ W := by omega
  have hExp : 2 + (E * G + 110) * W ≤ T := by
    rw [hT, hE, hN, hG, hW]; norm_num
  calc 3 * coeffHeightBound3 M ^ (2 * D) ≤ 2 ^ 2 * (2 ^ (E * G + 110)) ^ W := by
        have h3 : (3 : ℕ) ≤ 2 ^ 2 := by norm_num
        refine Nat.mul_le_mul h3 ?_
        calc coeffHeightBound3 M ^ (2 * D) ≤ (2 ^ (E * G + 110)) ^ (2 * D) :=
              Nat.pow_le_pow_left hB _
          _ ≤ _ := Nat.pow_le_pow_right (by positivity) hBoundD
    _ = 2 ^ (2 + (E * G + 110) * W) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) hExp

end ArithmeticResults.AuxiliaryPolynomialBounds
