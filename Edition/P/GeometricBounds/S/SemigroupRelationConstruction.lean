/- Reading edition
Constructs the unique semigroup relation for coprime monic pole orders using a
determinant-one coefficient matrix and proves specialization, derivative, and coefficient
bounds.
-/

import P.GeometricBounds.C.CellDecompositionStepInterfaces
import P.GeometricBounds.W.WeightedLaurentPolynomialEvaluation

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator
open ArithmeticCore.MilnorWood2.Genus2 LaurentFiltrations.WeightedLaurentEvaluation

variable {R : Type} [CommRing R]

private theorem aeval_coeff_zero_of_weight_lt {a b K : ℕ} {y z : R⸨X⸩} (hy : IsMonicPole a y) (hz : IsMonicPole b z)
    (H : MvPolynomial (Fin 2) R) (hH : ∀ m ∈ H.support, m 0 * a + m 1 * b < K) :
    ∀ n ≤ -(K : ℤ), (aeval ![y, z] H).coeff n = 0 := by
  intro n hn
  rw [coeff_aeval_pair_eq_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hlt : ((m 0 * a + m 1 * b : ℕ) : ℤ) < K := by exact_mod_cast hH m hm
  have hPoleMul := StandardFiltrationRing.is_monic_pole_mul5 (is_monic_pole_pow hy (m 0)) (is_monic_pole_pow hz (m 1))
  rw [hPoleMul.2 n (by linarith), mul_zero]

private theorem aeval_coeff_zero_of_mul_le {a b : ℕ} {y z : R⸨X⸩} (hy : IsMonicPole a y) (hz : IsMonicPole b z)
    {F : MvPolynomial (Fin 2) R} (hF : HasWeightedLeadingTerms a b F) : ∀ n : ℕ, a * b ≤ n → (aeval ![y, z] F).coeff (-(n : ℤ)) = 0 := by
  intro n hn
  set G := F - X 1 ^ a + X 0 ^ b with hG
  have hFG : F = X 1 ^ a - X 0 ^ b + G := by rw [hG]; ring
  have hab : ((a * b : ℕ) : ℤ) ≤ n := by exact_mod_cast hn
  have hCoeffZero := aeval_coeff_zero_of_weight_lt hy hz G (K := a * b) hF
  rw [hFG, map_add, map_sub, HahnSeries.coeff_add, HahnSeries.coeff_sub, hCoeffZero _ (by linarith)]
  simp only [map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hza := is_monic_pole_pow hz a
  have hyb : IsMonicPole (a * b) (y ^ b) := Nat.mul_comm b a ▸ is_monic_pole_pow hy b
  rcases eq_or_lt_of_le hn with h | h
  · subst h
    rw [hza.1, hyb.1, sub_self, add_zero]
  · have h' : ((a * b : ℕ) : ℤ) < n := by exact_mod_cast h
    rw [hza.2 _ (by linarith), hyb.2 _ (by linarith), sub_self, add_zero]

open Classical in
private def semigroupWeightsBelowProduct (a b : ℕ) : Finset ℕ :=
  (Finset.range (a * b)).filter fun n => ∃ m : Fin 2 →₀ ℕ, m 0 * a + m 1 * b = n

open Classical in
private def weightRepresentative (a b n : ℕ) : Fin 2 →₀ ℕ :=
  if h : ∃ m : Fin 2 →₀ ℕ, m 0 * a + m 1 * b = n then h.choose else 0

private theorem mem_semigroup_weights_below_product {a b n : ℕ} :
    n ∈ semigroupWeightsBelowProduct a b ↔ n < a * b ∧ ∃ m : Fin 2 →₀ ℕ, m 0 * a + m 1 * b = n := by
  simp only [semigroupWeightsBelowProduct, Finset.mem_filter, Finset.mem_range]

private theorem weight_representative_spec {a b n : ℕ} (hn : n ∈ semigroupWeightsBelowProduct a b) :
    weightRepresentative a b n 0 * a + weightRepresentative a b n 1 * b = n := by
  have h := (mem_semigroup_weights_below_product.1 hn).2
  unfold weightRepresentative
  split_ifs with h'
  · exact h'.choose_spec
  · exact absurd h h'

private def coeffMatrix12 (a b : ℕ) (y z : R⸨X⸩) : Matrix (semigroupWeightsBelowProduct a b) (semigroupWeightsBelowProduct a b) R :=
  Matrix.of fun q p => (y ^ weightRepresentative a b p 0 * z ^ weightRepresentative a b p 1).coeff (-((q : ℕ) : ℤ))

private def leadingDifferenceCoeffs (a b : ℕ) (y z : R⸨X⸩) : semigroupWeightsBelowProduct a b → R :=
  fun q => (z ^ a - y ^ b).coeff (-((q : ℕ) : ℤ))

private theorem semigroup_coeff_matrix_det_one {a b : ℕ} {y z : R⸨X⸩} (hy : IsMonicPole a y) (hz : IsMonicPole b z) :
    (coeffMatrix12 a b y z).det = 1 := by
  have hPoleMul : ∀ p : semigroupWeightsBelowProduct a b,
      IsMonicPole (p : ℕ) (y ^ weightRepresentative a b p 0 * z ^ weightRepresentative a b p 1) := by
    intro p
    have h := StandardFiltrationRing.is_monic_pole_mul5 (is_monic_pole_pow hy (weightRepresentative a b p 0))
      (is_monic_pole_pow hz (weightRepresentative a b p 1))
    rwa [weight_representative_spec p.2] at h
  rw [Matrix.det_of_isUpperTriangular]
  · exact Finset.prod_eq_one fun p _ => (hPoleMul p).1
  · intro q p hpq
    have h : (p : ℕ) < q := hpq
    exact (hPoleMul p).2 _ (by omega)

private def semigroupPolynomial (a b : ℕ) (y z : R⸨X⸩) : MvPolynomial (Fin 2) R :=
  X 1 ^ a - X 0 ^ b + ∑ p : semigroupWeightsBelowProduct a b,
    monomial (weightRepresentative a b p) (-(Matrix.mulVec (coeffMatrix12 a b y z).adjugate (leadingDifferenceCoeffs a b y z)) p)

private theorem semigroup_polynomial_spec {a b : ℕ} {y z : R⸨X⸩} (hy : IsMonicPole a y) (hz : IsMonicPole b z) :
    IsSemigroupRelation a b y z (semigroupPolynomial a b y z) := by
  set M := coeffMatrix12 a b y z with hM
  set r := leadingDifferenceCoeffs a b y z with hr
  set c := -(Matrix.mulVec M.adjugate r) with hc
  have hMulVec : Matrix.mulVec M c = -r := by
    rw [hc, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_adjugate, hM, semigroup_coeff_matrix_det_one hy hz, one_smul,
      Matrix.one_mulVec]
  have hmono : ∀ (m : Fin 2 →₀ ℕ) (d : R), aeval ![y, z] (monomial m d) = d • (y ^ m 0 * z ^ m 1) := by
    intro m d
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, HahnSeries.algebraMap_apply']
    simp
  have hEvalEq : aeval ![y, z] (semigroupPolynomial a b y z) =
      z ^ a - y ^ b + ∑ p : semigroupWeightsBelowProduct a b, c p • (y ^ weightRepresentative a b p 0 * z ^ weightRepresentative a b p 1) := by
    simp only [semigroupPolynomial, map_add, map_sub, map_pow, aeval_X, map_sum, hmono, hc, hM, hr]
    simp
  have hLeading4 : HasWeightedLeadingTerms a b (semigroupPolynomial a b y z) := by
    intro m hm
    have e : semigroupPolynomial a b y z - X 1 ^ a + X 0 ^ b =
        ∑ p : semigroupWeightsBelowProduct a b, monomial (weightRepresentative a b p) (c p) := by
      show X 1 ^ a - X 0 ^ b + (∑ p : semigroupWeightsBelowProduct a b, monomial (weightRepresentative a b p) (c p)) - X 1 ^ a + X 0 ^ b = _
      ring
    rw [e] at hm
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm)
    rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset hp), weight_representative_spec p.2]
    exact (mem_semigroup_weights_below_product.1 p.2).1
  refine ⟨hLeading4, fun i j => ?_⟩
  by_cases hn : i * a + j * b < a * b
  · have hq : i * a + j * b ∈ semigroupWeightsBelowProduct a b :=
      mem_semigroup_weights_below_product.2 ⟨hn, Finsupp.single 0 i + Finsupp.single 1 j, by simp⟩
    have h1 := congrFun hMulVec ⟨_, hq⟩
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, hM, hr, coeffMatrix12, leadingDifferenceCoeffs, Matrix.of_apply] at h1
    rw [hEvalEq, HahnSeries.coeff_add, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    rw [show (∑ p : semigroupWeightsBelowProduct a b, c p * (y ^ weightRepresentative a b p 0 * z ^ weightRepresentative a b p 1).coeff
        (-((i * a + j * b : ℕ) : ℤ))) = -(z ^ a - y ^ b).coeff (-((i * a + j * b : ℕ) : ℤ)) by
      rw [← h1]; exact Finset.sum_congr rfl fun p _ => mul_comm _ _]
    ring
  · exact aeval_coeff_zero_of_mul_le hy hz hLeading4 _ (not_lt.1 hn)

private theorem second_exp_lt_of_weight_lt {a b : ℕ} {m : Fin 2 →₀ ℕ} (h : m 0 * a + m 1 * b < a * b) : m 1 < a := by
  by_contra hc
  push Not at hc
  have : a * b ≤ m 1 * b := Nat.mul_le_mul_right b hc
  omega

private theorem semigroup_relation_unique {a b : ℕ} (hab : a.Coprime b) {y z : R⸨X⸩} (hy : IsMonicPole a y) (hz : IsMonicPole b z)
    {F F' : MvPolynomial (Fin 2) R} (hF : IsSemigroupRelation a b y z F) (hF' : IsSemigroupRelation a b y z F') : F = F' := by
  set D := F - F' with hD
  have key : D = (F - X 1 ^ a + X 0 ^ b) - (F' - X 1 ^ a + X 0 ^ b) := by rw [hD]; ring
  have affine_height_le_projection_add_const : ∀ m ∈ D.support, m 0 * a + m 1 * b < a * b := by
    intro m hm
    rw [key] at hm
    rcases Finset.mem_union.1 (MvPolynomial.support_sub _ _ _ hm) with h | h
    · exact hF.1 m h
    · exact hF'.1 m h
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) D.support :=
    (weight_inj_on_snd_lt hab).mono fun m hm => second_exp_lt_of_weight_lt (affine_height_le_projection_add_const m hm)
  by_contra hNonzero
  have hD0 : D ≠ 0 := sub_ne_zero.2 hNonzero
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup D.support
    (Finset.nonempty_of_ne_empty (by rwa [Ne, MvPolynomial.support_eq_empty]))
    (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b)
  have hDegBound := (aeval_coeff_at_weight_bound hy hz D
    (N := D.support.sup fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b)
    fun m' hm' => Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) hm').2
  have hCoeffVanish : (aeval ![y, z] D).coeff (-((m 0 * a + m 1 * b : ℕ) : ℤ)) = 0 := by
    rw [hD, map_sub, HahnSeries.coeff_sub, hF.2, hF'.2, sub_zero]
  rw [hmax] at hDegBound
  rw [hCoeffVanish, Finset.sum_eq_single_of_mem (s := D.support.filter fun m' : Fin 2 →₀ ℕ =>
    m' 0 * a + m' 1 * b = m 0 * a + m 1 * b) m (Finset.mem_filter.2 ⟨hm, rfl⟩)] at hDegBound
  · exact (MvPolynomial.mem_support_iff.1 hm) hDegBound.symm
  · intro m' hm' hNonzero
    exact absurd (hinj (Finset.mem_filter.1 hm').1 hm (Finset.mem_filter.1 hm').2) hNonzero

private theorem map_mul_coeff_of_initial_agreement {R' : Type} [CommRing R'] (ρ : R →+* R') {k l M : ℕ} {u v : R⸨X⸩}
    {u' v' : R'⸨X⸩} (hu : ∀ n < -(k : ℤ), u.coeff n = 0) (hWitness : ∀ n < -(l : ℤ), v.coeff n = 0)
    (hu' : ∀ n < -(k : ℤ), u'.coeff n = 0) (hv' : ∀ n < -(l : ℤ), v'.coeff n = 0)
    (hu5 : ∀ w ≤ M, u'.coeff ((w : ℤ) - k) = ρ (u.coeff ((w : ℤ) - k)))
    (hv2 : ∀ w ≤ M, v'.coeff ((w : ℤ) - l) = ρ (v.coeff ((w : ℤ) - l))) :
    ∀ w ≤ M, (u' * v').coeff ((w : ℤ) - (k + l : ℕ)) = ρ ((u * v).coeff ((w : ℤ) - (k + l : ℕ))) := by
  intro w hw
  rw [shifted_mul_coeff_eq_sum hu' hv' w, shifted_mul_coeff_eq_sum hu hWitness w, map_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [map_mul, hu5 _ (by omega), hv2 _ (by omega)]

private theorem map_pow_coeff_of_initial_agreement {R' : Type} [CommRing R'] (ρ : R →+* R') {a M : ℕ} {y : R⸨X⸩} {y' : R'⸨X⸩}
    (hy : IsMonicPole a y) (hy' : IsMonicPole a y') (h : ∀ w ≤ M, y'.coeff ((w : ℤ) - a) = ρ (y.coeff ((w : ℤ) - a)))
    (n : ℕ) : ∀ w ≤ M, (y' ^ n).coeff ((w : ℤ) - (n * a : ℕ)) = ρ ((y ^ n).coeff ((w : ℤ) - (n * a : ℕ))) := by
  induction n with
  | zero =>
    intro w _
    rw [pow_zero, pow_zero, HahnSeries.coeff_one, HahnSeries.coeff_one]
    split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact map_mul_coeff_of_initial_agreement ρ (is_monic_pole_pow hy n).2 hy.2 (is_monic_pole_pow hy' n).2 hy'.2 ih h

private theorem support_weight_le_product {a b : ℕ} {F : MvPolynomial (Fin 2) R} (hF : HasWeightedLeadingTerms a b F) :
    ∀ m ∈ F.support, m 0 * a + m 1 * b ≤ a * b := by
  intro m hm
  by_contra hlt
  push Not at hlt
  have hG : m ∉ (F - X 1 ^ a + X 0 ^ b).support := fun h => by have := hF m h; omega
  rw [MvPolynomial.notMem_support_iff] at hG
  have h1 : Finsupp.single 1 a ≠ m := by
    rintro rfl
    simp at hlt
  have h0 : Finsupp.single 0 b ≠ m := by
    rintro rfl
    simp [mul_comm] at hlt
  rw [MvPolynomial.mem_support_iff] at hm
  exact hm (by simpa [coeff_X_pow, h1, h0] using hG)

private theorem semigroup_relation_map_of_agreement {a b : ℕ} {y z : R⸨X⸩} (hy : IsMonicPole a y) (hz : IsMonicPole b z)
    {F : MvPolynomial (Fin 2) R} (hF : IsSemigroupRelation a b y z F) {R' : Type} [CommRing R'] (ρ : R →+* R')
    (y' z' : R'⸨X⸩) (hy' : IsMonicPole a y') (hz' : IsMonicPole b z')
    (h : ∀ w ≤ a * b, y'.coeff ((w : ℤ) - a) = ρ (y.coeff ((w : ℤ) - a)) ∧
      z'.coeff ((w : ℤ) - b) = ρ (z.coeff ((w : ℤ) - b))) :
    IsSemigroupRelation a b y' z' (map ρ F) := by
  have hLeading4 : HasWeightedLeadingTerms a b (map ρ F) := by
    intro m hm
    have e : map ρ F - X 1 ^ a + X 0 ^ b = map ρ (F - X 1 ^ a + X 0 ^ b) := by simp
    rw [e] at hm
    exact hF.1 m (MvPolynomial.support_map_subset _ _ hm)
  refine ⟨hLeading4, fun i j => ?_⟩
  set n := i * a + j * b with hn
  by_cases hnab : a * b ≤ n
  · exact aeval_coeff_zero_of_mul_le hy' hz' hLeading4 n hnab
  have hle := support_weight_le_product hF.1
  have hMonCoeff : ∀ m ∈ F.support, (y' ^ m 0 * z' ^ m 1).coeff (-(n : ℤ)) =
      ρ ((y ^ m 0 * z ^ m 1).coeff (-(n : ℤ))) := by
    intro m hm
    have hk := hle m hm
    have hPoleMul := StandardFiltrationRing.is_monic_pole_mul5 (is_monic_pole_pow hy (m 0)) (is_monic_pole_pow hz (m 1))
    have hPoleMul2 := StandardFiltrationRing.is_monic_pole_mul5 (is_monic_pole_pow hy' (m 0)) (is_monic_pole_pow hz' (m 1))
    by_cases hnk : m 0 * a + m 1 * b < n
    · rw [hPoleMul.2 _ (by omega), hPoleMul2.2 _ (by omega), map_zero]
    · have hw := map_mul_coeff_of_initial_agreement ρ (is_monic_pole_pow hy (m 0)).2 (is_monic_pole_pow hz (m 1)).2 (is_monic_pole_pow hy' (m 0)).2
        (is_monic_pole_pow hz' (m 1)).2 (map_pow_coeff_of_initial_agreement ρ hy hy' (fun w hw => (h w hw).1) (m 0))
        (map_pow_coeff_of_initial_agreement ρ hz hz' (fun w hw => (h w hw).2) (m 1)) (m 0 * a + m 1 * b - n) (by omega)
      have e : ((m 0 * a + m 1 * b - n : ℕ) : ℤ) - ((m 0 * a + m 1 * b : ℕ) : ℤ) = -(n : ℤ) := by
        push_cast [Nat.cast_sub (not_lt.1 hnk)]
        ring
      rw [e] at hw
      exact hw
  rw [coeff_aeval_pair_eq_sum, Finset.sum_subset (MvPolynomial.support_map_subset ρ F)]
  · rw [← map_zero ρ, ← hF.2 i j, coeff_aeval_pair_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [MvPolynomial.coeff_map, hMonCoeff m hm, map_mul]
  · intro m _ hm
    rw [MvPolynomial.notMem_support_iff.1 hm, zero_mul]

private theorem scaled_pderiv_monic_pole {a b : ℕ} {y z : R⸨X⸩} (hy : IsMonicPole a y) (hz : IsMonicPole b z)
    {F : MvPolynomial (Fin 2) R} (hF : HasWeightedLeadingTerms a b F) (t : R) (ht : a * t = 1) :
    IsMonicPole ((a - 1) * b) (t • aeval ![y, z] (pderiv 1 F)) := by
  set G := F - X 1 ^ a + X 0 ^ b with hG
  have hFG : F = X 1 ^ a - X 0 ^ b + G := by rw [hG]; ring
  have hd : pderiv 1 F = C (a : R) * X 1 ^ (a - 1) + pderiv 1 G := by
    rw [hFG, map_add, map_sub, pderiv_pow, pderiv_pow, pderiv_X_self, pderiv_X_of_ne (by decide)]
    simp
  have hsupp : ∀ m ∈ (pderiv 1 G).support, m 0 * a + m 1 * b < (a - 1) * b := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
    have hm' : m + Finsupp.single 1 1 ∈ G.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h
      rw [h, zero_mul] at hm
      exact hm rfl
    have h1 := hF _ hm'
    simp only [Finsupp.add_apply, Finsupp.single_apply] at h1
    simp at h1
    rw [Nat.sub_mul, one_mul]
    have : m 0 * a + m 1 * b + b < a * b := by linarith
    omega
  have hE := aeval_coeff_zero_of_weight_lt hy hz (pderiv 1 G) hsupp
  have hPoleZ := is_monic_pole_pow hz (a - 1)
  have hDerivEq : aeval ![y, z] (pderiv 1 F) =
      HahnSeries.single 0 (a : R) * z ^ (a - 1) + aeval ![y, z] (pderiv 1 G) := by
    rw [hd, map_add, map_mul, aeval_C, map_pow, aeval_X, algebraMap_eq_single_zero]
    rfl
  refine ⟨?_, fun n hn => ?_⟩
  · rw [hDerivEq, HahnSeries.coeff_smul, HahnSeries.coeff_add, HahnSeries.coeff_single_mul, sub_zero,
      hE _ le_rfl, hPoleZ.1]
    simp [mul_comm t, ht]
  · rw [hDerivEq, HahnSeries.coeff_smul, HahnSeries.coeff_add, HahnSeries.coeff_single_mul, sub_zero,
      hE _ hn.le, hPoleZ.2 _ hn]
    simp

private theorem ex_monotone3 {x y : ℕ} (h : x ≤ y) : ex x ≤ ex y := by
  unfold ex
  calc (x + 2) ^ (x + 2) ≤ (y + 2) ^ (x + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (y + 2) ^ (y + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem relation_bound_le_pow_ex_three (s : ℕ) :
    2 + s * (s * (2 ^ ex (2 ^ (s + 1) * (s + 1) * (2 ^ (s + 1) * (s + 1) + 1)) *
      2 ^ (2 ^ (s + 1) * (s + 1) * (2 ^ (s + 1) * (s + 1) + 1) + 1))) ≤ 2 ^ ex^[3] s := by
  set S := 2 ^ (s + 1) * (s + 1) with hS
  set E := S * (S + 1) with hE
  have hS2 : 2 * (s + 1) ≤ S := Nat.mul_le_mul_right _ (by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
  have hSE : S ≤ E := Nat.le_mul_of_pos_right _ (by omega)
  have hSLe : S ≤ ex s := by
    unfold ex
    calc S ≤ (s + 2) ^ (s + 1) * (s + 2) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)
      _ = (s + 2) ^ (s + 2) := by ring
  have hSuccELe : E + 1 ≤ ex (ex s) := by
    have h1 : E + 1 ≤ (ex s + 2) ^ 2 := by
      have : S + 1 ≤ ex s + 2 := by omega
      calc E + 1 ≤ (S + 1) ^ 2 := by rw [hE]; nlinarith
        _ ≤ (ex s + 2) ^ 2 := Nat.pow_le_pow_left this _
    exact h1.trans (by unfold ex; exact Nat.pow_le_pow_right (by omega) (by omega))
  have hExLe : ex (E + 1) ≤ ex^[3] s := ex_monotone3 hSuccELe
  set X := ex E with hX
  have hX2 : E + 2 ≤ X := by
    rw [hX]; unfold ex
    calc E + 2 = (E + 2) ^ 1 := (pow_one _).symm
      _ ≤ (E + 2) ^ (E + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hMulXLe : (E + 3) * X ≤ ex (E + 1) := by
    rw [hX]; unfold ex
    calc (E + 3) * (E + 2) ^ (E + 2) ≤ (E + 3) * (E + 3) ^ (E + 2) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (E + 1 + 2) ^ (E + 1 + 2) := by ring
  have hSumLe : X + E + 1 + (2 * s + 1) ≤ ex^[3] s := by
    refine le_trans ?_ (hMulXLe.trans hExLe)
    nlinarith
  have hsq : 2 + s * s ≤ 2 ^ (2 * s + 1) := by
    have h1 : s < 2 ^ s := Nat.lt_two_pow_self
    have h2 : s * s < 2 ^ s * 2 ^ s := Nat.mul_lt_mul'' h1 h1
    have h3 : 2 ^ (2 * s + 1) = 2 * (2 ^ s * 2 ^ s) := by ring
    omega
  calc 2 + s * (s * (2 ^ X * 2 ^ (E + 1))) ≤ (2 + s * s) * 2 ^ (X + E + 1) := by
        have e : (2 : ℕ) ^ (X + E + 1) = 2 ^ X * 2 ^ (E + 1) := by rw [← pow_add, add_assoc]
        rw [e]
        have : 1 ≤ 2 ^ X * 2 ^ (E + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
        nlinarith
    _ ≤ 2 ^ (2 * s + 1) * 2 ^ (X + E + 1) := Nat.mul_le_mul_right _ hsq
    _ = 2 ^ (X + E + 1 + (2 * s + 1)) := by ring
    _ ≤ 2 ^ ex^[3] s := Nat.pow_le_pow_right (by norm_num) hSumLe

private theorem seminorm_sum_le2 (ν : RingSeminorm R) {ι : Type} (A : Finset ι) (f : ι → R) :
    ν (∑ i ∈ A, f i) ≤ ∑ i ∈ A, ν (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert i A hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (map_add_le_add ν _ _).trans (by linarith)

private theorem semigroup_polynomial_coeff_bound (hHeightScale4 : SeminormBoundRules) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {y z : R⸨X⸩}
    (ν : RingSeminorm R) (s : ℕ) (hν : ν 1 ≤ 1) (hBoundE2 : HasBoundedCoeffs ν s y) (hzs : HasBoundedCoeffs ν s z) (hs : a * b ≤ s) (m : Fin 2 →₀ ℕ) :
    ν ((semigroupPolynomial a b y z).coeff m) ≤ 2 ^ ex^[3] s := by
  obtain ⟨hSingle, hSeriesAdd, -, -, hSeriesMul⟩ := hHeightScale4 R ν hν
  set S := 2 ^ (s + 1) * (s + 1) with hS4
  set E := S * (S + 1) with hEEq
  have hsS : s ≤ S := le_trans (Nat.le_succ s) (Nat.le_mul_of_pos_left _ (by positivity))
  have hSE : S ≤ E := Nat.le_mul_of_pos_right _ (by omega)
  have hMul : ∀ (T : ℕ) (u v : R⸨X⸩), s ≤ T → HasBoundedCoeffs ν s u → HasBoundedCoeffs ν T v → HasBoundedCoeffs ν (2 * T + 1) (u * v) :=
    fun T u v hT hu hWitness => (hSeriesAdd T u ((hSeriesAdd s u hu).1 T hT)).2.2.2.2.1 v hWitness
  have hOne : HasBoundedCoeffs ν s (1 : R⸨X⸩) := by
    have h := hSingle s 0 1 (by omega) (hν.trans (one_le_pow₀ (by norm_num)))
    simpa using h
  have hArith : ∀ k, 2 * (2 ^ k * (s + 1) - 1) + 1 = 2 ^ (k + 1) * (s + 1) - 1 := by
    intro k
    have h1 : 1 ≤ 2 ^ k * (s + 1) := Nat.mul_pos (Nat.two_pow_pos k) (by omega)
    have h2 : 2 ^ (k + 1) * (s + 1) = 2 * (2 ^ k * (s + 1)) := by ring
    omega
  have hle : ∀ k, s ≤ 2 ^ k * (s + 1) - 1 := by
    intro k
    have : s + 1 ≤ 2 ^ k * (s + 1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)
    omega
  have hPowZ : ∀ j, HasBoundedCoeffs ν (2 ^ j * (s + 1) - 1) (z ^ j) := by
    intro j
    induction j with
    | zero => simpa using hOne
    | succ j ih =>
      rw [← hArith, pow_succ']
      exact hMul _ _ _ (hle j) hzs ih
  have hPowYZ : ∀ i j, HasBoundedCoeffs ν (2 ^ (i + j) * (s + 1) - 1) (y ^ i * z ^ j) := by
    intro i j
    induction i with
    | zero => simpa using hPowZ j
    | succ i ih =>
      rw [show i + 1 + j = i + j + 1 by ring, ← hArith, pow_succ', mul_assoc]
      exact hMul _ _ _ (hle (i + j)) hBoundE2 ih
  have hmono : ∀ i j, i + j ≤ s + 1 → HasBoundedCoeffs ν S (y ^ i * z ^ j) := by
    intro i j hij
    refine (hSeriesAdd _ _ (hPowYZ i j)).1 S ?_
    have : 2 ^ (i + j) ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by norm_num) hij
    have : 2 ^ (i + j) * (s + 1) ≤ S := Nat.mul_le_mul_right _ this
    omega
  have hCoeffBound : ∀ u : R⸨X⸩, HasBoundedCoeffs ν S u → ∀ q : ℕ, q ≤ S → ν (u.coeff (-(q : ℤ))) ≤ 2 ^ E := by
    intro u hu q hq
    have h := hu.2 (S - q)
    rw [show ((S - q : ℕ) : ℤ) - S = -(q : ℤ) by push_cast [Nat.cast_sub hq]; ring] at h
    refine h.trans (pow_le_pow_right₀ (by norm_num) ?_)
    exact Nat.mul_le_mul_left _ (by omega)
  have affine_height_le_projection_add_const : ∀ p : semigroupWeightsBelowProduct a b, (p : ℕ) < a * b := fun p => (mem_semigroup_weights_below_product.1 p.2).1
  have hM : ∀ q p, ν (coeffMatrix12 a b y z q p) ≤ 2 ^ E := by
    intro q p
    have hw := weight_representative_spec p.2
    have h0 : weightRepresentative a b p 0 ≤ weightRepresentative a b p 0 * a := Nat.le_mul_of_pos_right _ ha
    have h1 : weightRepresentative a b p 1 ≤ weightRepresentative a b p 1 * b := Nat.le_mul_of_pos_right _ hb
    have := affine_height_le_projection_add_const p
    have := affine_height_le_projection_add_const q
    exact hCoeffBound _ (hmono _ _ (by omega)) q (by omega)
  have haS : a ≤ s := le_trans (Nat.le_mul_of_pos_right _ hb) hs
  have hbLe : b ≤ s := le_trans (Nat.le_mul_of_pos_left _ ha) hs
  have hr : ∀ q, ν (leadingDifferenceCoeffs a b y z q) ≤ 2 ^ (E + 1) := by
    intro q
    have := affine_height_le_projection_add_const q
    have hz' : HasBoundedCoeffs ν S (z ^ a) := by simpa using hmono 0 a (by omega)
    have hy' : HasBoundedCoeffs ν S (y ^ b) := by simpa using hmono b 0 (by omega)
    simp only [leadingDifferenceCoeffs, HahnSeries.coeff_sub]
    refine (map_sub_le_add ν _ _).trans ?_
    rw [pow_succ]
    linarith [hCoeffBound _ hz' q (by omega), hCoeffBound _ hy' q (by omega)]
  have hcard : Fintype.card (semigroupWeightsBelowProduct a b) ≤ s := by
    rw [Fintype.card_coe]
    refine (Finset.card_le_card fun n hn => Finset.mem_range.2 (mem_semigroup_weights_below_product.1 hn).1).trans ?_
    simpa using hs
  have hadj := (hSeriesMul (semigroupWeightsBelowProduct a b) (coeffMatrix12 a b y z) E (hcard.trans (hsS.trans hSE)) hM).2
  set c := -(Matrix.mulVec (coeffMatrix12 a b y z).adjugate (leadingDifferenceCoeffs a b y z)) with hc
  have hcb : ∀ p, ν (c p) ≤ s * (2 ^ ex E * 2 ^ (E + 1)) := by
    intro p
    rw [hc, Pi.neg_apply, map_neg_eq_map]
    simp only [Matrix.mulVec, dotProduct]
    refine (seminorm_sum_le2 ν _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ ex E * 2 ^ (E + 1)) fun q _ => ?_).trans ?_
    · exact (map_mul_le_mul ν _ _).trans (mul_le_mul (hadj p q) (hr q) (apply_nonneg ν _) (by positivity))
    · rw [nsmul_eq_mul, Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hX : ∀ (i : Fin 2) (n : ℕ), ν ((X i ^ n : MvPolynomial (Fin 2) R).coeff m) ≤ 1 := by
    intro i n
    rw [coeff_X_pow]
    split_ifs
    · exact hν
    · simp
  have hF : (semigroupPolynomial a b y z).coeff m = ((X 1 ^ a : MvPolynomial (Fin 2) R).coeff m -
      (X 0 ^ b : MvPolynomial (Fin 2) R).coeff m) + ∑ p : semigroupWeightsBelowProduct a b, (monomial (weightRepresentative a b p) (c p)).coeff m := by
    rw [semigroupPolynomial, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sub, coeff_sum]
    rfl
  have hsum : ν (∑ p : semigroupWeightsBelowProduct a b, (monomial (weightRepresentative a b p) (c p)).coeff m) ≤
      s * (s * (2 ^ ex E * 2 ^ (E + 1))) := by
    refine (seminorm_sum_le2 ν _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ((s : ℝ) * (2 ^ ex E * 2 ^ (E + 1))) fun p _ => ?_).trans ?_
    · rw [coeff_monomial]
      split_ifs
      · exact hcb p
      · simp only [map_zero]; positivity
    · rw [nsmul_eq_mul, Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hnum : (2 : ℝ) + s * (s * (2 ^ ex E * 2 ^ (E + 1))) ≤ 2 ^ ex^[3] s := by
    exact_mod_cast relation_bound_le_pow_ex_three s
  rw [hF]
  refine le_trans ?_ hnum
  refine (map_add_le_add ν _ _).trans (add_le_add ?_ hsum)
  refine (map_sub_le_add ν _ _).trans ?_
  linarith [hX 1 a, hX 0 b]

theorem semigroup_relations_of_height_bounds : HeightToPairRelation := by
  intro hHeightScale4 R _ a b y z ha hb hab hy hz
  refine ⟨⟨semigroupPolynomial a b y z, semigroup_polynomial_spec hy hz,
    fun F hF => semigroup_relation_unique hab hy hz hF (semigroup_polynomial_spec hy hz)⟩, fun F hF => ?_⟩
  obtain rfl := semigroup_relation_unique hab hy hz hF (semigroup_polynomial_spec hy hz)
  refine ⟨fun R' _ ρ y' z' hy' hz' h => semigroup_relation_map_of_agreement hy hz hF ρ y' z' hy' hz' h,
    fun t ht => scaled_pderiv_monic_pole hy hz hF.1 t ht, fun ν s hν hBoundE2 hzs hs m => ?_⟩
  exact semigroup_polynomial_coeff_bound hHeightScale4 ha hb ν s hν hBoundE2 hzs hs m

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator
