/- Reading edition
Proves the degree-reduction step by expressing p-th powers of sums as sums of p-th powers
plus a multiple of p, producing a lower-degree polynomial with small value.
-/

module
public import P.AbelianHeights.D.DualDerivationAndDegreeReduction

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual.GaussValuationFrame
open MvPolynomial
open scoped NNReal

private theorem sum_pow_prime_eq_add_mul {R ι : Type} [CommRing R] {p : ℕ} (hp : p.Prime) (s : Finset ι)
    (y : ι → R) : ∃ r, (∑ i ∈ s, y i) ^ p = ∑ i ∈ s, y i ^ p + p * r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp [zero_pow hp.ne_zero]⟩
  | insert a s ha ih =>
    obtain ⟨r₁, hr₁⟩ := ih
    obtain ⟨r₂, hr₂⟩ := exists_add_pow_prime_eq hp (y a) (∑ i ∈ s, y i)
    refine ⟨r₁ + y a * (∑ i ∈ s, y i) * r₂, ?_⟩
    rw [Finset.sum_insert ha, Finset.sum_insert ha, hr₂, hr₁]
    ring

public theorem degree_reduction_holds2 : degreeReductionStep := by
  intro F _ _ s v g T P hconst hT hFrob hCoeffBound hunit hLogHeightDiv hHomogenize hP
  classical
  have hp : s.p.Prime := s.prime
  have hvp : v (s.p : F) < 1 := by
    have h := hconst (s.p : AlgebraicNumbers3)
    rw [map_natCast] at h
    rw [h]
    exact s.lt
  have hmono : ∀ (m : Fin g →₀ ℕ) (a : AlgebraicNumbers3), v (aeval T (monomial m a)) ≤ s.v a := by
    intro m a
    rw [aeval_monomial, map_mul, hconst, Finsupp.prod, map_prod]
    calc s.v a * ∏ i ∈ m.support, v (T i ^ m i) ≤ s.v a * 1 := by
          gcongr
          exact Finset.prod_le_one' fun i _ => by rw [map_pow]; exact pow_le_one' (hT i) _
      _ = s.v a := mul_one _
  choose N hN hNfSpec2 using fun m => hFrob (P.coeff m) (hCoeffBound m)
  set p := s.p with hpDef
  let e : (Fin g →₀ ℕ) → AlgebraicNumbers3 := fun m => P.coeff m ^ p ^ (N m - 1)
  have hEPow : ∀ m, e m ^ p = P.coeff m ^ p ^ N m := fun m => by
    simp only [e]
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (hN m)]
  have hValLeOne : ∀ m, s.v (e m) ≤ 1 := fun m => by
    simp only [e]
    rw [map_pow]
    exact pow_le_one' (hCoeffBound m) _
  let U := P.support.filter fun m => s.v (P.coeff m) = 1
  let divByP : (Fin g →₀ ℕ) → (Fin g →₀ ℕ) := fun m => Finsupp.mapRange (· / p) (Nat.zero_div p) m
  have hPSmulCells : ∀ m ∈ U, p • divByP m = m := by
    intro m hm
    have hm' := (Finset.mem_filter.1 hm).2
    ext j
    simp only [divByP, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
    exact Nat.mul_div_cancel' (hLogHeightDiv m hm' j)
  have hinj : ∀ m ∈ U, ∀ m' ∈ U, divByP m = divByP m' → m = m' := by
    intro m hm m' hm' h
    rw [← hPSmulCells m hm, ← hPSmulCells m' hm', h]
  let Q : MvPolynomial (Fin g) AlgebraicNumbers3 := ∑ m ∈ U, monomial (divByP m) (e m)
  have hCoeffSum : ∀ m', Q.coeff m' = ∑ m ∈ U, if divByP m = m' then e m else 0 := by
    intro m'
    simp only [Q, coeff_sum, coeff_monomial]
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · intro m'
    rw [hCoeffSum]
    refine s.v.map_sum_le fun m _ => ?_
    split_ifs
    · exact hValLeOne m
    · rw [map_zero]
      exact zero_le_one
  · obtain ⟨m₀, hm₀⟩ := hunit
    have hm0Mem : m₀ ∈ U := Finset.mem_filter.2
      ⟨mem_support_iff.2 fun h => by rw [h, map_zero] at hm₀; exact zero_ne_one hm₀, hm₀⟩
    refine ⟨divByP m₀, ?_⟩
    rw [hCoeffSum, Finset.sum_eq_single m₀ (fun m hm hmNe => if_neg fun h => hmNe (hinj m hm m₀ hm0Mem h))
      (fun h => absurd hm0Mem h), if_pos rfl]
    simp only [e]
    rw [map_pow, hm₀, one_pow]
  · refine lt_of_le_of_lt (totalDegree_finsetSum _ _) ?_
    rw [Finset.sup_lt_iff (by simpa using hHomogenize)]
    intro m hm
    refine lt_of_le_of_lt (totalDegree_monomial_le _ _) ?_
    have hDegLe : (m.sum fun _ e => e) ≤ P.totalDegree := le_totalDegree (Finset.mem_filter.1 hm).1
    have hsum : ∑ j, m j = p * ∑ j, (m j / p) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => (Nat.mul_div_cancel' (hLogHeightDiv m (Finset.mem_filter.1 hm).2 j)).symm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hDegLe
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    simp only [divByP, Finsupp.mapRange_apply, id]
    have h2 : 2 ≤ p := hp.two_le
    by_contra hcon
    push_neg at hcon
    nlinarith
  · have hMonoValLe : ∀ m, v (aeval T (monomial (divByP m) (e m))) ≤ 1 := fun m => (hmono _ _).trans (hValLeOne m)
    let y : (Fin g →₀ ℕ) → v.integer := fun m => ⟨aeval T (monomial (divByP m) (e m)), hMonoValLe m⟩
    obtain ⟨r, hr⟩ := sum_pow_prime_eq_add_mul hp U y
    have hr' : (aeval T Q) ^ p = ∑ m ∈ U, aeval T (monomial (divByP m) (e m)) ^ p + p * (r : F) := by
      have h := congrArg Subtype.val hr
      push_cast at h
      rw [show aeval T Q = ∑ m ∈ U, aeval T (monomial (divByP m) (e m)) from map_sum _ _ _]
      exact h
    have hEvalMonomialPow : ∀ m ∈ U, aeval T (monomial (divByP m) (e m)) ^ p = aeval T (monomial m (e m ^ p)) := by
      intro m hm
      rw [← map_pow, monomial_pow, hPSmulCells m hm]
    have hAevalSplit : aeval T P = ∑ m ∈ U, aeval T (monomial m (P.coeff m)) +
        ∑ m ∈ P.support.filter (fun m => ¬ s.v (P.coeff m) = 1), aeval T (monomial m (P.coeff m)) := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum, Finset.sum_filter_add_sum_filter_not]
    have hdiff : aeval T Q ^ p = aeval T P + ((∑ m ∈ U, aeval T (monomial m (e m ^ p - P.coeff m)) +
        -∑ m ∈ P.support.filter (fun m => ¬ s.v (P.coeff m) = 1), aeval T (monomial m (P.coeff m))) +
        p * (r : F)) := by
      rw [hr', hAevalSplit, Finset.sum_congr rfl hEvalMonomialPow]
      simp only [map_sub, Finset.sum_sub_distrib]
      ring
    have hlt : v (aeval T Q ^ p) < 1 := by
      rw [hdiff]
      refine v.map_add_lt hP (v.map_add_lt (v.map_add_lt ?_ ?_) ?_)
      · refine v.map_sum_lt one_ne_zero fun m _ => lt_of_le_of_lt (hmono _ _) ?_
        rw [hEPow]
        exact hNfSpec2 m
      · rw [Valuation.map_neg]
        refine v.map_sum_lt one_ne_zero fun m hm => lt_of_le_of_lt (hmono _ _) ?_
        exact lt_of_le_of_ne (hCoeffBound m) (Finset.mem_filter.1 hm).2
      · rw [map_mul]
        calc v (p : F) * v (r : F) ≤ v (p : F) * 1 := by gcongr; exact r.2
          _ < 1 := by rw [mul_one]; exact hvp
    rw [map_pow] at hlt
    by_contra h
    push_neg at h
    exact absurd hlt (not_lt.2 (one_le_pow₀ h))

end ArithmeticCore.AbelianHeights2.Dual.GaussValuationFrame
