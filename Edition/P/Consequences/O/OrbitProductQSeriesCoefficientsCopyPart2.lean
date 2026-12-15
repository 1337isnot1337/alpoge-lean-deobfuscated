/- Reading edition
Duplicate excerpt expressing coefficients of permutation orbit products of q-series
through powers of the j-series, using a variant holomorphic q-expansion predicate.
-/

module
public import P.Consequences.O.OrbitPolynomialTruncationCongruence
public import P.Consequences.F.FrickeFunctionStatementsDuplicatePart2
public import P.Consequences.S.ShiftedQExpansionsAndTorsionSeriesPart3
import P.Consequences.Q.QPowerSeriesExpansionAlgebraPart3
import P.Consequences.A.AnalyticityAndUniquenessOfQSeriesPart3

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane

section CoordinateLinearActions

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]

omit [DecidableEq ι] in
private lemma map_orbitProduct {S : Type} [CommRing S] (φ : R →+* S)
    (E : Finset (Equiv.Perm ι)) (y : ι → R) :
    MvPolynomial.map φ (permutationProductPolynomial E y) = permutationProductPolynomial E (φ ∘ y) := by
  simp [permutationProductPolynomial, map_prod, map_sub, map_sum, map_mul]

private lemma orbitProduct_insert {E : Finset (Equiv.Perm ι)} {e : Equiv.Perm ι} (he : e ∉ E)
    (y : ι → R) : permutationProductPolynomial (insert e E) y =
      (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (y (e a))) *
        permutationProductPolynomial E y := by
  unfold permutationProductPolynomial
  rw [Finset.prod_insert he]

private lemma coeff_linear_factor_mul (y : ι → R) (e : Equiv.Perm ι)
    (Q : MvPolynomial (Option ι) R) (m : Option ι →₀ ℕ) :
    ((MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (y (e a))) * Q).coeff m =
      (if none ∈ m.support then Q.coeff (m - Finsupp.single none 1) else 0) -
        ∑ a, y (e a) * (if some a ∈ m.support then Q.coeff (m - Finsupp.single (some a) 1)
          else 0) := by
  rw [sub_mul, MvPolynomial.coeff_sub, MvPolynomial.coeff_X_mul', Finset.sum_mul,
    MvPolynomial.coeff_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm (MvPolynomial.X _) (MvPolynomial.C _), mul_assoc, MvPolynomial.coeff_C_mul,
    MvPolynomial.coeff_X_mul']

private lemma orbitProduct_coeff_eq_zero_of_lt (E : Finset (Equiv.Perm ι)) (y : ι → R)
    (m : Option ι →₀ ℕ) (hm : E.card < m none) : (permutationProductPolynomial E y).coeff m = 0 := by
  induction E using Finset.induction_on generalizing m with
  | empty =>
    have hm0 : m ≠ 0 := fun h => by simp [h] at hm
    simp [permutationProductPolynomial, MvPolynomial.coeff_one, Ne.symm hm0]
  | insert e s he ih =>
    rw [Finset.card_insert_of_notMem he] at hm
    rw [orbitProduct_insert he, coeff_linear_factor_mul]
    have h1 : (if none ∈ m.support then (permutationProductPolynomial s y).coeff (m - Finsupp.single none 1)
        else 0) = 0 := by
      split_ifs
      · exact ih _ (by simp; omega)
      · rfl
    rw [h1, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs
    · rw [ih _ (by simp; omega), mul_zero]
    · rw [mul_zero]

private lemma orbitProduct_coeff_smul (E : Finset (Equiv.Perm ι)) (t : R) (y : ι → R)
    (m : Option ι →₀ ℕ) :
    (permutationProductPolynomial E fun i => t * y i).coeff m =
      t ^ (E.card - m none) * (permutationProductPolynomial E y).coeff m := by
  induction E using Finset.induction_on generalizing m with
  | empty => simp [permutationProductPolynomial]
  | insert e s he ih =>
    rw [Finset.card_insert_of_notMem he]
    have hL := coeff_linear_factor_mul (fun i => t * y i) e (permutationProductPolynomial s fun i => t * y i) m
    rw [orbitProduct_insert he, orbitProduct_insert he, hL, coeff_linear_factor_mul]
    have hA : (if none ∈ m.support then
          (permutationProductPolynomial s fun i => t * y i).coeff (m - Finsupp.single none 1) else 0) =
        t ^ (s.card + 1 - m none) * (if none ∈ m.support then
          (permutationProductPolynomial s y).coeff (m - Finsupp.single none 1) else 0) := by
      split_ifs with h
      · rw [ih]
        have hn : m none ≠ 0 := Finsupp.mem_support_iff.1 h
        have hδ : (m - Finsupp.single none 1 : Option ι →₀ ℕ) none = m none - 1 := by simp
        rw [hδ]
        by_cases hle : m none - 1 ≤ s.card
        · rw [show s.card - (m none - 1) = s.card + 1 - m none by omega]
        · rw [orbitProduct_coeff_eq_zero_of_lt s y _ (by rw [hδ]; omega), mul_zero, mul_zero]
      · rw [mul_zero]
    have hB : ∀ a, t * y (e a) * (if some a ∈ m.support then
          (permutationProductPolynomial s fun i => t * y i).coeff (m - Finsupp.single (some a) 1) else 0) =
        t ^ (s.card + 1 - m none) * (y (e a) * (if some a ∈ m.support then
          (permutationProductPolynomial s y).coeff (m - Finsupp.single (some a) 1) else 0)) := by
      intro a
      split_ifs
      · rw [ih]
        have hδ : (m - Finsupp.single (some a) 1 : Option ι →₀ ℕ) none = m none := by simp
        rw [hδ]
        by_cases hle : m none ≤ s.card
        · rw [show s.card + 1 - m none = s.card - m none + 1 by omega, pow_succ]
          ring
        · rw [orbitProduct_coeff_eq_zero_of_lt s y _ (by rw [hδ]; omega)]
          ring
      · ring
    rw [hA, Finset.sum_congr rfl fun a _ => hB a, ← Finset.mul_sum, ← mul_sub]

end CoordinateLinearActions

section Series

private lemma hasQSeries_sum {p A : ℕ} {α : Type} (s : Finset α) {f : α → ℍ → ℂ}
    {φ : α → PowerSeries ℂ} (h : ∀ i ∈ s, hasShiftedQExpansion p A (f i) (φ i)) :
    hasShiftedQExpansion p A (fun τ => ∑ i ∈ s, f i τ) (∑ i ∈ s, φ i) := by
  intro τ
  simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
  exact hasSum_sum fun i hi => h i hi τ

private lemma has_q_power_series_one (p : ℕ) : hasShiftedQExpansion p 0 (fun _ => 1) 1 := by
  intro τ
  simp only [pow_zero, mul_one, PowerSeries.coeff_one]
  convert hasSum_ite_eq 0 (1 : ℂ) using 1
  funext n
  split_ifs <;> simp_all

private lemma hasShiftedQExpansion.unique4 {p : ℕ} {f g : ℍ → ℂ} {φ : PowerSeries ℂ}
    (hf : hasShiftedQExpansion p 0 f φ) (hg : hasShiftedQExpansion p 0 g φ) : f = g := by
  funext τ
  have h1 := hf τ
  have h2 := hg τ
  simp only [pow_zero, one_mul] at h1 h2
  exact h1.unique h2

private def qSeriesSubring (p : ℕ) (hp : 0 < p) : Subring (PowerSeries ℂ) where
  carrier := {φ | ∃ f : ℍ → ℂ, hasShiftedQExpansion p 0 f φ}
  mul_mem' := by
    rintro φ ψ ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨_, hf.mul hp hg⟩
  one_mem' := ⟨_, has_q_power_series_one p⟩
  add_mem' := by
    rintro φ ψ ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨_, hf.add hg⟩
  zero_mem' := ⟨fun _ => 0, fun τ => by simp⟩
  neg_mem' := by
    rintro φ ⟨f, hf⟩
    have e : PowerSeries.C (-1 : ℂ) * φ = -φ := by simp
    exact ⟨_, e ▸ hf.const_mul2 (-1)⟩

private lemma mem_qSeriesSubring {p : ℕ} {hp : 0 < p} {φ : PowerSeries ℂ} :
    φ ∈ qSeriesSubring p hp ↔ ∃ f : ℍ → ℂ, hasShiftedQExpansion p 0 f φ := Iff.rfl

private noncomputable def qSeriesFunction {p : ℕ} {hp : 0 < p} (φ : qSeriesSubring p hp) : ℍ → ℂ :=
  (mem_qSeriesSubring.1 φ.2).choose

private lemma qSeriesFunction_spec {p : ℕ} {hp : 0 < p} (φ : qSeriesSubring p hp) : hasShiftedQExpansion p 0 (qSeriesFunction φ) φ :=
  (mem_qSeriesSubring.1 φ.2).choose_spec

private noncomputable def qSeriesEval (p : ℕ) (hp : 0 < p) : qSeriesSubring p hp →+* (ℍ → ℂ) where
  toFun := qSeriesFunction
  map_one' := (qSeriesFunction_spec 1).unique4 (has_q_power_series_one p)
  map_mul' φ ψ := (qSeriesFunction_spec (φ * ψ)).unique4 ((qSeriesFunction_spec φ).mul hp (qSeriesFunction_spec ψ))
  map_zero' := (qSeriesFunction_spec 0).unique4 fun τ => by simp
  map_add' φ ψ := (qSeriesFunction_spec (φ + ψ)).unique4 ((qSeriesFunction_spec φ).add (qSeriesFunction_spec ψ))

private lemma has_power_series_expansion_j {p : ℕ} (hp : 0 < p) {c : ℕ → ℤ}
    (hc : HasShiftedQExpansion 1 1 modularJ fun n => (c n : ℂ)) :
    hasShiftedQExpansion p p modularJ (dilatedIntegerSeries ℂ p c) := by
  intro τ
  set T := Function.Periodic.qParam p (τ : ℂ)
  have hq : Function.Periodic.qParam ((1 : ℕ) : ℝ) (τ : ℂ) = T ^ p := by
    have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    simp only [T, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have h := hc.2 τ
  rw [hq, pow_one] at h
  have hinj : Function.Injective fun n : ℕ => p * n := fun a b hab =>
    Nat.eq_of_mul_eq_mul_left hp hab
  refine (hinj.hasSum_iff fun r hr => ?_).1 ?_
  · have hd : ¬ p ∣ r := fun ⟨k, hk⟩ => hr ⟨k, hk.symm⟩
    simp [dilatedIntegerSeries, PowerSeries.coeff_mk, hd]
  · convert h using 2 with n
    simp [dilatedIntegerSeries, PowerSeries.coeff_mk, pow_mul, Nat.mul_div_cancel_left n hp]

end Series

theorem orbit_polynomial_power_series_coeff {p : ℕ} (hp : 0 < p) {A : Subring ℂ} {ι : Type}
    [Fintype ι] (E : Finset (Equiv.Perm ι)) (f : ι → ℍ → ℂ) (S : ι → PowerSeries A)
    (hS : ∀ i, hasShiftedQExpansion p p (f i) ((S i).map A.subtype))
    (H : MvPolynomial (Option ι) (Polynomial A))
    (hH : ∀ τ : ℍ, permutationProductPolynomial E (fun i => f i τ) =
      MvPolynomial.map (Polynomial.eval₂RingHom A.subtype (modularJ τ)) H)
    (c : ℕ → ℤ) (hc0 : c 0 = 1) (hc : HasShiftedQExpansion 1 1 modularJ fun n => (c n : ℂ))
    (m : Option ι →₀ ℕ) :
    (H.coeff m).natDegree ≤ E.card - m none ∧
      (permutationProductPolynomial E S).coeff m = ∑ i ∈ Finset.range ((H.coeff m).natDegree + 1),
        PowerSeries.C ((H.coeff m).coeff i) * PowerSeries.X ^ (p * (E.card - m none - i)) *
          dilatedIntegerSeries A p c ^ i := by
  classical
  set h := H.coeff m with hh
  set N := h.natDegree with hN
  set d := E.card - m none with hd
  set Φ := (permutationProductPolynomial E S).coeff m with hΦ
  set J := dilatedIntegerSeries ℂ p c with hJDef2
  let g : ι → ℍ → ℂ := fun i τ => Function.Periodic.qParam p (τ : ℂ) ^ p * f i τ
  have hg : ∀ i, hasShiftedQExpansion p 0 (g i) ((S i).map A.subtype) := fun i τ => by
    simpa only [g, pow_zero, one_mul] using hS i τ
  let S₀ : ι → qSeriesSubring p hp := fun i => ⟨(S i).map A.subtype, g i, hg i⟩
  have hq2 : ∀ i, qSeriesEval p hp (S₀ i) = g i := fun i => (qSeriesFunction_spec (S₀ i)).unique4 (hg i)
  set P := permutationProductPolynomial E S₀ with hP
  have hPhiCoeff2 : ((P.coeff m : qSeriesSubring p hp) : PowerSeries ℂ) = Φ.map A.subtype := by
    have e := congrArg (fun Q : MvPolynomial (Option ι) (PowerSeries ℂ) => Q.coeff m)
      ((map_orbitProduct (qSeriesSubring p hp).subtype E S₀).trans
        (map_orbitProduct (PowerSeries.map A.subtype) E S).symm)
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at e
    exact e
  have hVal2 : ∀ τ, (permutationProductPolynomial E fun i => g i τ).coeff m = qSeriesEval p hp (P.coeff m) τ := by
    intro τ
    have e : permutationProductPolynomial E (fun i => g i τ) =
        MvPolynomial.map ((Pi.evalRingHom (fun _ : ℍ => ℂ) τ).comp (qSeriesEval p hp)) P := by
      rw [hP, map_orbitProduct]
      congr 1
      funext i
      show g i τ = qSeriesEval p hp (S₀ i) τ
      rw [hq2]
    rw [e, MvPolynomial.coeff_map]
    rfl
  have hAux : hasShiftedQExpansion p 0 (fun τ => (permutationProductPolynomial E fun i => g i τ).coeff m)
      (Φ.map A.subtype) := by
    have e := qSeriesFunction_spec (P.coeff m)
    rw [hPhiCoeff2] at e
    convert e using 1
    funext τ
    exact hVal2 τ
  let F : ℍ → ℂ := fun τ => Polynomial.eval₂ A.subtype (modularJ τ) h
  have hF : hasShiftedQExpansion p (p * d) F (Φ.map A.subtype) := by
    intro τ
    have e2 : (permutationProductPolynomial E fun i => g i τ).coeff m =
        (Function.Periodic.qParam p (τ : ℂ) ^ p) ^ d * F τ := by
      rw [show (fun i => g i τ) = fun i => Function.Periodic.qParam p (τ : ℂ) ^ p * f i τ
        from rfl, orbitProduct_coeff_smul, hH τ, MvPolynomial.coeff_map]
      rfl
    rw [pow_mul, ← e2]
    simpa only [pow_zero, one_mul] using hAux τ
  have hShiftedSeries : ∀ K, d ≤ K →
      hasShiftedQExpansion p (p * K) F (PowerSeries.X ^ (p * (K - d)) * Φ.map A.subtype) := by
    intro K hK
    have e := hF.X_pow_mul2 (p * (K - d))
    rwa [← mul_add, Nat.add_sub_cancel' hK] at e
  have hIndexJ := has_power_series_expansion_j hp hc
  have hji : ∀ K i, i ≤ K →
      hasShiftedQExpansion p (p * K) (fun τ => modularJ τ ^ i) (PowerSeries.X ^ (p * (K - i)) * J ^ i) := by
    intro K i hi
    have e := (hIndexJ.pow hp i).X_pow_mul2 (p * (K - i))
    rwa [mul_comm i p, ← mul_add, Nat.add_sub_cancel' hi] at e
  have hFSum : ∀ K, N ≤ K → hasShiftedQExpansion p (p * K) F (∑ i ∈ Finset.range (N + 1),
      PowerSeries.C (A.subtype (h.coeff i)) * (PowerSeries.X ^ (p * (K - i)) * J ^ i)) := by
    intro K hK
    have e := hasQSeries_sum (Finset.range (N + 1)) fun i hi =>
      (hji K i (by rw [Finset.mem_range] at hi; omega)).const_mul2 (A.subtype (h.coeff i))
    convert e using 1
    funext τ
    exact Polynomial.eval₂_eq_sum_range _ _
  have hJNonneg : PowerSeries.constantCoeff J = 1 := by
    simp [hJDef2, dilatedIntegerSeries, PowerSeries.constantCoeff_mk, hc0]
  have hNBound2 : N ≤ d := by
    by_contra hlt'
    have hlt : d < N := not_le.1 hlt'
    have e := congrArg PowerSeries.constantCoeff
      (hasShiftedQExpansion.unique2 hp (hShiftedSeries N hlt.le) (hFSum N le_rfl))
    have hpos : p * (N - d) ≠ 0 := Nat.mul_ne_zero hp.ne' (by omega)
    have hPointwise : ∀ i ∈ Finset.range N, PowerSeries.constantCoeff
        (PowerSeries.C (A.subtype (h.coeff i)) * (PowerSeries.X ^ (p * (N - i)) * J ^ i)) = 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hi' : p * (N - i) ≠ 0 := Nat.mul_ne_zero hp.ne' (by omega)
      simp [hi']
    rw [map_sum, Finset.sum_range_succ, Finset.sum_eq_zero hPointwise] at e
    simp [hpos, hJNonneg] at e
    have e' : h.coeff N = 0 := by exact_mod_cast e.symm
    have hhNonneg2 : h = 0 := Polynomial.leadingCoeff_eq_zero.1 e'
    have : N = 0 := by rw [hN, hhNonneg2, Polynomial.natDegree_zero]
    omega
  refine ⟨hNBound2, ?_⟩
  have hExpandEq := hasShiftedQExpansion.unique2 hp (hShiftedSeries d le_rfl) (hFSum d hNBound2)
  rw [Nat.sub_self, mul_zero, pow_zero, one_mul] at hExpandEq
  have hMapJ2 : PowerSeries.map A.subtype (dilatedIntegerSeries A p c) = J := by
    ext r
    simp only [hJDef2, dilatedIntegerSeries, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs <;> simp
  apply PowerSeries.map_injective A.subtype Subtype.val_injective
  rw [hExpandEq]
  simp only [map_sum, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X, hMapJ2, mul_assoc]

end ArithmeticResults
