import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MordellPlaneCurves.Arith.WeightedBivariate

/-!
# Weighted Remainder Reduction and Characteristic Polynomial Degree Bounds

Reading edition of project 11 `P.M10611` Layer 3 arithmetic keystones:
- `P.M52104` (lines 1–124): reducing `WittLiftCongruence` solutions modulo `Δ ^ p` to satisfy
  the target weighted degree bounds (`wittLiftCongruence_reduce` / `w577986`).
- `P.M78197` (lines 1–88): weighted degree bound on the characteristic polynomial of left
  multiplication in `AdjoinRoot G`, yielding coefficient degree bounds
  (`natDegree_charpoly_leftMulMatrix_coeff_le` / `w603077`).

Original `w*` / `v*` identifiers are noted on every declaration so downstream `P.M10611`
modules can import this file directly.
-/

noncomputable section

namespace MordellPlaneCurvesReading.Arith

open Polynomial

/-! ### Weighted Remainder Reduction (`P.M52104`) -/

-- Project 11 · P.M52104 · lines 7–27
section WeightedRemainderHelpers

-- w883142
private theorem exists_C_mul_add_coeff_mod {K : Type} [Field K] (u : K[X][X]) (h : K[X]) :
    ∃ m ρ : K[X][X], u = C h * m + ρ ∧ ∀ i, ρ.coeff i = u.coeff i % h := by
  refine ⟨∑ i ∈ u.support, monomial i (u.coeff i / h),
    ∑ i ∈ u.support, monomial i (u.coeff i % h), ?_, fun j => ?_⟩
  · ext1 j
    rw [coeff_add, coeff_C_mul, finsetSum_coeff, finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · exact (EuclideanDomain.div_add_mod _ _).symm
    · rw [notMem_support_iff.1 hj]; simp
  · rw [finsetSum_coeff]
    simp only [coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with hj
    · rfl
    · rw [notMem_support_iff.1 hj, EuclideanDomain.zero_mod]

-- w372360
private theorem weightedDegLe_pow {K : Type} [Field K] {a : ℕ} {n : ℤ} {x : K[X][X]}
    (hx : WeightedDegLe a n x) (k : ℕ) : WeightedDegLe a (k * n) (x ^ k) := by
  induction k with
  | zero => simpa using WeightedDegLe.C_X_pow_mul_X_pow (K := K) (a := a) 0 0
  | succ k ih => simpa [pow_succ, add_mul] using ih.mul hx

end WeightedRemainderHelpers

-- Project 11 · P.M52104 · lines 29–122
/-- Reduce a `WittLiftCongruence` solution `(q, qs, qt)` modulo `C (Δ ^ p)` and `G` to satisfy
the target weighted degree bounds `targetWeight p a N`, `targetWeight p a N - (a + 1) * p`,
and `targetWeight p a N - 2 * p`. (`w577986`) -/
theorem wittLiftCongruence_reduce {K : Type} [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime]
    [CharP K p] {a N : ℕ} {G b c : K[X][X]} {Δ : K[X]} (hA : CharPModelSpec p a N G b c Δ)
    (hp : 12 * a * N ^ 2 < p) {q qs qt R R' : K[X][X]}
    (h : WittLiftCongruence p G b c Δ q qs qt R R') (hR : RemainderWeightBound p a N 0 R R') :
    ∃ q' qs' qt' : K[X][X], WittLiftCongruence p G b c Δ q' qs' qt' R R' ∧
      WeightedDegLe a (targetWeight p a N : ℕ) q' ∧
      WeightedDegLe a ((targetWeight p a N : ℤ) - (a + 1) * p) qs' ∧
      WeightedDegLe a ((targetWeight p a N : ℤ) - 2 * p) qt' := by
  obtain ⟨r1, r2⟩ := h
  obtain ⟨hR1, hR2⟩ := hR
  have hG := hA.monic
  have hpp : p.Prime := Fact.out
  have ha1 := hA.one_le
  have hN2 := hA.two_le
  have hGne1 : G ≠ 1 := by
    rintro rfl; have := hA.natDegree_eq; rw [natDegree_one] at this; omega
  have hΔdeg : (Δ ^ p).natDegree = p * (a * N * (N - 1)) := by
    rw [natDegree_pow, hA.disc_natDegree]
  have hΔdeg_ne : (Δ ^ p).natDegree ≠ 0 := by
    rw [hΔdeg]
    exact (Nat.mul_pos hpp.pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))).ne'
  have hΔpow_ne : Δ ^ p ≠ 0 := fun h => hΔdeg_ne (by rw [h, natDegree_zero])
  rw [← hΔdeg] at hR1 hR2
  have hp' : (12 : ℤ) * a * N ^ 2 < p := by exact_mod_cast hp
  have ha1' : (1 : ℤ) ≤ a := by exact_mod_cast ha1
  have hN2' : (2 : ℤ) ≤ N := by exact_mod_cast hN2
  have haN : (0 : ℤ) ≤ a * N := by positivity
  have key : (a : ℤ) * N < p := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ 12 * N by linarith) haN]
  have hpaN : (0 : ℤ) ≤ p * a * N := by positivity
  have haN1 : (1 : ℤ) ≤ a * (N - 1) := by nlinarith
  have hGs : WeightedDegLe a (a * N - a) (derivative G) := hA.weightedDeg_G.derivative_le
  have hGt : WeightedDegLe a (a * N - 1) (coeffDeriv G) := hA.weightedDeg_G.coeffDeriv_le
  have hdiv : ∀ (n : ℤ) (x Y : K[X][X]), C (Δ ^ p) * x = Y → WeightedDegLe a n Y →
      WeightedDegLe a (n - (Δ ^ p).natDegree) x := fun n x Y hxy hY =>
    (WeightedDegLe.C_mul_iff hΔpow_ne).1 (by rw [sub_add_cancel, hxy]; exact hY)
  have hmod : ∀ {n : ℤ} {u : K[X][X]}, WeightedDegLe a n u → WeightedDegLe a n (u %ₘ G) :=
    fun hu => (WeightedDegLe.modByMonic_and_divByMonic hG hA.natDegree_eq hA.weightedDeg_G hu).1
  obtain ⟨m, ρ, hu, hρ⟩ := exists_C_mul_add_coeff_mod ((b ^ p * qs) %ₘ G) (Δ ^ p)
  have hρdeg : WeightedDegLe a ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1)) ρ := by
    intro i hi
    have hui : ((b ^ p * qs) %ₘ G).coeff i ≠ 0 := by
      intro h; apply hi; rw [hρ, h, EuclideanDomain.zero_mod]
    have h1 : (ρ.coeff i).natDegree < (Δ ^ p).natDegree := by
      rw [hρ]; exact natDegree_mod_lt _ hΔdeg_ne
    have h2 := le_natDegree_of_ne_zero hui
    have h3 := natDegree_modByMonic_lt (b ^ p * qs) hG hGne1
    rw [hA.natDegree_eq] at h3
    have h4 : ((ρ.coeff i).natDegree : ℤ) + 1 ≤ (Δ ^ p).natDegree := by exact_mod_cast h1
    have h5 : (i : ℤ) + 1 ≤ N := by exact_mod_cast (show i + 1 ≤ N by omega)
    nlinarith
  have hmk : ∀ x : K[X][X], AdjoinRoot.mk G (x %ₘ G) = AdjoinRoot.mk G x := fun x =>
    AdjoinRoot.mk_eq_mk.2 ⟨-(x /ₘ G), by linear_combination modByMonic_add_div x G⟩
  have hD : AdjoinRoot.mk G (C Δ) ^ p =
      AdjoinRoot.mk G b ^ p * AdjoinRoot.mk G (derivative G) ^ p := by
    rw [AdjoinRoot.mk_eq_mk.2 hA.dvd_disc_sub, map_mul, mul_pow]
  have e1 := AdjoinRoot.mk_eq_zero.2 r1
  have e2 := AdjoinRoot.mk_eq_zero.2 r2
  have hu_mk := congrArg (AdjoinRoot.mk G) hu
  simp only [map_sub, map_mul, map_pow, map_add, hmk] at e1 e2 hu_mk
  have hlt : ∀ x : K[X][X], (C (Δ ^ p) * (x %ₘ G)).degree < G.degree := fun x => by
    rw [degree_C_mul hΔpow_ne]; exact degree_modByMonic_lt _ hG
  have heq : ∀ x y : K[X][X], AdjoinRoot.mk G (C (Δ ^ p) * x - y) = 0 →
      C (Δ ^ p) * (x %ₘ G) = y %ₘ G := fun x y hxy => by
    refine sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt ?_
      ((degree_sub_le _ _).trans_lt (max_lt (hlt x) (degree_modByMonic_lt _ hG))))
    rw [← AdjoinRoot.mk_eq_zero]; simpa only [map_sub, map_mul, hmk] using hxy
  have hq : C (Δ ^ p) * ((q - c * m) %ₘ G) = (R + c * ρ) %ₘ G := heq _ _ (by
    simp only [map_sub, map_mul, map_pow, map_add]
    linear_combination e1 + AdjoinRoot.mk G c * hu_mk)
  have hs : C (Δ ^ p) * ((qs - derivative G ^ p * m) %ₘ G) = (derivative G ^ p * ρ) %ₘ G :=
    heq _ _ (by
      simp only [map_sub, map_mul, map_pow]
      linear_combination AdjoinRoot.mk G qs * hD + AdjoinRoot.mk G (derivative G) ^ p * hu_mk)
  have ht : C (Δ ^ p) * ((qt - coeffDeriv G ^ p * m) %ₘ G) = (R' + coeffDeriv G ^ p * ρ) %ₘ G :=
    heq _ _ (by
      simp only [map_sub, map_mul, map_pow, map_add]
      linear_combination e2 + AdjoinRoot.mk G (coeffDeriv G) ^ p * hu_mk)
  refine ⟨(q - c * m) %ₘ G, (qs - derivative G ^ p * m) %ₘ G, (qt - coeffDeriv G ^ p * m) %ₘ G,
    ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, hmk]
    linear_combination e1 - AdjoinRoot.mk G c * AdjoinRoot.mk G m * hD
  · rw [← AdjoinRoot.mk_eq_zero]; simp only [map_sub, map_mul, map_pow, hmk]
    linear_combination e2 - AdjoinRoot.mk G (coeffDeriv G) ^ p * AdjoinRoot.mk G m * hD
  · have hR1' : WeightedDegLe a (p * a * N + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R :=
      hR1.mono (by linarith)
    refine (hdiv _ _ _ hq (hmod (hR1'.add (hA.weightedDeg_c.mul hρdeg)))).mono ?_
    unfold targetWeight; push_cast; nlinarith
  · refine (hdiv _ _ _ hs (hmod ((weightedDegLe_pow hGs p).mul hρdeg))).mono ?_
    unfold targetWeight; push_cast; nlinarith
  · have hR2' : WeightedDegLe a (p * (a * N - 1) + ((Δ ^ p).natDegree - 1 + a * ((N : ℤ) - 1))) R' :=
      hR2.mono (by nlinarith)
    refine (hdiv _ _ _ ht (hmod (hR2'.add ((weightedDegLe_pow hGt p).mul hρdeg)))).mono ?_
    unfold targetWeight; push_cast; nlinarith

/-! ### Characteristic Polynomial Weighted Degree Bounds (`P.M78197`) -/

-- Project 11 · P.M78197 · lines 9–73
section CharpolyWeightedDeg

variable {K : Type} [Field K]

-- w324235
private theorem weightedDegLe_C {a : ℕ} {b : ℤ} {c : K[X]}
    (h : c ≠ 0 → (c.natDegree : ℤ) ≤ b) : WeightedDegLe a b (C c) := by
  intro i hi
  rw [coeff_C] at hi ⊢
  split_ifs at hi ⊢ with h0
  · subst h0
    simpa using h hi
  · exact absurd rfl hi

-- w354247
private theorem weightedDegLe_prod {a : ℕ} {ι : Type*} (s : Finset ι) (b : ι → ℤ)
    (f : ι → K[X][X]) (h : ∀ i ∈ s, WeightedDegLe a (b i) (f i)) :
    WeightedDegLe a (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedDegLe_C (a := a) (b := 0) (c := (1 : K[X])) fun _ => by simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j (s.mem_insert_self j)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

-- w513291
private theorem leftMulMatrix_adjoinRoot_powerBasis'_entry {G : K[X][X]} (hG : G.Monic)
    (u : K[X][X]) (i j : Fin (AdjoinRoot.powerBasis' hG).dim) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u) i j =
      ((u * X ^ (j : ℕ)) %ₘ G).coeff i := by
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  simp only [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  rw [← AdjoinRoot.mk_X, ← map_pow, ← map_mul]
  rfl

-- w535546
private theorem weightedDegLe_charpoly_leftMulMatrix {a N n : ℕ} {G u : K[X][X]} (hG : G.Monic)
    (hN : G.natDegree = N) (hG_deg : WeightedDegLe a (a * N) G) (hu : WeightedDegLe a n u) :
    WeightedDegLe n (N * n : ℕ)
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly := by
  set M := Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u) with hM
  have hentry : ∀ i j : Fin _, M i j ≠ 0 →
      ((M i j).natDegree : ℤ) + a * (i : ℕ) ≤ n + a * (j : ℕ) := by
    intro i j h
    rw [hM, leftMulMatrix_adjoinRoot_powerBasis'_entry] at h ⊢
    have hX : WeightedDegLe a (a * (j : ℕ) : ℕ) ((X : K[X][X]) ^ (j : ℕ)) := by
      simpa using WeightedDegLe.C_X_pow_mul_X_pow (K := K) (a := a) 0 j
    simpa using ((WeightedDegLe.modByMonic_and_divByMonic hG hN hG_deg (hu.mul hX)).1 i h)
  have hchar : ∀ i j : Fin _,
      WeightedDegLe n (n + a * (j : ℕ) - a * (i : ℕ)) (M.charmatrix i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hX : WeightedDegLe n n (X : K[X][X]) := by
        simpa using WeightedDegLe.C_X_pow_mul_X_pow (K := K) (a := n) 0 1
      simpa using hX.sub (weightedDegLe_C fun h => by linarith [hentry i i h])
    · simpa [hij] using (weightedDegLe_C fun h => by linarith [hentry i j h]).neg
  have hsum : ∀ σ : Equiv.Perm (Fin (AdjoinRoot.powerBasis' hG).dim),
      ∑ j : Fin _, ((n : ℤ) + a * (j : ℕ) - a * (σ j : ℕ)) = (N * n : ℕ) := by
    intro σ
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ fun j => (a : ℤ) * (j : ℕ), add_sub_cancel_right, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, AdjoinRoot.powerBasis'_dim, hN, nsmul_eq_mul]
    push_cast
    ring
  change WeightedDegLe n _ M.charmatrix.det
  rw [Matrix.det_apply]
  refine Finset.sum_induction _ (WeightedDegLe n _) (fun _ _ => WeightedDegLe.add)
    (WeightedDegLe.zero _) ?_
  intro σ _
  have hprod := hsum σ ▸ weightedDegLe_prod _ _ _ fun j _ => hchar (σ j) j
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa [h] using hprod
  · simpa [h] using hprod.neg

end CharpolyWeightedDeg

-- Project 11 · P.M78197 · lines 74–86
/-- Degree bound `(charpoly.coeff (N - i)).natDegree ≤ i * n` for the characteristic polynomial
of left multiplication by `AdjoinRoot.mk G u` when `WeightedDegLe a n u`. (`w603077`) -/
theorem natDegree_charpoly_leftMulMatrix_coeff_le {K : Type} [Field K] {a N n : ℕ} {G u : K[X][X]}
    (hG : G.Monic) (hN : G.natDegree = N) (hG_deg : WeightedDegLe a (a * N : ℕ) G)
    (hu : WeightedDegLe a (n : ℕ) u) {i : ℕ} (hi : i ≤ N) :
    ((Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly.coeff
      (N - i)).natDegree ≤ i * n := by
  have h := weightedDegLe_charpoly_leftMulMatrix hG hN (by exact_mod_cast hG_deg) hu
  set P := (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly
  by_cases h0 : P.coeff (N - i) = 0
  · simp [h0]
  · have e := h (N - i) h0
    push_cast [Nat.cast_sub hi] at e
    have key : ((P.coeff (N - i)).natDegree : ℤ) ≤ i * n := by linarith
    exact_mod_cast key

end MordellPlaneCurvesReading.Arith
