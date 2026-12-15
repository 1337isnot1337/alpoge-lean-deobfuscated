/- Reading edition
Shows that numbers of the form pⁿ − 1 are valuation units, that the closure of
p-power-periodic elements is residually full, and that adjoining such roots of unity keeps
the value group discrete.
-/

module
public import P.AbelianHeights.R.ReductionStepStatementsPart2
public import P.AbelianHeights.D.DiscreteValuationRootCorrection
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Semistable2
open Dual Polynomial IntermediateField
open scoped NNReal

namespace StableUnderInertia

theorem valuation_nat_cast_le_one13 (s : FinitePlace5) (N : ℕ) : s.v N ≤ 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    push_cast
    exact (s.v.map_add _ _).trans (max_le ih (by simp))

theorem valuation_prime_pow_sub_one_eq_one (s : FinitePlace5) {n : ℕ} (hn : 0 < n) : s.v ((s.p ^ n - 1 : ℕ) : AlgebraicNumbers3) = 1 := by
  refine le_antisymm (valuation_nat_cast_le_one13 s _) (not_lt.1 fun hlt => ?_)
  have hp1 : 1 ≤ s.p ^ n := Nat.one_le_pow _ _ s.prime.pos
  have hpn : s.v ((s.p ^ n : ℕ) : AlgebraicNumbers3) < 1 := by
    push_cast
    rw [map_pow]
    exact pow_lt_one₀ zero_le s.lt hn.ne'
  have h1 : (1 : AlgebraicNumbers3) = ((s.p ^ n : ℕ) : AlgebraicNumbers3) - ((s.p ^ n - 1 : ℕ) : AlgebraicNumbers3) := by
    rw [Nat.cast_sub hp1]
    ring
  have h2 := s.v.map_sub ((s.p ^ n : ℕ) : AlgebraicNumbers3) ((s.p ^ n - 1 : ℕ) : AlgebraicNumbers3)
  rw [← h1, map_one] at h2
  exact lt_irrefl _ (h2.trans_lt (max_lt hpn hlt))

def teichmullerSet (s : FinitePlace5) : Set AlgebraicNumbers3 := {d | ∃ n : ℕ, 0 < n ∧ d ^ s.p ^ n = d}

theorem teichmuller_closure_isKFull (hF : DistanceBounds) (s : FinitePlace5) : HasResidueRepresentatives s (Subfield.closure (teichmullerSet s)) := by
  intro c hc
  obtain ⟨n, hn, hlt⟩ := (hF.dual_core_input s).2.1 c hc
  have hq : 1 < s.p ^ n := Nat.one_lt_pow hn.ne' s.prime.one_lt
  set P : AlgebraicNumbers3[X] := X ^ s.p ^ n - X with hP
  have hMonic : P.Monic := by
    apply Polynomial.monic_X_pow_sub
    rw [degree_X]
    exact_mod_cast hq
  have heval : c ^ s.p ^ n - c = (P.roots.map fun d => c - d).prod := by
    have h := (IsAlgClosed.splits P).eval_eq_prod_roots c
    rw [hMonic.leadingCoeff, one_mul] at h
    simpa [hP] using h
  by_contra imported_bound_spec
  push_neg at imported_bound_spec
  have hRootVal : ∀ d ∈ P.roots, 1 ≤ s.v (c - d) := fun d hd => imported_bound_spec d (Subfield.subset_closure ⟨n, hn, by
      have h := (mem_roots hMonic.ne_zero).1 hd
      simpa [hP, sub_eq_zero] using h⟩)
  have h1 : 1 ≤ s.v (c ^ s.p ^ n - c) := by
    rw [heval, map_multiset_prod, Multiset.map_map]
    refine Multiset.one_le_prod_of_one_le fun x hx => ?_
    obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 hx
    exact hRootVal d hd
  exact absurd hlt (not_lt.2 h1)

theorem adjoin_unramified_root_value_group {F : Type} [Field F] [Algebra AlgebraicNumbers3 F] {s : FinitePlace5} {v : Valuation F ℝ≥0} {K : Subfield F}
    {π : AlgebraicNumbers3} (hWitness : ∀ c, v (algebraMap AlgebraicNumbers3 F c) = s.v c) (hK : RepresentsWithOpposite s v K π) {N : ℕ} (hN : 0 < N)
    (hN1 : s.v (N : AlgebraicNumbers3) = 1) {y : F} (hy : y ^ N = 1) :
    ∀ x ∈ (adjoin K {y}).toSubfield, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n := by
  obtain ⟨hKSpec, hKVal, hKInt, hdisc⟩ := hK
  have hvy : v y = 1 := by
    have h : v y ^ N = 1 := by rw [← map_pow, hy, map_one]
    exact (pow_eq_one_iff_of_nonneg zero_le hN.ne').1 h
  have hr0 : 0 < s.v π := (Valuation.pos_iff _).2 hKVal
  have key : ∀ r : K[X], aeval y r ≠ 0 → ∃ n : ℤ, v (aeval y r) = s.v π ^ n := by
    intro r hr
    have hf : aeval y (X ^ N - 1 : F[X]) = 0 := by simp [hy]
    have hf' : v (aeval y (derivative (X ^ N - 1 : F[X]))) = 1 := by
      rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero, map_mul, aeval_C, map_pow, aeval_X,
        map_mul, map_pow, hvy, one_pow, mul_one]
      rw [show algebraMap F F (N : F) = algebraMap AlgebraicNumbers3 F (N : AlgebraicNumbers3) by simp, hWitness, hN1]
    have hfc : ∀ i, v (algebraMap F F ((X ^ N - 1 : F[X]).coeff i)) ≤ 1 := by
      intro i
      rw [coeff_sub, coeff_X_pow, coeff_one]
      split_ifs <;> simp
    have hfK : ∀ i, (X ^ N - 1 : F[X]).coeff i ∈ K := by
      intro i
      rw [coeff_sub, coeff_X_pow, coeff_one]
      exact sub_mem (by split_ifs <;> simp) (by split_ifs <;> simp)
    have hCoeffMem : ∀ i, (r.map (algebraMap K F)).coeff i ∈ K := fun i => by
      rw [coeff_map]
      exact (r.coeff i).2
    have hc : aeval y (r.map (algebraMap K F)) ≠ 0 := by
      rwa [aeval_map_algebraMap]
    obtain ⟨m, n, α, β, -, hα, hβ, e⟩ := exists_pow_mul_aeval_mul_unit_eq_pow_mul_unit v y (E := F) hf hf' hfc hvy.le
      (K₀ := K) hfK (ϖ := algebraMap AlgebraicNumbers3 F π) hKSpec (by simpa [hWitness] using hr0) (by simpa [hWitness] using hKInt)
      (fun x hx hx0 => by
        obtain ⟨k, hk⟩ := hdisc x hx hx0
        exact ⟨k, by simpa [hWitness] using hk⟩) hCoeffMem hc
    rw [aeval_map_algebraMap] at e
    have h := congrArg v e
    simp only [map_mul, map_pow, hα, hβ, mul_one, Algebra.algebraMap_self, RingHom.id_apply, hWitness] at h
    refine ⟨(n : ℤ) - m, ?_⟩
    rw [zpow_sub₀ hr0.ne', zpow_natCast, zpow_natCast, ← h, mul_div_cancel_left₀ _ (pow_ne_zero _ hr0.ne')]
  intro x hx hx0
  rw [IntermediateField.mem_toSubfield, mem_adjoin_simple_iff] at hx
  obtain ⟨a, b, rfl⟩ := hx
  have ha : aeval y a ≠ 0 := fun h => hx0 (by rw [h, zero_div])
  have hb : aeval y b ≠ 0 := fun h => hx0 (by rw [h, div_zero])
  obtain ⟨i, hi⟩ := key a ha
  obtain ⟨j, hj⟩ := key b hb
  exact ⟨i - j, by rw [map_div₀, hi, hj, zpow_sub₀ hr0.ne']⟩

def factorialPowerSubOne (s : FinitePlace5) (n : ℕ) : ℕ := s.p ^ (n + 1).factorial - 1

theorem vanishingOrder_pos (s : FinitePlace5) (n : ℕ) : 0 < factorialPowerSubOne s n :=
  Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.factorial_pos _).ne' s.prime.one_lt)

theorem pow_sub_one_dvd_pow_mul_sub_one (p k m : ℕ) : p ^ k - 1 ∣ p ^ (k * m) - 1 := by
  simpa only [one_pow, pow_mul] using Nat.sub_dvd_pow_sub_pow (p ^ k) 1 m

end StableUnderInertia

open StableUnderInertia in
public theorem ramification_modulus_holds : RamificationModulusFromDistanceBounds := by
  intro hF s
  refine ⟨Subfield.closure (teichmullerSet s), teichmuller_closure_isKFull hF s, fun F _ _ v K π hWitness hK => ?_⟩
  classical
  have hprim : ∀ n : ℕ, ∃ ξ : AlgebraicNumbers3, IsPrimitiveRoot ξ (factorialPowerSubOne s n) := fun n => by
    haveI : NeZero ((factorialPowerSubOne s n : ℕ) : AlgebraicNumbers3) := ⟨Nat.cast_ne_zero.2 (vanishingOrder_pos s n).ne'⟩
    exact HasEnoughRootsOfUnity.exists_primitiveRoot AlgebraicNumbers3 (factorialPowerSubOne s n)
  choose ξ hξ using hprim
  have hRootsOfUnity : ∀ n (d : AlgebraicNumbers3), d ^ factorialPowerSubOne s n = 1 → ∃ i, ξ n ^ i = d := fun n d hd => by
    haveI : NeZero (factorialPowerSubOne s n) := ⟨(vanishingOrder_pos s n).ne'⟩
    obtain ⟨i, -, hi⟩ := (hξ n).eq_pow_of_pow_eq_one hd
    exact ⟨i, hi⟩
  let T : ℕ → Subfield F := fun n => (adjoin K {algebraMap AlgebraicNumbers3 F (ξ n)}).toSubfield
  have hT : ∀ n (d : AlgebraicNumbers3), d ^ factorialPowerSubOne s n = 1 → algebraMap AlgebraicNumbers3 F d ∈ T n := fun n d hd => by
    obtain ⟨i, rfl⟩ := hRootsOfUnity n d hd
    rw [map_pow]
    exact pow_mem (subset_adjoin K _ (Set.mem_singleton _)) i
  have hmono : Monotone T := by
    refine monotone_nat_of_le_succ fun n => ?_
    have hdvd : factorialPowerSubOne s n ∣ factorialPowerSubOne s (n + 1) := by
      have h := pow_sub_one_dvd_pow_mul_sub_one s.p (n + 1).factorial (n + 2)
      rwa [mul_comm, ← Nat.factorial_succ] at h
    have hmem : algebraMap AlgebraicNumbers3 F (ξ n) ∈ adjoin K {algebraMap AlgebraicNumbers3 F (ξ (n + 1))} := by
      obtain ⟨k, hk⟩ := hdvd
      exact hT (n + 1) (ξ n) (by rw [hk, pow_mul, (hξ n).pow_eq_one, one_pow])
    intro x hx
    exact adjoin_simple_le_iff.2 hmem hx
  have hdir : Directed (· ≤ ·) T := hmono.directed_le
  have hK0 : ∀ x ∈ K, x ∈ T 0 := fun x hx => by
    change x ∈ adjoin K _
    exact IntermediateField.algebraMap_mem _ (⟨x, hx⟩ : K)
  have hroots : Subfield.closure (teichmullerSet s) ≤ (⨆ n, T n).comap (algebraMap AlgebraicNumbers3 F) := by
    rw [Subfield.closure_le]
    rintro d ⟨k, hk, hd⟩
    change algebraMap AlgebraicNumbers3 F d ∈ ⨆ n, T n
    rw [Subfield.mem_iSup_of_directed hdir]
    by_cases hDeriv27 : d = 0
    · exact ⟨0, by rw [hDeriv27, map_zero]; exact zero_mem _⟩
    refine ⟨k - 1, hT (k - 1) d ?_⟩
    have hSubAdd : k - 1 + 1 = k := Nat.sub_add_cancel hk
    have hdvd : s.p ^ k - 1 ∣ factorialPowerSubOne s (k - 1) := by
      obtain ⟨m, hm⟩ := Nat.dvd_factorial hk le_rfl
      unfold factorialPowerSubOne
      rw [hSubAdd, hm]
      exact pow_sub_one_dvd_pow_mul_sub_one s.p k m
    have hDPow : d ^ (s.p ^ k - 1) = 1 := by
      have hp1 : 1 ≤ s.p ^ k := Nat.one_le_pow _ _ s.prime.pos
      have h : d * d ^ (s.p ^ k - 1) = d * 1 := by
        rw [mul_one, ← pow_succ', Nat.sub_add_cancel hp1, hd]
      exact mul_left_cancel₀ hDeriv27 h
    obtain ⟨m, hm⟩ := hdvd
    rw [hm, pow_mul, hDPow, one_pow]
  have hClosureLe : Subfield.closure ((K : Set F) ∪ algebraMap AlgebraicNumbers3 F '' Subfield.closure (teichmullerSet s)) ≤
      ⨆ n, T n := by
    rw [Subfield.closure_le]
    rintro x (hx | ⟨d, hd, rfl⟩)
    · exact (le_iSup T 0) (hK0 x hx)
    · exact hroots hd
  refine ⟨Subfield.subset_closure (Or.inl hK.1), hK.2.1, hK.2.2.1, fun x hx hx0 => ?_⟩
  obtain ⟨n, hn⟩ := (Subfield.mem_iSup_of_directed hdir).1 (hClosureLe hx)
  exact adjoin_unramified_root_value_group hWitness hK (vanishingOrder_pos s n) (valuation_prime_pow_sub_one_eq_one s (Nat.factorial_pos _))
    (by rw [← map_pow, (hξ n).pow_eq_one, map_one]) x hn hx0

end ArithmeticCore.AbelianHeights2.Semistable2
