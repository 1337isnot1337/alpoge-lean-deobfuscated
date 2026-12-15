/- Reading edition
Constructs uniformly controlled frame lattice bases across a family and derives height
control of characteristic polynomial coefficients from traces of powers.
-/

module
public import P.Arithmetic.T.TraceHeightBasisControl
public import P.Arithmetic.I.IntegralBasisPairsFromLatticeBounds
public import P.Arithmetic.F.FrameLatticeLocalization
public import P.Arithmetic.H.HeightControlledCoefficientRing

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain StatementData
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open heightControlledRing in
theorem FrameSystem.exists_uniform_reduced_lattice_bases (m d : ℕ) : ∃ c : ℕ,
    ∀ (Φ : Type) [Finite Φ] (n D B k : ℕ) (Ω : Type) (F K : Ω → Type) [∀ o, Field (F o)] [∀ o, NumberField (F o)]
      [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] (J : Ω → ℝ) (S : ∀ o, FrameSystem (F o) (K o) Φ)
      (E : ∀ o, Submodule (F o) (K o)) (b : ∀ o, Fin m → K o) (C₀ : ℝ), n * D ≤ B →
      (∀ o, finrank ℚ (F o) = d) → (∀ o, Real.log (discr (F o)).natAbs ≤ C₀ * max 1 (J o)) →
      (∀ o, (S o).FrameBounds (E o) k n D) → (∀ o, LinearIndependent (F o) (b o)) →
      (∀ o, Submodule.span (F o) (Set.range (b o)) = E o) →
      (∀ c₀ (γ : Fin m → ℕ), ∑ a, γ a ≤ n → ∀ i,
        (fun o => (((S o).frame c₀).tracePoly (∏ a, ((S o).frame c₀).triv k (b o a) ^ γ a)).coeff i) ∈
          heightControlledRing F J) →
      ∃ (f : ∀ o, Fin m → K o) (lam : Ω → Fin m → ℝ) (P P' : Matrix (Fin m) (Fin m) (heightControlledRing F J)) (C : ℝ),
        P' * P = 1 ∧ ∀ o,
          IsReducedBasis (E o) ((S o).levelLattice (E o) k) ((S o).norm B k)
            (c * ((discr (F o)).natAbs : ℝ) ^ c) (f o) (lam o) ∧
          (∀ a, f o a = ∑ i, value2 o (P a i) • b o i) ∧ ∀ a, 0 < lam o a ∧ |Real.log (lam o a)| ≤ C * max 1 (J o) := by
  obtain ⟨cf, hcf⟩ := exists_integral_basis_pair_of_bounds
  obtain ⟨c, hc⟩ : ∃ c, c = cf m d := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro Φ _ n D B k Ω F K _ _ _ _ J S E b C₀ hB hd hdisc hSpanAux hli hSpanE hAux
  classical
  have hL : ∀ o, 1 ≤ max 1 (J o) := fun o => le_max_left _ _
  obtain ⟨C₁, hCOnePos, hC₁⟩ := finite_bddAbove (F := F) (H := J)
    (α := {t : Φ × (Fin m → Fin (n + 1)) × Fin (n * D + 1) // ∑ a, (t.2.1 a : ℕ) ≤ n})
    fun t => ⟨_, hAux t.1.1 (fun a => t.1.2.1 a) t.2 t.1.2.2⟩
  have hbMem : ∀ o a, b o a ∈ E o := fun o a => hSpanE o ▸ Submodule.subset_span ⟨a, rfl⟩
  have hBoundAll : ∀ o c₀ (γ : Fin m → ℕ), ∑ a, γ a ≤ n → ∀ i,
      ht ((((S o).frame c₀).tracePoly (∏ a, ((S o).frame c₀).triv k (b o a) ^ γ a)).coeff i) ≤
        C₁ * max 1 (J o) := by
    intro o c₀ γ hγ i
    by_cases hi : i ≤ n * D
    · have hγ' : ∀ a, γ a < n + 1 := fun a => Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)).trans hγ)
      exact hC₁ ⟨(c₀, fun a => ⟨γ a, hγ' a⟩, ⟨i, Nat.lt_succ_of_le hi⟩), hγ⟩ o
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, ht_zero]
      · exact mul_nonneg hCOnePos (zero_le_one.trans (hL o))
      · have h1 := (Frame.degree_bound_prod_pow (fun a => (hSpanAux o).isBounded c₀ _ (hbMem o a)) γ).tracePoly_natDegree_le
        have h2 : (∑ a, γ a) * D ≤ n * D := Nat.mul_le_mul_right D hγ
        omega
  obtain ⟨C, hCPos, hCs⟩ := FrameSystem.exists_basis_control_of_trace_height Φ m n D B d hB
  have key : ∀ o, ∃ (f : Fin m → K o) (lam : Fin m → ℝ) (P P' : Matrix (Fin m) (Fin m) (F o)),
      IsReducedBasis (E o) ((S o).levelLattice (E o) k) ((S o).norm B k) (c * ((discr (F o)).natAbs : ℝ) ^ c) f lam ∧
      (∀ a, f a = ∑ i, P a i • b o i) ∧ P' * P = 1 ∧
      (∀ a i, ht (P a i) ≤ (5 * (C * (C₁ + 1)) + 3 * (Real.log c + c * C₀)) * max 1 (J o)) ∧
      (∀ a i, ht (P' a i) ≤ (5 * (C * (C₁ + 1)) + 3 * (Real.log c + c * C₀)) * max 1 (J o)) ∧
      ∀ a, 0 < lam a ∧ |Real.log (lam a)| ≤ (2 * (C * (C₁ + 1)) + 2 * (Real.log c + c * C₀)) * max 1 (J o) := by
    intro o
    obtain ⟨M, hM, hOneLeM⟩ := hCs (F o) (K o) (S o) (E o) k (b o) (C₁ * max 1 (J o)) (hd o)
      (mul_nonneg hCOnePos (zero_le_one.trans (hL o))) (hSpanAux o) (hli o) (hSpanE o) (hBoundAll o)
    obtain ⟨f, lam, hf⟩ := hcf (F o) (K o) m M (E o) _ _ (b o) hOneLeM (fun v s t => FrameSystem.norm_add_le4 s t)
      (fun v a s => FrameSystem.norm_smul2 a s)
    rw [hd o, ← hc] at hf
    obtain ⟨P, P', hP, hPP', hPBound, hPPrimeBound⟩ := hOneLeM.exists_bounded_change_of_basis hf
    obtain ⟨N₀, hN₀, hNLeDiscPow, -⟩ := hf.index
    have hOneLeDiscPow : (1 : ℝ) ≤ c * ((discr (F o)).natAbs : ℝ) ^ c := le_trans (by exact_mod_cast hN₀) hNLeDiscPow
    have hc0 : c ≠ 0 := by
      rintro h
      rw [h] at hOneLeDiscPow
      norm_num at hOneLeDiscPow
    have hDiscNeZero : ((discr (F o)).natAbs : ℝ) ≠ 0 := by
      exact_mod_cast Int.natAbs_ne_zero.mpr (discr_ne_zero (F o))
    have hLogDiscBound : Real.log (c * ((discr (F o)).natAbs : ℝ) ^ c) ≤ (Real.log c + c * C₀) * max 1 (J o) := by
      rw [Real.log_mul (by exact_mod_cast hc0) (pow_ne_zero _ hDiscNeZero), Real.log_pow]
      have h1 := le_mul_of_one_le_right (Real.log_natCast_nonneg c) (hL o)
      have h2 := mul_le_mul_of_nonneg_left (hdisc o) (Nat.cast_nonneg c : (0 : ℝ) ≤ c)
      linarith
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hOneLeM.pos
    have hLogMBound : Real.log M ≤ C * (C₁ + 1) * max 1 (J o) :=
      hM.trans (by nlinarith [mul_le_mul_of_nonneg_left (hL o) hCPos])
    have hLogDiscNonneg := Real.log_nonneg hOneLeDiscPow
    have hLogMNonneg := Real.log_nonneg hM1
    refine ⟨f, lam, P, P', hf, hP, hPP', fun a i => (hPBound a i).trans (by linarith),
      fun a i => (hPPrimeBound a i).trans (by linarith), fun a => ?_⟩
    have hlo := hOneLeM.inv_sq_le_minimum hf a
    have hhi := hOneLeM.lam_le_sq_mul_sq hf a
    have hpos : 0 < lam a := lt_of_lt_of_le (by positivity) hlo
    refine ⟨hpos, abs_le.mpr ⟨?_, ?_⟩⟩
    · have := Real.log_le_log (by positivity) hlo
      rw [Real.log_inv, Real.log_pow] at this
      push_cast at this
      linarith
    · have := Real.log_le_log hpos hhi
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at this
      push_cast at this
      linarith
  choose f lam P P' hf hfP hPP' hPBound hPPrimeBound hWeightPos11 using key
  refine ⟨f, lam, Matrix.of fun a i => ⟨fun o => P o a i, mem_subsystem_iff.mpr ⟨_, fun o => hPBound o a i⟩⟩,
    Matrix.of fun a i => ⟨fun o => P' o a i, mem_subsystem_iff.mpr ⟨_, fun o => hPPrimeBound o a i⟩⟩, _, ?_,
    fun o => ⟨hf o, hfP o, hWeightPos11 o⟩⟩
  ext a i o
  have h := congrFun (congrFun (hPP' o) a) i
  rw [Matrix.mul_apply] at h
  change value2 o _ = value2 o _
  rw [Matrix.mul_apply, map_sum]
  simpa [Matrix.one_apply, apply_ite (value2 o)] using h

open heightControlledRing in
theorem Frame.char_poly_coeff_mem_of_trace_powers {Ω : Type} {F K : Ω → Type} [∀ o, Field (F o)]
    [∀ o, NumberField (F o)] [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {J : Ω → ℝ}
    (η : ∀ o, Frame (F o) (K o)) {n : ℕ} (hn : ∀ o, (η o).degree3 = n) {u : ∀ o, K o}
    (hu : ∀ o, (η o).IsIntegralOverParameter (u o))
    (h : ∀ j, j < n → ∀ i, (fun o => ((η o).tracePoly (u o ^ (j + 1))).coeff i) ∈ heightControlledRing F J) (i j : ℕ) :
    (fun o => (((η o).charPoly (u o)).coeff j).coeff i) ∈ heightControlledRing F J := by
  classical
  set S := heightControlledRing F J
  have hr : ∀ r : ℕ, 0 < r → (fun o => -((r : F o))⁻¹) ∈ S := fun r _ =>
    neg_mem (inv_mem_regularSubalgebra (nat_cast_mem_of_log_le (fun _ => r) (Real.log r) fun o =>
      le_mul_of_one_le_right (Real.log_natCast_nonneg r) (le_max_left _ _)))
  have key : ∀ r, r ≤ n → ∀ i, (fun o => (((η o).charPoly (u o)).coeff (n - r)).coeff i) ∈ S := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
    intro hrn i
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · have h1 : ∀ o, ((η o).charPoly (u o)).coeff (n - 0) = 1 := fun o => by
        rw [Nat.sub_zero, ← hn o, ← (η o).natDegree_charPoly (u o)]
        exact ((η o).charPoly_monic (u o)).leadingCoeff
      simp only [h1, Polynomial.coeff_one]
      by_cases hi : i = 0
      · simp only [hi, ↓reduceIte]
        exact S.one_mem
      · simp only [hi, ↓reduceIte]
        exact S.zero_mem
    have hc : ∀ o, ((η o).charPoly (u o)).coeff (n - r) = Polynomial.C (-((r : F o))⁻¹) *
        ∑ k ∈ Finset.range r, ((η o).charPoly (u o)).coeff (n - k) * (η o).tracePoly (u o ^ (r - k)) := fun o => by
      have e := (hu o).charPoly_newton_identity (j := r) (by rw [hn o]; exact hrn)
      rw [hn o] at e
      rw [e, ← Polynomial.C_eq_natCast, ← mul_assoc, ← Polynomial.C_neg, ← Polynomial.C_mul]
      have : (r : F o) ≠ 0 := Nat.cast_ne_zero.mpr hr0.ne'
      field_simp
      simp
    have : (fun o => (((η o).charPoly (u o)).coeff (n - r)).coeff i) = (fun o => -((r : F o))⁻¹) *
        ∑ k ∈ Finset.range r, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i,
          (fun o => (((η o).charPoly (u o)).coeff (n - k)).coeff x.1) *
            (fun o => ((η o).tracePoly (u o ^ (r - k - 1 + 1))).coeff x.2) := by
      funext o
      rw [hc o, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
      simp only [Pi.mul_apply, Finset.sum_apply, Polynomial.coeff_mul]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Nat.sub_add_cancel (Nat.sub_pos_of_lt (Finset.mem_range.mp hk))]
    rw [this]
    refine mul_mem (hr r hr0) (sum_mem fun k hk => sum_mem fun x _ => mul_mem ?_ ?_)
    · exact ih k (Finset.mem_range.mp hk) (by have := Finset.mem_range.mp hk; omega) x.1
    · exact h _ (by have := Finset.mem_range.mp hk; omega) x.2
  by_cases hj : j ≤ n
  · simpa [Nat.sub_sub_self hj] using key (n - j) (Nat.sub_le n j) i
  · have h0 : ∀ o, ((η o).charPoly (u o)).coeff j = 0 := fun o =>
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(η o).natDegree_charPoly, hn o]; omega)
    simp only [h0, Polynomial.coeff_zero]
    exact S.zero_mem

end ArithmeticCore.FrobeniusProjectiveFiltration
