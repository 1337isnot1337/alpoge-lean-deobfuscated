/- Reading edition
Shows integral basis pairs remain so under a larger constant, and builds a reduced
integral spanning basis of a bounded frame subspace with bounded-height transition
coefficients and controlled scaling weights.
-/

module
public import P.Arithmetic.F.FrameLatticeBasisHeightControl
public import P.Arithmetic.S.SuccessiveMinimaFromBoundedBasis

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain StatementData
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

private theorem integral_basis_pair_mono {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {E : Submodule F K} {Λ : Submodule (𝓞 F) K} {N : InfinitePlace F → K → ℝ} {Q Q' : ℝ} {f : Fin n → K}
    {lam : Fin n → ℝ} (h : IsReducedBasis E Λ N Q f lam) (hQ : Q ≤ Q') (hN : ∀ v x, 0 ≤ N v x) :
    IsReducedBasis E Λ N Q' f lam where
  linearIndependent := h.linearIndependent
  span_eq := h.span_eq
  mem := h.mem
  index := by
    obtain ⟨N₀, h0, hle, hs⟩ := h.index
    exact ⟨N₀, h0, hle.trans hQ, hs⟩
  norm_le := h.norm_le
  abs_le_inv_diag_add v c a := (h.abs_le_inv_diag_add v c a).trans (mul_le_mul_of_nonneg_right hQ (hN v _))

theorem FrameSystem.exists_reduced_integral_basis {G : ℕ → ℕ} (hG : Good G) {b : ℕ} {F K : Type} [Field F] [NumberField F]
    [Field K] [Algebra F K] {Φ : Type} [Finite Φ] {J : ℝ} {S : FrameSystem F K Φ} {E : Submodule F K}
    {k m n D B : ℕ} {u : Fin m → K} (hΦ : Nat.card Φ ≤ b) (hm : m ≤ b) (hn : n ≤ b) (hB : B ≤ b)
    (hd : finrank ℚ F ≤ b) (hNormComparison : n * D ≤ B) (hdisc : Real.log (discr F).natAbs ≤ max 1 J)
    (hE : S.FrameBounds E k n D) (hu : LinearIndependent F u) (hSpan : Submodule.span F (Set.range u) = E)
    (hStepError : ∀ c (γ : Fin m → ℕ), ∑ a, γ a ≤ n → (scaledHeightSize F J).doubleCoverPoly.size
      ((S.frame c).tracePoly (∏ a, (S.frame c).triv k (u a) ^ γ a)) ≤ b) :
    ∃ (f : Fin m → K) (lam : Fin m → ℝ) (P : Matrix (Fin m) (Fin m) F),
      IsReducedBasis E (S.levelLattice E k) (S.norm B k)
        ((jump2^[2] G b : ℕ) * ((discr F).natAbs : ℝ) ^ jump2^[2] G b) f lam ∧
      (∀ a, f a = ∑ c, P a c • u c) ∧ (∀ a c, (scaledHeightSize F J).size (P a c) ≤ jump2^[2] G b) ∧
      ∀ a, 0 < lam a ∧ |Real.log (lam a)| ≤ (jump2^[2] G b : ℕ) * max 1 J := by
  set L := max 1 J with hLDef
  have hL : (1 : ℝ) ≤ L := le_max_left _ _
  have hH := hG.jump2
  set c := jump2 G b with hcEq
  set q := jump2^[2] G b with hqDef2
  have hcBound3 : 2 ≤ c := by have := hH.add_two_le_growth b; omega
  have hPowFortyOne : G^[1 + 40] b ≤ c := hG.le_jump_of_billion_iterates (by norm_num) le_rfl
  have hcAux : 11 * c ≤ q := by
    have h1 : c ≤ (jump2 G)^[2] b := hH.up (i := 1) le_rfl (by omega)
    have h2 : 11 ≤ (jump2 G)^[2] b := hH.le_iterate_add_two_of_le_thousand2 (i := 0) (by norm_num)
    exact hG.le_next_jump_of_billion_iterates (k := 1) (n := 3) (by norm_num) (hH.val_prod_le_add h2 h1)
  obtain ⟨M, hM, hSwap⟩ := FrameSystem.exists_bounded_lattice_basis_of_traces hG (i := 1) (hG.of_le2 1 hΦ) (hG.of_le2 1 hm)
    (hG.of_le2 1 hn) (hG.of_le2 1 hB) (hG.of_le2 1 hd) hNormComparison hE hu hSpan
    fun c γ hγ j => (scaledHeightSize F J).size_coeff_le_iterate hG (i := 0) (hStepError c γ hγ) j
  obtain ⟨f, lam, hf⟩ := hSwap.exists_integral_basis_pair_of_bounds hG hd hm (fun v s t => FrameSystem.norm_add_le4 s t)
    (fun v a s => FrameSystem.norm_smul2 a s)
  obtain ⟨P, -, hP, -, hPSpec, -⟩ := hSwap.exists_bounded_change_of_basis hf
  have hD1 : (1 : ℝ) ≤ ((discr F).natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 (discr_ne_zero F)
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hcLarge : (c : ℝ) ≤ c * L := le_mul_of_one_le_right hc0.le hL
  have hLogQ2 : Real.log ((c : ℝ) * ((discr F).natAbs : ℝ) ^ c) ≤ 2 * (c * L) := by
    rw [Real.log_mul hc0.ne' (pow_ne_zero _ (by positivity)), Real.log_pow]
    have h1 := Real.log_le_self hc0.le
    have h2 := mul_le_mul_of_nonneg_left hdisc hc0.le
    linarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hSwap.pos
  have hLogM2 : Real.log M ≤ c * L :=
    hM.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hPowFortyOne) (zero_le_one.trans hL))
  have hLogMNonneg3 := Real.log_nonneg hM1
  have hqAux4 : 11 * (c * L) ≤ q * L := by
    have := mul_le_mul_of_nonneg_right (by exact_mod_cast hcAux : ((11 * c : ℕ) : ℝ) ≤ q) (zero_le_one.trans hL)
    push_cast at this
    linarith
  have hcProp : c ≤ q := by omega
  refine ⟨f, lam, P, integral_basis_pair_mono hf ?_ fun v x => FrameSystem.norm_nonneg2 x, hP,
    fun a i => scaled_height_size_le_iff.mpr ((hPSpec a i).trans (by linarith)), fun a => ?_⟩
  · exact mul_le_mul (by exact_mod_cast hcProp) (pow_le_pow_right₀ hD1 hcProp) (by positivity) (by positivity)
  have hlo := hSwap.inv_sq_le_minimum hf a
  have hhi := hSwap.lam_le_sq_mul_sq hf a
  have hMBound : (0 : ℝ) < M := by exact_mod_cast hSwap.pos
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

end ArithmeticCore.FrobeniusProjectiveFiltration
