/- Reading edition
Shows that over an ultrametric field with unit-norm roots of unity and bounded theta, some
4-torsion shift has norm exactly one. Also derives the partition property when two is
invertible.
-/

import P.AdditionalResults.S.StandalonePairImportBundle
import P.AdditionalResults.P.PrimitiveRootCompatibility
import P.AdditionalResults.A.AbstractThetaRelationsAndCoordinates
import P.AdditionalResults.I.IntegerMatrixPairAction
import P.AdditionalResults.P.PadicUnitPredicate
import P.AdditionalResults.A.AlmostAllPrimesIntegral
import P.AdditionalResults.F.FiniteOrbitImpliesAlgebraic
import P.AdditionalResults.R.ResidueMapsOfAlgebraicNumbers
import P.AdditionalResults.L.LevelSquareThetaAdditionLaw
import P.AdditionalResults.A.AlgebraicNumberValuedFamily
import P.AdditionalResults.N.NonvanishingLevelFourCoordinates
import P.AdditionalResults.D.DyadicTorsionFrobeniusReduction

set_option linter.unusedSectionVars false
open Matrix Transcendence.K Torsion5 Jacobian2 AbelianVarietyArithmetic Torsion5.TwistedTheta Polynomial
noncomputable section
namespace diagonalEqualizer.K.Injectivity

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type}

theorem exists_unit_norm_shift [NormedField k] [IsUltrametricDist k] {E : ℚ → k} {θ : RatCharSpace n → k} (h : RiemannThetaRelations E θ) (t : ‖(2 : k)‖ = 1)
    (u : ∀ s, ‖E s‖ = 1) (le : ∀ a, ‖θ a‖ ≤ 1) (s : ∀ a, hYBound8 a → ∃ b, 2 • b ∈ intLattice n ∧ ‖θ (a + b)‖ = 1)
    (ne : ∀ a, ∃ b : LayeredIndex n 4, θ (a + hpq2 b) ≠ 0) (a : RatCharSpace n) : ∃ b : LayeredIndex n 4, ‖θ (a + hpq2 b)‖ = 1 := by
  choose ν hν using fun A => Finite.exists_max fun i : LayeredIndex n 4 => ‖θ (A + hpq2 i)‖
  have hThetaMaxA (A β) (m : 4 • β ∈ intLattice n) : ‖θ (A + β)‖ ≤ ‖θ (A + hpq2 (ν A))‖ := by
    obtain ⟨i, w, e⟩ := exists_quarter_period_rep E m
    simpa [T, u] using (congrArg norm (e θ h.thetaRel A)).trans_le (by simpa [T, u] using hν A i)
  have m := fun i : LayeredIndex n 4 => nsmul_torsion_rep_mem four_ne_zero i
  have up {A A'} (l : A - A' ∈ intLattice n) : ‖θ (A + hpq2 (ν A))‖ ≤ ‖θ (A' + hpq2 (ν A'))‖ := by
    convert hThetaMaxA A' (A - A' + hpq2 (ν A)) (smul_add 4 (A - A') _ ▸ add_mem (nsmul_mem l 4) (m _)) using 3
    abel
  obtain ⟨N, z, o⟩ := exists_nsmul_mem_int_lattice a
  have := NeZero.mk z
  obtain ⟨c, hc⟩ := Finite.exists_min fun c : LayeredIndex n N => ‖θ (hpq2 c + hpq2 (ν (hpq2 c)))‖
  have lo (A) (o : N • A ∈ intLattice n) : ‖θ (hpq2 c + hpq2 (ν (hpq2 c)))‖ ≤ ‖θ (A + hpq2 (ν A))‖ :=
    (LatticeResidues.exists_residue_mod_lattice z o).elim fun b l => (hc b).trans (up (neg_sub A _ ▸ neg_mem l))
  refine ⟨ν a, (le _).antisymm (le_trans ?_ (lo a o))⟩
  have l := lo (2 • hpq2 c) (smul_comm N 2 (hpq2 c) ▸ nsmul_mem (nsmul_torsion_rep_mem z c) 2)
  generalize hpq2 c = B at l ⊢
  obtain ⟨x, x₁, x₂⟩ := s 0 ⟨0, by simp⟩
  obtain ⟨y, y₁, y₂⟩ := s (-hpq2 (ν (2 • B))) (hYBound8.neg2 ⟨2, m _⟩)
  have m₁ := m (ν (2 • B))
  generalize hpq2 (ν (2 • B)) = β at l y₂ m₁
  obtain ⟨δ, rfl⟩ : ∃ δ, y = 2 • δ := ⟨(2 : ℚ)⁻¹ • y, by module⟩
  replace y₁ : 4 • δ ∈ intLattice n := by rwa [smul_smul] at y₁
  have e := congrArg norm (h.exists_torsion_shift_prod_norm_le ![B + (β - δ - x), -(B + (β - δ + x)), -(B + δ), -(B + δ)])
  rw [show ∑ j, ![B + (β - δ - x), -(B + (β - δ + x)), -(B + δ), -(B + δ)] j = (2 : ℚ) • -(B + δ + x) by
    simp only [Fin.sum_univ_four, cons_val]; module, inv_smul_smul₀ two_ne_zero] at e
  simp only [Fin.prod_univ_four, cons_val, norm_mul, norm_pow, t, show B + (β - δ - x) - -(B + δ + x) = 2 • B + β by module,
    show -(B + (β - δ + x)) - -(B + δ + x) = -β + 2 • δ by module, show -(B + δ) - -(B + δ + x) = 0 + x by module,
    x₂, y₂, one_pow, mul_one, one_mul] at e
  have p : 0 < ‖θ (B + hpq2 (ν B))‖ := (ne B).elim fun b o => (norm_pos_iff.2 o).trans_le (hν B b)
  have : ‖θ (2 • B + β)‖ ≤ ‖θ (B + hpq2 (ν B))‖ ^ 4 := e.trans_le
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b _ => by
      have b₁ := four_smul_mem_of_two_smul_mem (nsmul_torsion_rep_mem two_ne_zero b)
      have x₃ := four_smul_mem_of_two_smul_mem x₁
      have hThetaMaxB (γ) (o : 4 • γ ∈ intLattice n) : ‖θ (-(B + γ) + hpq2 b)‖ ≤ ‖θ (B + hpq2 (ν B))‖ := by
        rw [← h.thetaRel.even, show -(-(B + γ) + hpq2 b) = B + (γ - hpq2 b) by abel]
        exact hThetaMaxA _ _ (smul_sub 4 γ _ ▸ sub_mem o b₁)
      have a₁ := hThetaMaxA B (β - δ - x + hpq2 b) (by simpa only [smul_add, smul_sub] using add_mem (sub_mem (sub_mem m₁ y₁) x₃) b₁)
      have a₂ := hThetaMaxB (β - δ + x) (by simpa only [smul_add, smul_sub] using add_mem (sub_mem m₁ y₁) x₃)
      have a₃ := hThetaMaxB δ y₁
      simp only [norm_mul, u, one_mul, add_assoc B, pow_succ, pow_zero]
      gcongr)
  by_contra! o
  exact (l.trans this).not_gt (pow_lt_self_of_lt_one₀ p o (by decide))

theorem partition_path_of_char_ne_two [Field k] {E : ℚ → k} {θ : RatCharSpace n → k} (h : RiemannThetaRelations E θ) (t : (2 : k) ≠ 0) (s : SubFamily θ)
    (ne : ∀ a, ∃ b : LayeredIndex n 4, θ (a + hpq2 b) ≠ 0) : NonvanishingOnTorsionCosets 2 θ := fun a => by
  obtain ⟨i, o⟩ := ne (-a)
  obtain ⟨x, x₁, x₂⟩ := s (hpq2 i) ⟨2, nsmul_torsion_rep_mem four_ne_zero i⟩
  obtain ⟨b, b₁, b₂⟩ := exists_half_shift_theta_ne_zero h t ![-a + hpq2 i, -a + hpq2 i, hpq2 i + x, -(hpq2 i + x)] (fun j => by
    fin_cases j
    exacts [o, o, x₂, (h.thetaRel.even _).trans_ne x₂]) 2
  refine ⟨x + b, smul_add 2 x b ▸ add_mem x₁ b₁, ?_⟩
  convert b₂ using 2
  simp only [Fin.sum_univ_four, cons_val]
  module

end diagonalEqualizer.K.Injectivity

end
