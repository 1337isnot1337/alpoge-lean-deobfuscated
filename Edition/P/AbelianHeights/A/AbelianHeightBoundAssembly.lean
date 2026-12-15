/- Reading edition
Proves the packaged abelian height bound by introducing the level, error, discriminant and
digit-sum data with their hypotheses, then extracting integrality information from the
theta input for each genus.
-/

module

public import P.AbelianHeights.F.FaltingsHeightUpperBounds

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain Module FaltingsHeightBounds

theorem height_bound_assembly2 : HeightBoundAssembly4 := by
  intro M₀ errorTerm D discrBound hθ h₁ h₂ h₃ h₄ h₅ h₆ g n d K _ A hd hg hClosure S hS m hm
  obtain ⟨_, hThetaSpec⟩ := hθ g n
  set M := 8 * M₀ g n
  have hM : 0 < M := by positivity
  obtain ⟨_, hDSpec⟩ := h₁ M hM (dvd_mul_right 8 _) g d
  set D' := D M g d
  have hDegSpec := h₄ D' d
  obtain ⟨σ, Ω, hOmegaPos, hTorsion⟩ := hClosure
  subst hg
  obtain ⟨L, _, _, _, j, i, y, _, hLSpec, hi, hy, hζ, hTorsion3, hunr⟩ :=
    hDSpec K A σ Ω S hd rfl hOmegaPos hTorsion hS
  obtain ⟨F, _, _, ρ, φ, hρ, hφ⟩ :=
    h₂ M hM (dvd_mul_right 8 _) K A σ Ω hOmegaPos hTorsion L j i y hi hy hTorsion3
  obtain ⟨m', hm', hle⟩ :=
    h₃ A.dim K L A.functionField2 (thetaFunctionField hM ρ) φ hφ (h₅ K A) m hm
  obtain ⟨U, t, u, N, hUSpec⟩ := id hTorsion
  have hMainEst := h₆ M hM (dvd_mul_right 8 _) K A σ Ω U t u N hOmegaPos hUSpec L j i y hi hy hTorsion3
  have hL := hThetaSpec M hM (dvd_mul_left (M₀ A.dim n) 8) (finrank ℚ L) Ω hOmegaPos L i y rfl hy hζ hMainEst
    F ρ hρ m' hm'
  have hdisc := hDegSpec K L hd hLSpec S hunr
  have hFinrankLe : finrank ℚ L ≤ D' * d := by
    rw [← Module.finrank_mul_finrank ℚ K L, hd, mul_comm]
    exact Nat.mul_le_mul_right d hLSpec
  set T := ∑ d' ∈ Finset.range (D' * d + 1), (errorTerm A.dim n M d' : ℝ)
  have hErrorLe : (errorTerm A.dim n M (finrank ℚ L) : ℝ) ≤ T :=
    Finset.single_le_sum (f := fun d' => (errorTerm A.dim n M d' : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hFinrankLe))
  have hn : (1 : ℝ) ≤ (finrank K L : ℝ) := by exact_mod_cast Module.finrank_pos
  set X := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|
  set k : ℝ := (finrank K L : ℝ)
  set B : ℝ := (A.dim : ℝ) + 1 / (n + 1 : ℝ)
  have hB : 0 ≤ B := by positivity
  have hMulAbs : B * discrBound D' d ≤ B * |discrBound D' d| := mul_le_mul_of_nonneg_left (le_abs_self _) hB
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hBoundNonneg : 0 ≤ B * |discrBound D' d| + T := add_nonneg (mul_nonneg hB (abs_nonneg _)) hT
  have hLogDiscrBound : B * Real.log |(discr L : ℝ)| + (errorTerm A.dim n M (finrank ℚ L) : ℝ) ≤
      k * (B * X + (B * |discrBound D' d| + T)) := by
    have h1 : B * Real.log |(discr L : ℝ)| ≤ B * (k * X + discrBound D' d) :=
      mul_le_mul_of_nonneg_left hdisc hB
    nlinarith
  have key : (k : EReal) * m.relFaltingsHeight2 ≤
      ((k * (B * X + (B * |discrBound D' d| + T)) : ℝ) : EReal) :=
    hle.trans (hL.trans (EReal.coe_le_coe_iff.2 hLogDiscrBound))
  have hbound := le_of_nat_mul_le (by linarith) key
  refine hbound.trans (EReal.coe_le_coe_iff.2 ?_)
  have hceil : B * |discrBound D' d| + T ≤ (heightBoundConstant M₀ errorTerm D discrBound A.dim n d : ℝ) := by
    unfold heightBoundConstant
    exact Nat.le_ceil _
  linarith

end ArithmeticCore.AbelianHeights2
