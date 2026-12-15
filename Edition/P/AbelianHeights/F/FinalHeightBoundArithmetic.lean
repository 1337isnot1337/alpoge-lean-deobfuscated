/- Reading edition
Bounds the discriminant error term between zero and an explicit factorial expression,
proves a real inequality absorbing presentation terms, and assembles these into the final
height bound.
-/

module
public import P.AbelianHeights.H.HeightProofStatementsAndReductions

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Neron2

open NumberField IsDedekindDomain Module FaltingsHeightBounds
open scoped Nat

namespace finalBoundAssembly

theorem height_bound_mono4 {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {g : ℕ}
    {m : ImportedTopFormModel L K g} {H H' : ℝ} (h : formIdealHeightBound m H) (le : H ≤ H') : formIdealHeightBound m H' := by
  obtain ⟨L₁, _, _, a, hL⟩ := h
  exact ⟨L₁, _, ‹_›, a, fun L' K' _ _ _ _ _ b hb => by
    obtain ⟨I, h₀, h₁, h₂⟩ := hL L' K' b hb
    exact ⟨I, h₀, h₁, h₂.trans le⟩⟩

theorem discriminantErrorTerm_bounds (D d : ℕ) :
    0 ≤ discriminantErrorTerm D d ∧ discriminantErrorTerm D d ≤ D * d * (D + D !) := by
  have h₁ : 0 ≤ Real.log D := Real.log_natCast_nonneg D
  have h₂ : 0 ≤ Real.log (D ! : ℕ) := Real.log_natCast_nonneg _
  have h₃ : Real.log D ≤ D := Real.log_le_self (Nat.cast_nonneg _)
  have h₄ : Real.log (D ! : ℕ) ≤ (D ! : ℕ) := Real.log_le_self (Nat.cast_nonneg _)
  unfold discriminantErrorTerm
  exact ⟨by positivity, mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (by positivity)⟩

theorem half_height_div_bound {h B delta7 X errorConst2 E c₁ T c₂ d k q g : ℝ} (hh : 2 * h ≤ B * delta7 + c₁)
    (hΔ : delta7 ≤ k * X + errorConst2) (hq : q = d * k) (hd : 1 ≤ d) (hk : 1 ≤ k) (hB : 0 ≤ B)
    (hBg : B ≤ g + 1) (hCD : 0 ≤ errorConst2) (hCE : errorConst2 ≤ E) (hc₁ : 0 ≤ c₁) (hCLe27 : c₁ ≤ T) :
    2 * h / q + c₂ ≤ B * (X / d) + ((g + 1) * E + T + c₂) := by
  have hdk : 1 ≤ d * k := one_le_mul_of_one_le_of_one_le hd hk
  have hdNe : d ≠ 0 := by positivity
  have hR : 0 ≤ B * errorConst2 + c₁ := by positivity
  have main : 2 * h / q ≤ B * (X / d) + (B * errorConst2 + c₁) := by
    rw [hq, div_le_iff₀ (by positivity)]
    have e : (B * (X / d) + (B * errorConst2 + c₁)) * (d * k) = B * X * k + (B * errorConst2 + c₁) * (d * k) := by
      field_simp
    have h₁ : B * delta7 ≤ B * (k * X + errorConst2) := mul_le_mul_of_nonneg_left hΔ hB
    have h₂ : B * errorConst2 + c₁ ≤ (B * errorConst2 + c₁) * (d * k) := le_mul_of_one_le_right hR hdk
    nlinarith
  have hBLe : B * errorConst2 ≤ (g + 1) * E :=
    (mul_le_mul_of_nonneg_right hBg hCD).trans (mul_le_mul_of_nonneg_left hCE (by linarith))
  linarith

end finalBoundAssembly

open finalBoundAssembly in
public theorem final_bound_assembly : finalBoundAssembly := by
  intro hCompare hMult hLevelAux hField hImported hdisc hrel M₁ M₂ C₁ C₂ hθ hEvalSmul n K _ A hClosure S hS m hm
  obtain ⟨_, hThetaSpec⟩ := hθ A.dim n
  obtain ⟨_, hEvalSmulSpec⟩ := hEvalSmul A.dim
  obtain ⟨M, hM2⟩ : ∃ M, 8 * M₁ A.dim n * M₂ A.dim = M := ⟨_, rfl⟩
  have hM : 0 < M := by rw [← hM2]; positivity
  have hEightDvd : 8 ∣ M := ⟨M₁ A.dim n * M₂ A.dim, by rw [← hM2, mul_assoc]⟩
  have h1 : M₁ A.dim n ∣ M := ⟨8 * M₂ A.dim, by rw [← hM2]; ring⟩
  have h2 : M₂ A.dim ∣ M := ⟨8 * M₁ A.dim n, by rw [← hM2]; ring⟩
  obtain ⟨_, hLevelSpec⟩ := hLevelAux M hM hEightDvd A.dim (finrank ℚ K)
  obtain ⟨σ, Ω, hOmegaPos, hPeriodRest⟩ := id hClosure
  obtain ⟨L, _, _, _, j, i, y, hGalois, hDegLe, hi, hy, hζ, hTorsion3, hunr⟩ :=
    hLevelSpec K A σ Ω S rfl rfl hOmegaPos hPeriodRest hS
  haveI := hGalois
  obtain ⟨F, _, _, ρ, ψ, hρ, hψ⟩ := hField M hM hEightDvd K A σ Ω hOmegaPos hPeriodRest L j i y hi hy hTorsion3
  obtain ⟨m', hmMem, hcoeff, hmSpec⟩ :=
    hImported A.dim K L A.functionField2 (thetaFunctionField hM ρ) ψ hψ m
  have hm' : m'.Regular2 := fun s => by rw [hmSpec]; exact hm _
  have hc : formIdealNonzero m := hMult n K A hClosure S hS m hm
  obtain ⟨hmul, hdn⟩ :=
    hCompare A.dim K L A.functionField2 (thetaFunctionField hM ρ) ψ m m' hψ hmMem hcoeff hmSpec
  obtain ⟨U, t, u, N, hUSpec⟩ := id hPeriodRest
  have hr := hrel M hM hEightDvd K A σ Ω U t u N hOmegaPos hUSpec L j i y hi hy hTorsion3
  have hst := hEvalSmulSpec M hM h2 Ω hOmegaPos L i y hy hζ hr F ρ hρ m' hm' (hmul.2 hc)
  have hh := hThetaSpec M hM h1 Ω hOmegaPos L i y hy
  obtain ⟨D, hD⟩ : ∃ D, torsionFieldDegreeBound2 M A.dim (finrank ℚ K) = D := ⟨_, rfl⟩
  rw [hD] at hDegLe hunr
  have hΔ := hdisc D (finrank ℚ K) K L rfl hDegLe S hunr
  have hrank : finrank ℚ K * finrank K L = finrank ℚ L := Module.finrank_mul_finrank ℚ K L
  have hRankQL : 0 < finrank ℚ L := Module.finrank_pos
  have hRankKL : 0 < finrank K L := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hrank; omega
  have hRankQK : 0 < finrank ℚ K := Module.finrank_pos
  have hRankLe : finrank ℚ L ≤ D * finrank ℚ K := by
    rw [← hrank, mul_comm]; exact Nat.mul_le_mul_right _ hDegLe
  have hCLe27 : (C₁ A.dim n M (finrank ℚ L) : ℝ) ≤
      ∑ d' ∈ Finset.range (D * finrank ℚ K + 1), (C₁ A.dim n M d' : ℝ) :=
    Finset.single_le_sum (f := fun d' => (C₁ A.dim n M d' : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hRankLe))
  have hBg : (A.dim : ℝ) / 2 + 1 / (n + 1 : ℝ) ≤ A.dim + 1 := by
    have : (1 : ℝ) / (n + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    linarith [(A.dim.cast_nonneg : (0 : ℝ) ≤ A.dim)]
  obtain ⟨hCD, hCE⟩ := discriminantErrorTerm_bounds D (finrank ℚ K)
  refine height_bound_mono4 (hdn _ hst) ?_
  simp only [degreeBound21, hM2, hD]
  push_cast
  exact half_height_div_bound hh hΔ (by exact_mod_cast hrank.symm) (by exact_mod_cast hRankQK)
    (by exact_mod_cast hRankKL) (by positivity) hBg hCD hCE (Nat.cast_nonneg _) hCLe27

end ArithmeticCore.AbelianHeights2.Neron2
