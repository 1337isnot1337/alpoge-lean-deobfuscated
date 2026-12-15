/- Reading edition
Uses algebraicity of Weierstrass ℘ values at torsion points to establish algebraicity of
complex multipliers relating compatible period lattices.
-/

module
public import P.Consequences.O.OverlatticeInvariantsByCosetSumsPart3
public import P.Consequences.P.PeriodLatticeRescalingLawsPart3
public import P.Consequences.I.IntermediateLatticeIsPeriodLatticePart3
public import P.Consequences.A.AlgebraicityOfEllipticTorsionCoordinatesPart3

@[expose] public section

namespace ArithmeticResults

open WeierstrassCurve WeierstrassCurve.Affine

private theorem embedding_mem_algebraic_closure {F : Type} [Field F] [NumberField F] (σ : F →+* ℂ)
    (a : F) : σ a ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic a).algHom σ.toRatAlgHom)

private theorem torsion_p_mem_algebraic_closure (hU : CompatiblePeriodPairExists)
    (hF : WeierstrassPFiberDescription) {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (σ : F →+* ℂ) (hΔ : W.Δ ≠ 0) {L : PeriodPair} (hL : IsCompatiblePeriodPair (W.map σ) L) {n : ℕ}
    (hn : 0 < n) {t : ℂ} (ht : t ∉ L.lattice) (hnt : (n : ℂ) * t ∈ L.lattice) :
    L.weierstrassP t ∈ algebraicClosure ℚ ℂ := by
  obtain ⟨h, hP⟩ := weierstrassPoint_exists_some hF hL ht
  have hmul : weierstrassPoint (W.map σ) L ((n : ℂ) * t) = n • weierstrassPoint (W.map σ) L t := by
    rw [← nsmul_eq_mul]
    exact map_nsmul (weierstrassUniformizationHom hF hL) n t
  have h0 : n • (Point.some _ _ h : (W.map σ).toAffine.Point) = 0 := by
    rw [← hP, ← hmul]
    exact (weierstrassPoint_eq_zero_iff hF hL _).2 hnt
  have hx := (torsion_coords_algebraic_over_rat hU hF W σ hΔ hn h h0).1
  have hP' : L.weierstrassP t = uniformizationX (W.map σ) L t + σ W.b₂ / 12 := by
    rw [uniformizationX, map_b₂]
    ring
  rw [hP']
  exact add_mem (mem_algebraicClosure_iff.2 hx)
    (div_mem (embedding_mem_algebraic_closure σ _) (ofNat_mem _ 12))

theorem period_multiplier_is_algebraic (hU : CompatiblePeriodPairExists) (hF : WeierstrassPFiberDescription) :
    PeriodMultiplierAlgebraicity := by
  intro F _ _ W₁ W₂ σ α hΔ₁ hDelta2 ⟨L₁, L₂, hL₁, hL₂, hα⟩
  rcases eq_or_ne α 0 with rfl | hα0
  · exact isAlgebraic_zero
  obtain ⟨L', hL', hg₂, hg₃, -⟩ := exists_rescaled_period_pair L₂ hα0
  have hle : L₁.lattice ≤ L'.lattice := fun z hz => (hL' z).2 (hα z hz)
  obtain ⟨s, hs⟩ := exists_nonzero_lattice_coset_reps hle
  obtain ⟨n, hn, hNSpec⟩ := exists_pos_mul_mem_of_lattice_le hle
  have hP : ∀ t ∈ s, L₁.weierstrassP t ∈ algebraicClosure ℚ ℂ := fun t ht =>
    torsion_p_mem_algebraic_closure hU hF W₁ σ hΔ₁ hL₁ hn (hs.2.1 t ht).2
      (hNSpec t (hs.2.1 t ht).1)
  have hG2Mem : L₁.g₂ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₁.1, map_c₄]
    exact div_mem (embedding_mem_algebraic_closure σ _) (ofNat_mem _ 12)
  have hG3Mem : L₁.g₃ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₁.2, map_c₆]
    exact div_mem (embedding_mem_algebraic_closure σ _) (ofNat_mem _ 216)
  have hG2Alg2 : L₂.g₂ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₂.1, map_c₄]
    exact div_mem (embedding_mem_algebraic_closure σ _) (ofNat_mem _ 12)
  have hG3Alg2 : L₂.g₃ ∈ algebraicClosure ℚ ℂ := by
    rw [hL₂.2, map_c₆]
    exact div_mem (embedding_mem_algebraic_closure σ _) (ofNat_mem _ 216)
  have h4 : α ^ 4 * L₂.g₂ ∈ algebraicClosure ℚ ℂ := by
    rw [← hg₂, g2_eq_add_coset_sum hs]
    exact add_mem hG2Mem (sum_mem fun t ht =>
      sub_mem (mul_mem (ofNat_mem _ 60) (pow_mem (hP t ht) 2)) (mul_mem (ofNat_mem _ 5) hG2Mem))
  have hAlphaG3Mem : α ^ 6 * L₂.g₃ ∈ algebraicClosure ℚ ℂ := by
    rw [← hg₃, g3_eq_add_coset_sum hs]
    exact add_mem hG3Mem (sum_mem fun t ht => sub_mem (sub_mem
      (mul_mem (ofNat_mem _ 140) (pow_mem (hP t ht) 3))
      (mul_mem (mul_mem (ofNat_mem _ 21) hG2Mem) (hP t ht))) (mul_mem (ofNat_mem _ 14) hG3Mem))
  by_cases h2 : L₂.g₂ = 0
  · have h3 : L₂.g₃ ≠ 0 := by
      intro h3
      apply hDelta2
      rw [hL₂.1] at h2
      rw [hL₂.2] at h3
      have hc := (W₂.map σ).c_relation
      have hc₄ : (W₂.map σ).c₄ = 0 := by linear_combination 12 * h2
      have hC6Zero : (W₂.map σ).c₆ = 0 := by linear_combination 216 * h3
      rw [hc₄, hC6Zero, map_Δ] at hc
      exact (map_eq_zero σ).1 (by linear_combination hc / 1728)
    refine IsAlgebraic.of_pow (n := 6) (by norm_num) (mem_algebraicClosure_iff.1 ?_)
    rw [show α ^ 6 = α ^ 6 * L₂.g₃ / L₂.g₃ by field_simp]
    exact div_mem hAlphaG3Mem hG3Alg2
  · refine IsAlgebraic.of_pow (n := 4) (by norm_num) (mem_algebraicClosure_iff.1 ?_)
    rw [show α ^ 4 = α ^ 4 * L₂.g₂ / L₂.g₂ by field_simp]
    exact div_mem h4 hG2Alg2

end ArithmeticResults
