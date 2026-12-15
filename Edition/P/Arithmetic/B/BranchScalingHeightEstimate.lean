/- Reading edition
Uses branch scaling data for a bounded reduced basis family and compatible chart pair
selection to bound J by an iterated growth factor times datum size.
-/

module
public import P.Arithmetic.C.ChartTableNegativeLocalLogSumBound
public import P.Arithmetic.R.ReducedFamilyCompatiblePairTables
public import P.Arithmetic.B.BranchScalingUniformSizeLowerBound
public import P.Arithmetic.W.WeightedSetupConstantBounds

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open ArithmeticCore.V.Vojta
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {Γ : ℕ → ℕ} {hT : ChartTreeHypotheses} {s : WeightedBasisSetup} {d b : ℕ} {ψ φ : Type}

theorem ChartFrameData.BranchScalingData.height_lt_iterated_jump_mul_size [Finite ψ] [Finite φ] (hΓ : IsWittGluingLogBound Γ) (hs : s.Admissible5)
    (hb : s.PolynomialSizeBound b) (hd : d ≤ b) {V : ReducedBasisFamily hT s d Unit} (hV : V.PolynomialSizeBound b) {m : ℕ} (hm : 0 < m)
    (hmb : m ≤ b) (hψ : Nat.card ψ ≤ b) (hφ : Nat.card φ ≤ b) {c : ChartPairSelection s ψ φ} (hc : c.PolynomialSizeBound b)
    (hp : c.power = s.coverExponent) (hl : ∀ i, c.lines i = ChartFrameData.selectedBranchLines (c.vertices i))
    (F : (V.C ()).BranchScalingData c (V.lam ()) ((m : ℝ)⁻¹ * V.J ())) :
    V.J () < ((jump2^[7] Γ)^[100] b : ℕ) * (V.X ()).size := by
  set H := jump2^[7] Γ with hHDef
  have hG : Good Γ := hΓ.1
  have hH : Good H := hG.jump_iterate_step_bounded 7
  set b' := H^[5] b with hBPrimeDef3
  have h1b : 1 ≤ b := by omega
  obtain ⟨t, ht⟩ := hV.exists_compatible_chart_pair_tables hG hs hb hd c hp (δ := (m : ℝ)⁻¹) (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hm)) (fun _ : Unit => F)
  obtain ⟨hSmooth, hMapEq, hbase, hNondeg, hSmoothData2⟩ := ht ()
  have hJNonneg := V.one_le_bound3 ()
  have hB : 0 ≤ (m : ℝ)⁻¹ * V.J () := by positivity
  have hInvMulLe : (m : ℝ)⁻¹ * V.J () ≤ V.J () :=
    mul_le_of_le_one_left (by linarith) (inv_le_one_of_one_le₀ (by exact_mod_cast hm))
  obtain ⟨hU, hq⟩ := F.stack_and_matrix_size_bounds hB hInvMulLe
  obtain ⟨hLeadBound, hRelationBound2, hRelationAux⟩ := hMapEq.stack_and_matrix_size_bounds hG hb hd hV hc (hU.trans h1b) (hq.trans h1b)
  have hIterLeH : jump2^[6] Γ b ≤ H b := hG.jump_iterate_mono 6 1 b
  have hLeB : ∀ {x}, x ≤ H b → x ≤ b' := fun hx => hH.up (i := 1) (j := 5) (by rwa [Function.iterate_one]) (by norm_num)
  have hBLeB : b ≤ b' := hH.of_le2 (b := b) 5 le_rfl
  have hg : s.σ.g ≤ b := hb.model.genus2
  have hb' : 32 * (8 * s.σ.g - 8) * m ≤ b' :=
    hH.val_prod_le_add (hH.val_prod_le_add (hH.le_iterate_add_two_of_le_thousand2 (i := 1) (by norm_num))
      (hH.scheme_sub_le_sum_pair (hH.val_prod_le_add (hH.le_iterate_add_two_of_le_thousand2 (i := 0) (by norm_num)) (hH.of_le2 2 hg)))) (hH.of_le2 4 hmb)
  have hIterLeIter : jump2^[3] Γ b' ≤ H^[6] b := hG.le_succ_iterate_of_le_jump_level (l := 7) (by norm_num) le_rfl
  have hA : H b * jump2^[3] Γ b' ≤ H^[100] b :=
    hH.up (hH.val_prod_le_add (i := 6) (hH.up (i := 1) (by rw [Function.iterate_one]) (by norm_num)) hIterLeIter) (by norm_num)
  have hJumpLe2 : jump2^[3] Γ b' ≤ H^[100] b := hH.up hIterLeIter (by norm_num)
  have hSB : s.frameScalingBound ≤ (H b : ℕ) :=
    (WeightedBasisSetup.PolynomialSizeBound.frame_scaling_bound_le hG (i := 0) (b := b) hb).trans
      (Nat.cast_le.mpr (hG.le_jump_iterate_of_le_count (k := 1) (hG.le_jump_of_billion_iterates (n := 40) (by norm_num) le_rfl) (by norm_num)))
  simp only [← hHDef] at hLeadBound hRelationBound2 hRelationAux
  clear_value b' H
  by_contra hlt
  have hSizeLe : ((H^[100] b : ℕ) : ℝ) * (V.X ()).size ≤ V.J () := not_lt.mp hlt
  have hsize := (V.X ()).one_le_size
  have hpos : (0 : ℝ) < (jump2^[3] Γ b' : ℕ) := by exact_mod_cast ((hG.jump_iterate_step_bounded 3).lowerTail b').trans_le' (Nat.zero_le _)
  have hMulLe : ((H b : ℕ) : ℝ) * (jump2^[3] Γ b' : ℕ) ≤ (H^[100] b : ℕ) := by exact_mod_cast hA
  have hJumpLeReal : ((jump2^[3] Γ b' : ℕ) : ℝ) ≤ (H^[100] b : ℕ) := by exact_mod_cast hJumpLe2
  have hD : (V.X ()).size ≤ V.J () / (jump2^[3] Γ b' : ℕ) := by
    rw [le_div_iff₀ hpos]
    calc (V.X ()).size * (jump2^[3] Γ b' : ℕ) ≤ (H^[100] b : ℕ) * (V.X ()).size := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hJumpLeReal (by linarith)
      _ ≤ V.J () := hSizeLe
  have hHLeDiv : ((H b : ℕ) : ℝ) ≤ V.J () / (jump2^[3] Γ b' : ℕ) := by
    rw [le_div_iff₀ hpos]
    exact hMulLe.trans ((le_mul_of_one_le_right (Nat.cast_nonneg _) hsize).trans hSizeLe)
  have hApprox := ChartPairTables.negative_local_log_sum_lt hΓ hT (by omega) (by rw [(V.X ()).finrank_eq]; exact hd.trans hBLeB) hJNonneg
    (hb.mono hBLeB) (hψ.trans hBLeB) (hφ.trans hBLeB) (hc.mono hBLeB) hSmooth
    ⟨hbase.mono (hLeB hIterLeH), hLeadBound.mono (hLeB le_rfl), fun p => (hNondeg p).mono (hLeB hIterLeH),
      fun _ _ _ => trivialSize_le _, fun _ _ _ => trivialSize_le _⟩
    (by rintro (p | f) z hz
        · exact hLeB (hIterLeH.trans' (hSmoothData2 p z hz))
        · exact hLeB (hRelationBound2 f z hz))
    (fun f => hLeB (hRelationAux f))
    (fun v => .inr (F.infiniteLabel v)) (fun w => F.finiteLabel w.maximalIdeal)
    ((V.X ()).log_discriminant_le_size.trans hD)
    (fun w z hz => by
      have := hMapEq.finite_place_selective_stack_le_one F hl (V.reduced ()) w.maximalIdeal z hz
      rwa [FinitePlace.mk_maximalIdeal] at this)
    (fun v z hz => (hMapEq.infinite_place_selective_stack_le F hl (V.reduced ()) v z hz).trans
      (hSB.trans (hHLeDiv.trans (by linarith [Real.add_one_le_exp (V.J () / (jump2^[3] Γ b' : ℕ))]))))
  rw [hMapEq.negative_local_log_sum_eq F] at hApprox
  have hK : (0 : ℝ) < (8 * s.σ.g - 8 : ℕ) := by
    have := s.σ.two_le
    exact_mod_cast (by omega : 0 < 8 * s.σ.g - 8)
  have hBound : 32 * ((8 * s.σ.g - 8 : ℕ) : ℝ) * m ≤ (b' : ℕ) := by exact_mod_cast hb'
  have hDGeOne : (1 : ℝ) ≤ d := by
    rw [← (V.X ()).finrank_eq]
    exact_mod_cast Module.finrank_pos
  have hLogBound := F.auxiliary_structure_of_components
  have hL : 0 ≤ Real.log F.q - 2 * Real.log F.U := hLogBound.trans' (div_nonneg hB (by positivity))
  have hDivLe : V.J () / (b' : ℕ) ≤ (m : ℝ)⁻¹ * V.J () / (32 * (8 * s.σ.g - 8 : ℕ)) := by
    calc V.J () / (b' : ℕ) ≤ V.J () / (32 * ((8 * s.σ.g - 8 : ℕ) : ℝ) * m) :=
          div_le_div_of_nonneg_left (by linarith) (by positivity) hBound
      _ = (m : ℝ)⁻¹ * V.J () / (32 * (8 * s.σ.g - 8 : ℕ)) := by field_simp
  exact lt_irrefl _ ((hLogBound.trans (le_mul_of_one_le_left hL hDGeOne)).trans_lt (hApprox.trans_le hDivLe))

end ArithmeticCore.FrobeniusProjectiveFiltration
