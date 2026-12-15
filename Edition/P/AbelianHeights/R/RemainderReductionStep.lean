/- Reading edition
Proves that exceptional loci grow monotonically in the exponent and that a nonvanishing
determinant forces a nonzero base value, then assembles these into the remainder reduction
step for projection lifts.
-/

module
public import P.AbelianHeights.P.ProjectionLiftConeConstruction

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
open MvPolynomial ArithmeticCore.V.Vojta NumberField Height Module Fintype

namespace GradedHeightReduction

theorem exceptional_mono {e e' : ℕ} {σ F : Type} [CommRing F] {t : σ → F} (h : Exceptional2 e t) (he : e ≤ e') :
    Exceptional2 e' t := by
  obtain ⟨H, hH, hb, h0⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans he, hb.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, h0⟩

variable {ι α β γ K : Type} [Fintype α] [Fintype β] [Fintype γ] [Field K] [CharZero K]

theorem projectionLift_root_spec {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι}
    (π : WeightedAlgebraicPresentation s ρ w θ u v n) {S : Type} [Field S] {t : Fin (n + 2) → S} {y : S}
    (hΔ : aeval t π.Δ ≠ 0) (hF : π.F.eval₂ (aeval (R := ℤ) t).toRingHom y = 0)
    (hnum : (π.num none).eval₂ (aeval (R := ℤ) t).toRingHom y = aeval t π.Δ) : t ≠ 0 := by
  rintro rfl
  have hz : ∀ (p : MvPolynomial (Fin (n + 2)) ℤ) (d : ℕ), p.IsHomogeneous d → 0 < d →
      aeval (0 : Fin (n + 2) → S) p = 0 := by
    intro p d hp hd
    rw [show (0 : Fin (n + 2) → S) = fun _ => 0 from rfl, aeval_zero', constantCoeff_eq, hp.coeff_eq_zero (d := 0) (by simp; omega), map_zero]
  have hN : 0 < π.F.natDegree := by
    by_contra h0
    have h1 : π.F = 1 := π.monic.1.natDegree_eq_zero.1 (by omega)
    rw [h1, Polynomial.eval₂_one] at hF
    exact one_ne_zero hF
  have hy : y = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, Finset.sum_eq_zero] at hF
    · have : y ^ π.F.natDegree = 0 := by simpa [π.monic.1.coeff_natDegree] using hF
      exact (pow_eq_zero_iff hN.ne').1 this
    · intro i hi
      rw [Finset.mem_range] at hi
      have := hz _ _ (π.homogeneous.2.1 i hi.le) (Nat.mul_pos (by omega) π.ne_zero.1)
      simp [this]
  subst hy
  rw [Polynomial.eval₂_at_zero] at hnum
  apply hΔ
  rw [← hnum]
  rcases π.homogeneous.2.2 none 0 with h | ⟨d, hd, h⟩
  · simp [h]
  · simpa using hz _ d h (by simp at hd; omega)

theorem remainderReductionStep_holds (hC : projectionCone_bounded) (hS : projectionCone_wittBound) (hE : exceptional_of_vanishing_offset)
    (hH : heightBoundFromLinearForms) : GradedHeightReduction := by
  intro hFAux G G' hL hT hSB hDetermined E s ρ b ι α β γ _ _ _ _ _ w θ u v T hProdLe hcard hy h1 hu hv hInvariant F _ _ x hMonicRel hx
  have hG := hL.1
  obtain ⟨n, ⟨π⟩⟩ := hDetermined E s ρ ι α β γ w θ u v T hProdLe (by omega) hy h1 hu hv
  have hAux := hFAux ι α β γ E.K s (G s) ρ b n w θ u v π h1 hInvariant
  obtain ⟨a₀, ha₀⟩ := h1
  by_cases hoff : aeval x π.off = 0
  · left
    refine exceptional_mono (hE G E s (G s) ι w (θ ∘ T) π.off F x hG hT.1 hProdLe hy π.size.2.2.2.2.2.2
      π.ne_zero.2.2.2.2 hx hoff) ?_
    have h2 : s + G s ≤ G^[2] s := hG.val_add_le (hG.le_growth_iterate 1 s) le_rfl
    exact ((hG.iterate_mono_step 3 h2).trans (hG.iterate_growth_le_tower (by norm_num) le_rfl)).trans (hL.2 s)
  right
  obtain ⟨t, y, hΔ, hy2, hnum⟩ := π.jet_block_map_eq_top F x hx hoff
  obtain ⟨i₀, j₀, hPoint⟩ := π.point
  have hx' : ∀ o, ((Units.mk0 _ hΔ)⁻¹ : Fˣ).1 * (π.num o).eval₂ (aeval (R := ℤ) t).toRingHom y = o.elim 1 x := by
    intro o
    rw [hnum o, Units.val_inv_eq_inv_val, Units.val_mk0, ← mul_assoc, inv_mul_cancel₀ hΔ, one_mul]
  obtain ⟨-, hunit, hUnitSpec, -⟩ := hPoint F t y (Units.mk0 _ hΔ) rfl hy2
  simp only [hx', Option.elim, one_mul] at hunit hUnitSpec
  have hu0 : x (u i₀) ≠ 0 := fun h => by simp [h] at hunit
  have hxNe : x (v j₀) ≠ 0 := fun h => by simp [h] at hunit
  have hθ₀ : x (θ a₀) = 1 := by
    have := hx (X (θ a₀) - 1) (by simp [ha₀])
    simpa [sub_eq_zero] using this
  have hDerivNe : π.F.derivative.eval₂ (aeval (R := ℤ) t).toRingHom y ≠ 0 := by
    intro h0
    obtain ⟨a, c, hac⟩ := Ideal.mem_span_pair.1 π.separable
    have := congrArg (Polynomial.eval₂ (aeval (R := ℤ) t).toRingHom y) hac
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, hy2, h0, mul_zero,
      add_zero] at this
    exact hΔ (by simpa using this.symm)
  have htNe : t ≠ 0 := projectionLift_root_spec π hΔ hy2 (by rw [hnum none]; simp)
  have hwt : π.wt ≤ G s := by have := π.size.1; omega
  have hDegLe : π.F.natDegree ≤ G s := π.size.2.1.1
  have hm : 0 < s + 1 := Nat.succ_pos s
  have h2 : 1 ≤ 2 ^ G s := Nat.one_le_two_pow
  have hsub : (π.F.natDegree - 1) * π.wt ≤ π.F.natDegree * π.wt := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hSApplied := hS ι α β γ E.K (G s) ρ b n (s + 1) (s + 2 ^ G s) w θ u v π ⟨a₀, ha₀⟩ hm hAux
  have hCApplied := hC ι α β γ E.K (G s) ρ n (s + 1)
    (coneSizeBound (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt))
    w θ u v π (Nat.le_add_right _ _)
  have hSBApplied := hSB _ 1 (s + 1) _ _ _ hCApplied one_pos (by omega) (by omega) (by omega) hSApplied s ρ (by omega)
  have hEvalEq : (π.cone2 (s + 1)).combineConeCoordinates t (fun _ => y) = Sum.elim t fun _ => y := by
    funext l; cases l <;> rfl
  have hrel : ∀ P ∈ (π.cone2 (s + 1)).I, aeval ((π.cone2 (s + 1)).combineConeCoordinates t fun _ => y) P = 0 := by
    intro P hP
    obtain ⟨H, rfl⟩ := Ideal.mem_span_singleton'.1 hP
    rw [hEvalEq]
    erw [map_mul, aeval_polyToMv, hy2, mul_zero]
  have hNonvanishing3 : ∃ c, aeval ((π.cone2 (s + 1)).combineConeCoordinates t fun _ => y) ((π.cone2 (s + 1)).Δ c) ≠ 0 := by
    refine ⟨(), ?_⟩
    rw [hEvalEq]
    show aeval _ (rename Sum.inl π.Δ * polyToMv (Polynomial.derivative π.F)) ≠ 0
    erw [map_mul, aeval_rename, aeval_polyToMv, Sum.elim_comp_inl]
    exact mul_ne_zero hΔ hDerivNe
  have hW : (fun f => aeval ((π.cone2 (s + 1)).combineConeCoordinates t fun _ => y) ((π.cone2 (s + 1)).W f)) =
      fun f : γ × α => (aeval t π.Δ * x (v f.1) * (aeval t π.Δ * x (θ f.2))) ^ (s + 1) := by
    funext f
    rw [hEvalEq]
    show aeval _ ((polyToMv (π.num (some (v f.1))) * polyToMv (π.num (some (θ f.2)))) ^ (s + 1)) = _
    erw [map_pow, map_mul, aeval_polyToMv, aeval_polyToMv, hnum, hnum]
    rfl
  have hB := hSBApplied F F hMonicRel t (fun _ => y) hrel hNonvanishing3 htNe
  rw [hW] at hB
  simp only [Nat.cast_one, one_mul] at hB
  have hK := hH F ι α β γ (n + 2) ρ (G s) (s + 1) x θ u v t π.ℓ (aeval t π.Δ) (1 / (ρ + 1 : ℝ))
    (G (coneSizeBound (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt) + s + ρ))
    hΔ ⟨a₀, by rw [hθ₀]; exact one_ne_zero⟩ (fun h => hu0 (congrFun h i₀)) (fun h => hxNe (congrFun h j₀)) hm
    (by positivity) (le_of_eq (one_div_mul_cancel (by positivity))) (by positivity) π.size.2.2.2.2.1 (fun j => by rw [hUnitSpec j]; simp [weightedTripleMonomial]) hB
  have s1 : s ≤ G^[1] s := hG.le_growth_iterate 1 s
  have g1 : G s ≤ G^[1] s := le_rfl
  have c1 : 2 ≤ G^[1] s := le_trans (by omega) (hG.add_two_le_growth s)
  have hThousandLe : 1000 ≤ G^[2] s := hG.thousand_le_iterate s
  have U : ∀ {x i j : ℕ}, x ≤ G^[i] s → i ≤ j → x ≤ G^[j] s := fun h hij => hG.up h hij
  have hGLe : G (coneSizeBound (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt)
      + s + ρ) ≤ G^[12] s := by
    have e1 : 2 ^ G s ≤ G^[2] s := hG.two_pow_le_growth g1
    have e2 : s + 1 ≤ G^[2] s := hG.val_add_le s1 (le_trans (by norm_num) c1)
    have hbMulLe : b * (s + 1) ≤ G^[3] s := hG.val_prod_le_add (U (le_trans (by omega) s1) (by norm_num)) e2
    have hDegWtLe : π.F.natDegree * π.wt ≤ G^[2] s := hG.val_prod_le_add (hDegLe.trans g1) (hwt.trans g1)
    have hAddPowLe : s + 2 ^ G s ≤ G^[3] s := hG.val_add_le (U s1 (by norm_num)) e1
    have hSumLe : s + 2 ^ G s + b * (s + 1) ≤ G^[4] s := hG.val_add_le hAddPowLe hbMulLe
    have hp0 : s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt ≤ G^[5] s := hG.val_add_le hSumLe (U hDegWtLe (by norm_num))
    have f1 : 3 * G s ≤ G^[3] s := hG.val_prod_le_add (le_trans (by norm_num) hThousandLe) (U g1 (by norm_num))
    have f2 : 3 * G s + 3 ≤ G^[4] s := hG.val_add_le f1 (U (le_trans (by norm_num) hThousandLe) (by norm_num))
    have hSqLe : (3 * G s + 3) ^ 2 ≤ G^[5] s := hG.twice_pow_le f2 (U (le_trans (by norm_num) hThousandLe) (by norm_num))
    have hSuccLe : s + 1 + 1 ≤ G^[3] s := hG.val_add_le e2 (le_trans (by norm_num) hThousandLe)
    have hMulSqLe : (s + 1 + 1) * (3 * G s + 3) ^ 2 ≤ G^[6] s := hG.val_prod_le_add (U hSuccLe (by norm_num)) (U hSqLe (by norm_num))
    have hTwoPowLe : 2 ^ ((s + 1 + 1) * (3 * G s + 3) ^ 2) ≤ G^[7] s := hG.two_pow_le_growth hMulSqLe
    have hCardLe2 : card γ * card α ≤ G^[2] s := hG.val_prod_le_add (le_trans (by omega) s1) (le_trans (by omega) s1)
    have hcone : coneSizeBound (G s) (s + 1) (card γ * card α) ≤ G^[8] s := hG.val_add_le (U hCardLe2 (by norm_num)) hTwoPowLe
    have hN := hG.val_add_le hcone (U hp0 (by norm_num))
    have hAddLe := hG.val_add_le hN (U s1 (by norm_num))
    have hAddRhoLe := hG.val_add_le hAddLe (U (show ρ ≤ G^[1] s from le_trans (by omega) s1) (by norm_num : 1 ≤ 8 + 1 + 1))
    exact hG.growth_le_step hAddRhoLe
  generalize G (coneSizeBound (G s) (s + 1) (card γ * card α) + (s + 2 ^ G s + b * (s + 1) + π.F.natDegree * π.wt)
    + s + ρ) = C0 at hK hGLe
  have hLeGPrime : s * (C0 + 2 * (s * (s * s)) + 2 * (G s + 1)) ≤ G' s := by
    have hCubeLe : s * (s * s) ≤ G^[3] s := hG.val_prod_le_add (U s1 (by norm_num)) (hG.val_prod_le_add s1 s1)
    have hTwoCubeLe : 2 * (s * (s * s)) ≤ G^[4] s := hG.val_prod_le_add (le_trans (by norm_num) (U hThousandLe (by norm_num))) hCubeLe
    have hTwoSuccLe : 2 * (G s + 1) ≤ G^[3] s :=
      hG.val_prod_le_add (le_trans (by norm_num) hThousandLe) (hG.val_add_le g1 (le_trans (by norm_num) c1))
    have hC0Le : C0 + 2 * (s * (s * s)) ≤ G^[13] s := hG.val_add_le hGLe (U hTwoCubeLe (by norm_num))
    have hC0SumLe : C0 + 2 * (s * (s * s)) + 2 * (G s + 1) ≤ G^[14] s := hG.val_add_le hC0Le (U hTwoSuccLe (by norm_num))
    have hMulLe := hG.val_prod_le_add (U s1 (by norm_num)) hC0SumLe
    exact (hMulLe.trans (hG.iterate_growth_le_tower (by norm_num) le_rfl)).trans (hL.2 s)
  have hcast : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
  rw [hcast] at hK
  refine hK.trans (add_le_add le_rfl ?_)
  have hCardLe : card (β × α × α) ≤ s * (s * s) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
  have l1 : Real.log (card (β × α × α)) ≤ ((s * (s * s) : ℕ) : ℝ) :=
    (Real.log_le_self (by positivity)).trans (by exact_mod_cast hCardLe)
  have hLogLe : Real.log ((G s : ℝ) + 1) ≤ ((G s + 1 : ℕ) : ℝ) :=
    (Real.log_le_self (by positivity)).trans (by push_cast; rfl)
  have hLogCardNonneg : 0 ≤ Real.log (card (β × α × α)) := Real.log_natCast_nonneg _
  have hLogNonneg : 0 ≤ Real.log ((G s : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(Nat.cast_nonneg (G s) : (0 : ℝ) ≤ G s)])
  calc (finrank ℚ F : ℝ) * ((C0 : ℝ) + 2 * Real.log (card (β × α × α)) + 2 * Real.log ((G s : ℝ) + 1))
      ≤ (s : ℝ) * ((C0 : ℝ) + 2 * ((s * (s * s) : ℕ) : ℝ) + 2 * ((G s + 1 : ℕ) : ℝ)) :=
        mul_le_mul (by exact_mod_cast hMonicRel) (by linarith) (by positivity) (by positivity)
    _ = ((s * (C0 + 2 * (s * (s * s)) + 2 * (G s + 1)) : ℕ) : ℝ) := by push_cast; ring
    _ ≤ G' s := by exact_mod_cast hLeGPrime

end GradedHeightReduction

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
