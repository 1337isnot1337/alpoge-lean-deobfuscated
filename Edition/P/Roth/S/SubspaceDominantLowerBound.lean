/- Reading edition
Uses assumed subspace-type gap constants to prove a lower bound for a nondegenerate
algebraic exponential sum at an index past an explicit threshold. The bound is the
dominant base power at that index, with a small exponential loss. It assumes the
corresponding coefficient polynomial does not vanish there. The names
`affine_height_embedding_invariant2` and `hAlphaAffineHeight` state the absolute log
projective height, not an affine height.
-/

import P.Roth.U.UniformDiophantineBoundStatements
import P.Roth.H.HeightUnderExtensionsAndAutomorphisms
import P.Roth.F.FormHeightOfBoundedAlgebraicIntegers
import P.Roth.F.FormHeightByCoordinateHeights

namespace ArithmeticCore.Roth2.Positivity2

open ArithmeticCore.Roth2.Subspace2 Polynomial NumberField

theorem expSum_lower_bound_of_term {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : InfinitePlaceExponentialSumBounds A) (hC : GeneratorDiscriminantBounds C) {K : Type} [Field K] [NumberField K]
    (σ : K →+* ℂ) {k B n t aConst discConst : ℕ} (α : Fin n → K) (P : Fin n → K[X]) (h2 : 2 ≤ n)
    (hnk : n ≤ k) (hFinrankKLeFactorial : Module.finrank ℚ K ≤ k.factorial) (hα : hasNondegenerateBases α)
    (hDegBound : ∀ i, (P i).natDegree ≤ k) (hAlphaInt : ∀ i, IsIntegralWithHouseBound ((B : ℝ) + 1) (α i))
    (hCoeffInt : ∀ i j, IsIntegralWithHouseBound ((B : ℝ) + 1) ((P i).coeff j))
    (hABound : ∀ n' ≤ k, ∀ d ≤ k.factorial, A n' k d t ≤ aConst)
    (hCBound : ∀ N ≤ k * (k + 2), ∀ d ≤ k.factorial, C N d ≤ discConst) (m : ℕ)
    (hm : (aConst : ℝ) * (1 + (k + 1) * ((B : ℝ) + 1) + discConst * ((B : ℝ) + 2)) ≤ m) (i : Fin n)
    (hPi : (P i).eval (m : K) ≠ 0) :
    ‖σ (α i)‖ ^ m * Real.exp (-(1 / ((t : ℝ) + 1)) * m * Real.log ((B : ℝ) + 1)) ≤
      ‖∑ j, σ ((P j).eval (m : K)) * σ (α j) ^ m‖ := by
  classical
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hB1 : (1 : ℝ) ≤ (B : ℝ) + 1 := by linarith
  have hLogSuccNonneg : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg hB1
  have hLogSuccLe : Real.log ((B : ℝ) + 1) ≤ (B : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (B : ℝ) + 1)
    linarith
  let g : Fin (n + n * (k + 1)) → K := Fin.append α fun p =>
    (P (finProdFinEquiv.symm p).1).coeff (finProdFinEquiv.symm p).2
  set F : IntermediateField ℚ K := IntermediateField.adjoin ℚ (Set.range g) with hF
  have hgMemF : ∀ p, g p ∈ F := fun p => IntermediateField.subset_adjoin ℚ _ ⟨p, rfl⟩
  have hAlphaMemF : ∀ i, α i ∈ F := fun i => by
    have := hgMemF (Fin.castAdd _ i)
    simp only [g, Fin.append_left] at this
    exact this
  have hcF : ∀ i l, (P i).coeff l ∈ F := by
    intro i l
    by_cases hl : l ≤ k
    · have := hgMemF (Fin.natAdd n (finProdFinEquiv (i, ⟨l, Nat.lt_succ_of_le hl⟩)))
      simp only [g, Fin.append_right, Equiv.symm_apply_apply] at this
      exact this
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hDegBound i).trans_lt (not_le.mp hl))]
      exact F.zero_mem
  have hgB : ∀ p, IsIntegralWithHouseBound ((B : ℝ) + 1) (g p) := by
    intro p
    induction p using Fin.addCases with
    | left i =>
      simp only [g, Fin.append_left]
      exact hAlphaInt i
    | right q =>
      simp only [g, Fin.append_right]
      exact hCoeffInt _ _
  let alphaF : Fin n → F := fun i => ⟨α i, hAlphaMemF i⟩
  let polys : Fin n → F[X] := fun i => ∑ l ∈ Finset.range (k + 1),
    Polynomial.C (⟨(P i).coeff l, hcF i l⟩ : F) * Polynomial.X ^ l
  have hMapPF : ∀ i, (polys i).map (algebraMap F K) = P i := by
    intro i
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (P i) (Nat.lt_succ_of_le (hDegBound i))]
    simp [polys, Polynomial.map_sum]
  have hPolyDegLe : ∀ i, (polys i).natDegree ≤ k := fun i => by
    rw [← Polynomial.natDegree_map (algebraMap F K), hMapPF]
    exact hDegBound i
  have heval : ∀ j, algebraMap F K ((polys j).eval (m : F)) = (P j).eval (m : K) := fun j => by
    rw [← hMapPF j, Polynomial.eval_map, Polynomial.eval₂_at_natCast]
  have hEvalPFNe : (polys i).eval (m : F) ≠ 0 := fun h => hPi (by rw [← heval i, h, map_zero])
  have hAlphaF : hasNondegenerateBases alphaF := by
    refine ⟨fun j h0 => hα.1 j (by simpa [alphaF] using congrArg Subtype.val h0),
      fun j j' hjj' p hp h1 => hα.2 j j' hjj' p hp ?_⟩
    have := congrArg (algebraMap F K) h1
    simpa [alphaF] using this
  have hFinrankLeFactorial : Module.finrank ℚ F ≤ k.factorial :=
    (LinearMap.finrank_le_finrank_of_injective (f := (F.val : F →ₐ[ℚ] K).toLinearMap)
      fun a b h => Subtype.ext h).trans hFinrankKLeFactorial
  have hMapInvariant : ∀ {N : ℕ} (v : Fin N → F), absoluteLogProjectiveHeight (fun j => algebraMap F K (v j)) = absoluteLogProjectiveHeight v :=
    fun v => affine_height_embedding_invariant2 F K (algebraMap F K) _ v
  have hFormHeightMap : ∀ {N : ℕ} (v : Fin N → F), formHeight2 (fun j => algebraMap F K (v j)) = formHeight2 v := by
    intro N v
    unfold formHeight2
    rw [← hMapInvariant]
    congr 1
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  have hAlphaFormHeight : formHeight2 alphaF ≤ Real.log ((B : ℝ) + 1) := by
    rw [← hFormHeightMap]
    exact form_height_le_log_of_house_bound K n _ α hB1 hAlphaInt
  have hCoeffFormHeight : ∀ j, formHeight2 (fun l : Fin (k + 1) => (polys j).coeff l) ≤ Real.log ((B : ℝ) + 1) := by
    intro j
    rw [← hFormHeightMap]
    have hc : (fun l : Fin (k + 1) => algebraMap F K ((polys j).coeff l)) =
        fun l : Fin (k + 1) => (P j).coeff l := by
      funext l
      rw [← Polynomial.coeff_map, hMapPF]
    rw [hc]
    exact form_height_le_log_of_house_bound K (k + 1) _ _ hB1 fun l => hCoeffInt j l
  have hCombinedHeight : exponentialPolynomialHeight k alphaF polys ≤ (k + 1) * ((B : ℝ) + 1) := by
    unfold exponentialPolynomialHeight
    have hsum : ∑ j, formHeight2 (fun l : Fin (k + 1) => (polys j).coeff l) ≤
        n * Real.log ((B : ℝ) + 1) := by
      calc _ ≤ ∑ _j : Fin n, Real.log ((B : ℝ) + 1) := Finset.sum_le_sum fun j _ => hCoeffFormHeight j
        _ = n * Real.log ((B : ℝ) + 1) := by simp
    have hnRealLeK : (n : ℝ) ≤ k := by exact_mod_cast hnk
    nlinarith
  let gInF : Fin (n + n * (k + 1)) → F := fun p => ⟨g p, hgMemF p⟩
  have htop : IntermediateField.adjoin ℚ (Set.range gInF) = ⊤ := by
    apply IntermediateField.map_injective F.val
    rw [IntermediateField.adjoin_map]
    have hImageRangeEq : (F.val : F → K) '' Set.range gInF = Set.range g := by
      rw [← Set.range_comp]
      rfl
    rw [hImageRangeEq]
    apply SetLike.coe_injective
    rw [IntermediateField.coe_map, IntermediateField.coe_top, Set.image_univ]
    ext x
    constructor
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact y.2
  have hdisc := hC (n + n * (k + 1)) (Module.finrank ℚ F) F rfl gInF htop
  have hFormHeightBound : formHeight2 gInF ≤ Real.log ((B : ℝ) + 1) := by
    rw [← hFormHeightMap]
    exact form_height_le_log_of_house_bound K _ _ g hB1 hgB
  have hCLe : (C (n + n * (k + 1)) (Module.finrank ℚ F) : ℝ) ≤ discConst := by
    have : n + n * (k + 1) ≤ k * (k + 2) := by nlinarith
    exact_mod_cast hCBound _ this _ hFinrankLeFactorial
  have hLogDiscrLe : Real.log |(discr F : ℝ)| ≤ discConst * ((B : ℝ) + 2) := by
    refine hdisc.trans ?_
    calc (C (n + n * (k + 1)) (Module.finrank ℚ F) : ℝ) * (1 + formHeight2 gInF)
        ≤ (C (n + n * (k + 1)) (Module.finrank ℚ F) : ℝ) * ((B : ℝ) + 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ discConst * ((B : ℝ) + 2) := mul_le_mul_of_nonneg_right hCLe (by linarith)
  have hScaledHeightLeM : (A n k (Module.finrank ℚ F) t : ℝ) *
      (1 + exponentialPolynomialHeight k alphaF polys + Real.log |(discr F : ℝ)|) ≤ m := by
    have hALe : (A n k (Module.finrank ℚ F) t : ℝ) ≤ aConst := by exact_mod_cast hABound n hnk _ hFinrankLeFactorial
    have hY : 0 ≤ 1 + (k + 1) * ((B : ℝ) + 1) + discConst * ((B : ℝ) + 2) := by positivity
    calc (A n k (Module.finrank ℚ F) t : ℝ) * (1 + exponentialPolynomialHeight k alphaF polys + Real.log |(discr F : ℝ)|)
        ≤ (A n k (Module.finrank ℚ F) t : ℝ) *
            (1 + (k + 1) * ((B : ℝ) + 1) + discConst * ((B : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      _ ≤ aConst * (1 + (k + 1) * ((B : ℝ) + 1) + discConst * ((B : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_right hALe hY
      _ ≤ m := hm
  have hAppliedBound := hA n k (Module.finrank ℚ F) t h2 F rfl alphaF polys hAlphaF hPolyDegLe m hScaledHeightLeM
    (InfinitePlace.mk (σ.comp (algebraMap F K))) i hEvalPFNe
  have hw : ∀ x : F, InfinitePlace.mk (σ.comp (algebraMap F K)) x = ‖σ (algebraMap F K x)‖ :=
    fun x => InfinitePlace.apply _ x
  rw [hw, hw, map_sum] at hAppliedBound
  have hsum : ∑ j, algebraMap F K ((polys j).eval (m : F) * alphaF j ^ m) =
      ∑ j, (P j).eval (m : K) * α j ^ m :=
    Finset.sum_congr rfl fun j _ => by rw [map_mul, map_pow, heval]; rfl
  rw [hsum, map_sum] at hAppliedBound
  simp only [map_mul, map_pow] at hAppliedBound
  have hAlphaAffineHeight : absoluteLogProjectiveHeight alphaF ≤ Real.log ((B : ℝ) + 1) :=
    ((form_and_affine_height_bounds F n alphaF).2).trans hAlphaFormHeight
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)) hAppliedBound
  have hc : 0 ≤ 1 / ((t : ℝ) + 1) * m := by positivity
  nlinarith

end ArithmeticCore.Roth2.Positivity2
