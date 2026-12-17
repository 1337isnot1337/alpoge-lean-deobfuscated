/- Reading edition
Shows that a nonzero algebraic integer in a number field has a complex embedding with
norm at least one. It then bounds an integer root of a nonzero polynomial over the
field. The leading coefficient is an algebraic integer. Every coefficient embedding
has norm at most `R`. The root then has absolute value at most `R + 1`.
-/

module
public import P.Roth.S.SkolemProblemSpecifications

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField Polynomial

private theorem exists_embedding_norm_ge_one {K : Type} [Field K] [NumberField K] {x : K}
    (hx : IsIntegral ℤ x) (h0 : x ≠ 0) : ∃ σ : K →+* ℂ, 1 ≤ ‖σ x‖ := by
  let a : 𝓞 K := ⟨x, hx⟩
  have ha : a ≠ 0 := fun h => h0 (congrArg (fun y : 𝓞 K => (y : K)) h)
  obtain ⟨w₀⟩ : Nonempty (InfinitePlace K) := inferInstance
  by_cases h : ∀ ⦃z⦄, z ≠ w₀ → z a < 1
  · exact ⟨w₀.embedding, by
      rw [InfinitePlace.norm_embedding_eq]; exact InfinitePlace.one_le_of_lt_one ha h⟩
  · push Not at h
    obtain ⟨z, -, hz⟩ := h
    exact ⟨z.embedding, by rw [InfinitePlace.norm_embedding_eq]; exact hz⟩

theorem integer_root_abs_le_of_coeff_bound : IntRootHouseBoundSpec := by
  intro K _ _ R Q hQ hR hcoeff k hk
  have hlead : Q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ
  obtain ⟨σ, hσ⟩ :=
    exists_embedding_norm_ge_one (x := Q.leadingCoeff) (hcoeff Q.natDegree).1 hlead
  set P : ℂ[X] := Q.map σ with hPDef
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff σ.injective).mpr hQ
  have hRoot : P.IsRoot (k : ℂ) := by
    rw [IsRoot.def, show (k : ℂ) = σ (k : K) by simp, hPDef, eval_map_apply, hk, map_zero]
  have hlt := hRoot.norm_lt_cauchyBound hP
  have hbound : (cauchyBound P : ℝ) ≤ R + 1 := by
    have hRNonneg : (0 : ℝ) ≤ R := by linarith
    have hsup : (((Finset.range P.natDegree).sup (‖P.coeff ·‖₊) : NNReal) : ℝ) ≤ R := by
      have hle : (Finset.range P.natDegree).sup (‖P.coeff ·‖₊) ≤ R.toNNReal := by
        refine Finset.sup_le fun i _ => ?_
        rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hRNonneg, coe_nnnorm, hPDef, coeff_map]
        exact (hcoeff i).2 σ
      calc _ ≤ (R.toNNReal : ℝ) := by exact_mod_cast hle
        _ = R := Real.coe_toNNReal _ hRNonneg
    have hl : (1 : ℝ) ≤ (‖P.leadingCoeff‖₊ : ℝ) := by
      rw [coe_nnnorm, hPDef, leadingCoeff_map]; exact hσ
    rw [cauchyBound, NNReal.coe_add, NNReal.coe_div, NNReal.coe_one]
    gcongr
    exact (div_le_self (NNReal.coe_nonneg _) hl).trans hsup
  have hk' : ‖(k : ℂ)‖ < cauchyBound P := by
    rw [← coe_nnnorm]; exact NNReal.coe_lt_coe.mpr hlt
  rw [Complex.norm_intCast] at hk'
  exact hk'.le.trans hbound

end ArithmeticCore.Roth2.Subspace2
