/- Reading edition
Combines evaluation identities with level hypotheses to obtain monic relations whose
specialized roots lift to points outside the zero set of an auxiliary polynomial.
-/

module
public import P.AbelianHeights.T.ThetaNormalizationFiberSymmetry
public import P.Arithmetic.P.PolynomialGrowthOffHypersurfaceIsPolynomial
public import P.AbelianHeights.U.UniformThetaReductionLevels

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

private def evaluationAlgHom (x : siegelChartOpen g) : SiegelChartAlgebra g →ₐ[ℂ] ℂ :=
  (Pi.evalAlgHom ℂ (fun _ : siegelChartOpen g => ℂ) x).comp (SiegelChartAlgebra g).val

private theorem eval_comp_aeval_coordinates {M : ℕ} (N : ThetaNormalization g M) (x : siegelChartOpen g) :
    (evaluationAlgHom x).toRingHom.comp (MvPolynomial.aeval N.normalizedGenerator).toRingHom =
      MvPolynomial.eval fun i => (N.normalizedGenerator i).1 x := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp [evaluationAlgHom]

private theorem eval_polynomial_relation_at_point {M : ℕ} (N : ThetaNormalization g M) (x : siegelChartOpen g) (y : SiegelChartAlgebra g)
    (ν : Polynomial (MvPolynomial (ExtendedSymmetricIndex g) ℂ)) :
    (Polynomial.eval₂ (MvPolynomial.aeval N.normalizedGenerator).toRingHom y ν).1 x =
      (ν.map (MvPolynomial.eval fun i => (N.normalizedGenerator i).1 x)).eval (y.1 x) := by
  have := Polynomial.hom_eval₂ ν (MvPolynomial.aeval N.normalizedGenerator).toRingHom (evaluationAlgHom x).toRingHom y
  rw [eval_comp_aeval_coordinates] at this
  rw [Polynomial.eval_map]
  exact this

theorem ThetaNormalization.exists_monic_relation_with_lifts {M : ℕ} {c : ℝ} (hL : IsAdmissibleThetaLevel g c M) :
    ∀ (N : ThetaNormalization g M) (y : SiegelChartAlgebra g), y ∈ thetaGeneratorAlgebra g M →
      ∃ (ν : Polynomial (MvPolynomial (ExtendedSymmetricIndex g) ℂ)) (δ : MvPolynomial (ExtendedSymmetricIndex g) ℂ), ν.Monic ∧ δ ≠ 0 ∧
        Polynomial.eval₂ (MvPolynomial.aeval N.normalizedGenerator).toRingHom y ν = 0 ∧
        ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∀ y₀ : ℂ, (ν.map (MvPolynomial.eval w₀)).eval y₀ = 0 →
          ∃ x : siegelChartOpen g, (∀ i, (N.normalizedGenerator i).1 x = w₀ i) ∧ y.1 x = y₀ := by
  classical
  intro N y hy
  obtain ⟨δ, K, hδ, hcard, hdiff, hbound⟩ := ThetaNormalization.fiberEsymm_holomorphic_poly_growth hL N y hy
  have hex : ∀ j, ∃ q : MvPolynomial (ExtendedSymmetricIndex g) ℂ, ∀ w, MvPolynomial.eval w δ ≠ 0 →
      N.fiberEsymm y j w = MvPolynomial.eval w q := fun j => by
    obtain ⟨C, D, hb⟩ := hbound j
    exact eq_poly_of_holomorphic_growth hδ (hdiff j) hb
  choose p hp using hex
  let q : ℕ → MvPolynomial (ExtendedSymmetricIndex g) ℂ := fun j => if j = 0 then 1 else p j
  have hq : ∀ w, MvPolynomial.eval w δ ≠ 0 → ∀ (hf : (N.fiberValues y w).Finite) (j : ℕ),
      MvPolynomial.eval w (q j) = hf.toFinset.val.esymm j := by
    intro w hw hf j
    by_cases hj : j = 0
    · subst hj; simp [q, Multiset.esymm]
    · simp [q, hj, ← hp j w hw, ThetaNormalization.fiberEsymm, hf]
  let ν : Polynomial (MvPolynomial (ExtendedSymmetricIndex g) ℂ) :=
    ∑ j ∈ Finset.range (K + 1), Polynomial.C ((-1) ^ j * q j) * Polynomial.X ^ (K - j)
  have hν : ∀ w, MvPolynomial.eval w δ ≠ 0 → ∀ hf : (N.fiberValues y w).Finite, hf.toFinset.card = K →
      ν.map (MvPolynomial.eval w) = (hf.toFinset.val.map fun t => Polynomial.X - Polynomial.C t).prod := by
    intro w hw hf hK
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Finset.card_val, hK]
    simp only [ν, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [hq w hw hf j, mul_assoc]
  refine ⟨ν, δ, ?_, hδ, ?_, ?_⟩
  · have h0 : Polynomial.C ((-1 : MvPolynomial (ExtendedSymmetricIndex g) ℂ) ^ 0 * q 0) * Polynomial.X ^ (K - 0) =
        Polynomial.X ^ K := by simp [q]
    simp only [ν]
    rw [Finset.sum_range_succ', h0, add_comm]
    refine (Polynomial.monic_X_pow K).add_of_left ?_
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe K)).2 fun j hj => ?_)
    rw [Finset.mem_range] at hj
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.2 (by omega))
  ·
    have hD : MvPolynomial.aeval N.normalizedGenerator δ ≠ 0 := fun h0 =>
      hδ (algebraicIndependent_iff_injective_aeval.1 N.algIndep (h0.trans (map_zero _).symm))
    have hmul : Polynomial.eval₂ (MvPolynomial.aeval N.normalizedGenerator).toRingHom y ν * MvPolynomial.aeval N.normalizedGenerator δ = 0 := by
      refine Subtype.ext (funext fun x => ?_)
      show (Polynomial.eval₂ (MvPolynomial.aeval N.normalizedGenerator).toRingHom y ν).1 x * (MvPolynomial.aeval N.normalizedGenerator δ).1 x = 0
      have hCongr := RingHom.congr_fun (eval_comp_aeval_coordinates N x) δ
      change (MvPolynomial.aeval N.normalizedGenerator δ).1 x = _ at hCongr
      rw [hCongr, eval_polynomial_relation_at_point]
      by_cases hw : MvPolynomial.eval (fun i => (N.normalizedGenerator i).1 x) δ = 0
      · rw [hw, mul_zero]
      obtain ⟨hf, hK⟩ := hcard _ hw
      rw [hν _ hw hf hK, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero, zero_mul]
      rw [Multiset.map_map, Multiset.mem_map]
      exact ⟨y.1 x, hf.mem_toFinset.2 ⟨x, fun i => rfl, rfl⟩, by simp⟩
    exact (mul_eq_zero.1 hmul).resolve_right hD
  · intro w₀ hw₀ y₀ hy₀
    obtain ⟨hf, hK⟩ := hcard w₀ hw₀
    rw [hν w₀ hw₀ hf hK, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map,
      Multiset.mem_map] at hy₀
    obtain ⟨v, hvMem, hDiffZero⟩ := hy₀
    have hyv : y₀ = v := by simpa [sub_eq_zero] using hDiffZero
    obtain ⟨x, hx, hxv⟩ := hf.mem_toFinset.1 (Finset.mem_def.2 hvMem)
    exact ⟨x, hx, hxv.trans hyv.symm⟩

theorem ThetaNormalization.eventually_monic_relation_with_lifts (h : UniformThetaChartReduction) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    0 < M → 4 ∣ M → ∀ (N : ThetaNormalization g M) (y : SiegelChartAlgebra g), y ∈ thetaGeneratorAlgebra g M →
      ∃ (ν : Polynomial (MvPolynomial (ExtendedSymmetricIndex g) ℂ)) (δ : MvPolynomial (ExtendedSymmetricIndex g) ℂ), ν.Monic ∧ δ ≠ 0 ∧
        Polynomial.eval₂ (MvPolynomial.aeval N.normalizedGenerator).toRingHom y ν = 0 ∧
        ∀ w₀, MvPolynomial.eval w₀ δ ≠ 0 → ∀ y₀ : ℂ, (ν.map (MvPolynomial.eval w₀)).eval y₀ = 0 →
          ∃ x : siegelChartOpen g, (∀ i, (N.normalizedGenerator i).1 x = w₀ i) ∧ y.1 x = y₀ := by
  obtain ⟨c, M₀, hEst⟩ := exists_eventually_admissible_level h g
  exact ⟨M₀, fun M hM hMBound hMFourth => ThetaNormalization.exists_monic_relation_with_lifts (hEst M hM hMBound hMFourth)⟩

end ArithmeticCore.AbelianHeights2
