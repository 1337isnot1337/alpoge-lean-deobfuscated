/- Reading edition
Derives matrix identities linking symmetric powers, truncations, and shift matrices, then
proves monotonicity, jet upper bounds, and dimension convergence for mapped jets of
reduced saturated families.
-/

module
public import P.ZeroEstimates.R.ReducedSaturatedFiltrationInvariants

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field
open AuxiliaryTheory MetricCone LocalModels

theorem trunc_mul_trunc {K : Type} [Field K] {q n e : ℕ} (h : q ≤ n ∨ e ≤ n) :
    trunc K q n * trunc K n e = trunc K q e := by
  ext i j
  simp only [Matrix.mul_apply, trunc]
  by_cases hij : (i : ℕ) = j
  · have hn : (i : ℕ) < n := by omega
    rw [Finset.sum_eq_single ⟨i, hn⟩]
    · simp [hij]
    · intro k _ hk
      have : (i : ℕ) ≠ k := fun h' => hk (Fin.ext h'.symm)
      simp [this]
    · simp
  · simp only [hij, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : (i : ℕ) = k
    · have : (k : ℕ) ≠ j := fun h' => hij (hk.trans h')
      simp [this]
    · simp [hk]

theorem sum_ite_eq_mul {K : Type} [Field K] (e i : ℕ) (b : K) (f : ℕ → K) :
    ∑ k : Fin e, (if i = (k : ℕ) then b else 0) * f k = if i < e then b * f i else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (if i = k then b else 0) * f k) e]
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem symPowMatrix_mul_trunc {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) :
    symPowMatrix g (e + 1) * trunc K (e + 1) e = shiftMatrix (g 1 0) (g 1 1) e * symPowMatrix g e := by
  ext i j
  have hj : (j : ℕ) < e := j.2
  set p : Polynomial K := linearForm g 0 ^ (j : ℕ) * linearForm g 1 ^ (e - 1 - j) with hp
  have hL : (symPowMatrix g (e + 1) * trunc K (e + 1) e) i j = (linearForm g 1 * p).coeff i := by
    simp only [Matrix.mul_apply, trunc]
    rw [Finset.sum_eq_single (Fin.castSucc j)]
    · have he : e + 1 - 1 - (j : ℕ) = e - 1 - j + 1 := by omega
      simp only [symPowMatrix, Fin.val_castSucc, ite_true, mul_one, he, pow_succ, hp]
      ring_nf
    · intro k _ hk
      have : (k : ℕ) ≠ j := fun h' => hk (Fin.ext h')
      simp [this]
    · simp
  have hNatDegreeLeSubOne : p.natDegree ≤ e - 1 := by
    have h0 : (linearForm g 0).natDegree ≤ 1 := by
      unfold linearForm; compute_degree
    have h1 : (linearForm g 1).natDegree ≤ 1 := by
      unfold linearForm; compute_degree
    calc p.natDegree ≤ (linearForm g 0 ^ (j : ℕ)).natDegree + (linearForm g 1 ^ (e - 1 - j)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ (j : ℕ) * 1 + (e - 1 - j) * 1 :=
          add_le_add (Polynomial.natDegree_pow_le_of_le _ h0) (Polynomial.natDegree_pow_le_of_le _ h1)
      _ = e - 1 := by omega
  have hR : (shiftMatrix (g 1 0) (g 1 1) e * symPowMatrix g e) i j =
      (∑ k : Fin e, (if (i : ℕ) = (k : ℕ) + 1 then g 1 0 else 0) * p.coeff k) +
        ∑ k : Fin e, (if (i : ℕ) = (k : ℕ) then g 1 1 else 0) * p.coeff k := by
    simp only [Matrix.mul_apply, shiftMatrix, symPowMatrix, add_mul, Finset.sum_add_distrib, hp]
  rw [hL, hR, sum_ite_eq_mul e i (g 1 1) (fun k => p.coeff k)]
  have hLinearPolyEq : linearForm g 1 = Polynomial.C (g 1 0) * Polynomial.X + Polynomial.C (g 1 1) := rfl
  rw [hLinearPolyEq, add_mul, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  have hCoeffIfEq : (if (i : ℕ) < e then g 1 1 * p.coeff i else 0) = g 1 1 * p.coeff i := by
    split_ifs with hi
    · rfl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  rw [hCoeffIfEq]
  congr 1
  rcases Nat.eq_zero_or_pos (i : ℕ) with hZero19 | hPos31
  · rw [hZero19, Polynomial.coeff_X_mul_zero, mul_zero]
    exact (Finset.sum_eq_zero fun k _ => by simp).symm
  · obtain ⟨n, hn⟩ : ∃ n, (i : ℕ) = n + 1 := ⟨(i : ℕ) - 1, by omega⟩
    rw [hn, Polynomial.coeff_X_mul]
    have hNLtE : n < e := by have := i.2; omega
    rw [Finset.sum_eq_single ⟨n, hNLtE⟩]
    · simp
    · intro k _ hk
      have : n ≠ (k : ℕ) := fun h' => hk (Fin.ext h'.symm)
      simp [this]
    · simp

theorem truncInvSymPow_mul_shiftMatrix {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q e : ℕ) :
    truncInvSymPow g q (e + 1) * shiftMatrix (g 1 0) (g 1 1) e = truncInvSymPow g q e := by
  have h1 : IsUnit (symPowMatrix g (e + 1)).det := isUnit_iff_ne_zero.2 (det_symPowMatrix_ne_zero hg (e + 1))
  have h0 : IsUnit (symPowMatrix g e).det := isUnit_iff_ne_zero.2 (det_symPowMatrix_ne_zero hg e)
  have key : (symPowMatrix g (e + 1))⁻¹ * shiftMatrix (g 1 0) (g 1 1) e = trunc K (e + 1) e * (symPowMatrix g e)⁻¹ := by
    calc (symPowMatrix g (e + 1))⁻¹ * shiftMatrix (g 1 0) (g 1 1) e
        = (symPowMatrix g (e + 1))⁻¹ * shiftMatrix (g 1 0) (g 1 1) e * (symPowMatrix g e * (symPowMatrix g e)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ h0, Matrix.mul_one]
      _ = (symPowMatrix g (e + 1))⁻¹ * (shiftMatrix (g 1 0) (g 1 1) e * symPowMatrix g e) * (symPowMatrix g e)⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = (symPowMatrix g (e + 1))⁻¹ * (symPowMatrix g (e + 1) * trunc K (e + 1) e) * (symPowMatrix g e)⁻¹ := by
          rw [symPowMatrix_mul_trunc]
      _ = trunc K (e + 1) e * (symPowMatrix g e)⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h1, Matrix.one_mul]
  unfold truncInvSymPow
  rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, trunc_mul_trunc (Or.inr (Nat.le_succ e))]

theorem map_chart_trunc_inv_sym_pow {K : Type} [Field K] {M : FiniteRankModel.{0} K} (s : OnePoint K) (q e : ℕ) (S : M.Sub (Fin e)) :
    S.map (truncInvSymPow (chartMatrix s) q e) = (S.comap2 (symPowMatrix (chartMatrix s) e)).map (trunc K q e) := by
  have hu : IsUnit (symPowMatrix (chartMatrix s) e).det :=
    isUnit_iff_ne_zero.2 (det_symPowMatrix_ne_zero (by rw [det_chartMatrix]; exact one_ne_zero) e)
  unfold truncInvSymPow
  rw [← SubmoduleModel.Sub.map_map2, SubmoduleModel.Sub.map_eq_comap_of_inverse (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu)]

namespace ReductionData6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : IntegralModelData 𝔽 O M P 𝔓} {ι : O →+* algClosureZMod P} {R : FiniteRankModel.{0} (algClosureZMod P)}
  (Z : ReductionData6 B ι R)

theorem monotone_reduced_jet_image (𝔟 : SaturatedFamily M) (x : OnePoint (algClosureZMod P)) (q : ℕ) :
    Monotone fun e => (Z.reducedGradedFamily 𝔟 e).map (truncInvSymPow (chartMatrix x) q e) := by
  have hg : (chartMatrix x).det ≠ 0 := by rw [det_chartMatrix]; exact one_ne_zero
  refine monotone_nat_of_le_succ fun e => ?_
  have hmul := Z.reduced_graded_family_shift_closed 𝔟 ((chartMatrix x) 1 0) ((chartMatrix x) 1 1) e
  calc (Z.reducedGradedFamily 𝔟 e).map (truncInvSymPow (chartMatrix x) q e)
      = ((Z.reducedGradedFamily 𝔟 e).map (shiftMatrix ((chartMatrix x) 1 0) ((chartMatrix x) 1 1) e)).map
          (truncInvSymPow (chartMatrix x) q (e + 1)) := by
        rw [SubmoduleModel.Sub.map_map2, truncInvSymPow_mul_shiftMatrix hg]
    _ ≤ (Z.reducedGradedFamily 𝔟 (e + 1)).map (truncInvSymPow (chartMatrix x) q (e + 1)) := SubmoduleModel.Sub.map_mono2 _ hmul

theorem reduced_jet_space_le_saturated_jet_space {𝔟 : SaturatedFamily M} (h : 𝔟.HasFiniteDegree) (x : OnePoint (algClosureZMod P)) (q : ℕ) :
    Z.reducedJetSpace2 𝔟 x q ≤ (Z.reducedSaturatedFamily 𝔟).jets (chartMatrix x) q := by
  refine iSup_le fun e => ?_
  rw [map_chart_trunc_inv_sym_pow]
  unfold SaturatedFamily.jets
  exact le_iSup_of_le e (SubmoduleModel.Sub.map_mono2 _ (SubmoduleModel.Sub.comap_mono2 _ ((Z.reduced_saturated_family_spec h).2.2.2 e)))

theorem tendsto_dim_reduced_jet_image (𝔟 : SaturatedFamily M) (x : OnePoint (algClosureZMod P)) (q : ℕ) :
    Filter.Tendsto (fun e => FiniteRankModel.size2 (M := R) ((Z.reducedGradedFamily 𝔟 e).map (truncInvSymPow (chartMatrix x) q e)))
      Filter.atTop (nhds (FiniteRankModel.size2 (Z.reducedJetSpace2 𝔟 x q))) := by
  have hmono := Z.monotone_reduced_jet_image 𝔟 x q
  have hle : ∀ e, (Z.reducedGradedFamily 𝔟 e).map (truncInvSymPow (chartMatrix x) q e) ≤ Z.reducedJetSpace2 𝔟 x q :=
    fun e => le_iSup (fun e => (Z.reducedGradedFamily 𝔟 e).map (truncInvSymPow (chartMatrix x) q e)) e
  obtain ⟨b, hb, ht⟩ := FiniteRankModel.exists_limit_of_monotone _ hmono ⟨FiniteRankModel.size2 (Z.reducedJetSpace2 𝔟 x q), by
    rintro _ ⟨e, rfl⟩; exact FiniteRankModel.dim_strictMono.monotone (hle e)⟩
  have h1 : FiniteRankModel.size2 (Z.reducedJetSpace2 𝔟 x q) ≤ FiniteRankModel.size2 b := FiniteRankModel.dim_strictMono.monotone (iSup_le hb)
  have h2 : FiniteRankModel.size2 b ≤ FiniteRankModel.size2 (Z.reducedJetSpace2 𝔟 x q) :=
    le_of_tendsto' ht fun e => FiniteRankModel.dim_strictMono.monotone (hle e)
  rwa [le_antisymm h2 h1] at ht

end ReductionData6

end ZeroEstimates.Field
