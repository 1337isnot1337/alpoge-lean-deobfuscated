/- Reading edition
Identifies symmetric power matrices of unipotent matrices with coefficients of (X − c)ʲ
and shows they invert binomial shift matrices. Proves growth of node coefficient images
tends to b times growth minus a local term.
-/

module

public import P.Zeta.N.NodeFactorDefinitions
public import P.ZeroEstimates.F.FrobeniusLiftGrowthUnderIntegerMaps
public import P.ZeroEstimates.T.TruncatedSymmetricPowerDefects

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.StackedRelative

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial

theorem symPowMatrix_unipotent_apply {K : Type} [Field K] (c : K) (e : ℕ) (i j : Fin e) :
    symPowMatrix !![1, -c; 0, 1] e i j = ((Polynomial.X - Polynomial.C c) ^ (j : ℕ)).coeff i := by
  have h0 : linearForm !![1, -c; 0, 1] 0 = Polynomial.X - Polynomial.C c := by
    simp [linearForm, sub_eq_add_neg]
  have h1 : linearForm !![1, -c; 0, 1] 1 = 1 := by
    simp [linearForm]
  simp only [symPowMatrix, h0, h1, one_pow, mul_one]

theorem sum_binomial_coeff_eq_ite {K : Type} [Field K] (c : K) (n i : ℕ) :
    ∑ j ∈ Finset.range (n + 1), ((Polynomial.X - Polynomial.C c) ^ j).coeff i * ((n.choose j : K) * c ^ (n - j)) =
      if i = n then 1 else 0 := by
  have hXPowShiftExpansion : (Polynomial.X : K[X]) ^ n = ∑ j ∈ Finset.range (n + 1), (Polynomial.X - Polynomial.C c) ^ j * Polynomial.C ((n.choose j : K) * c ^ (n - j)) := by
    have hX : (Polynomial.X : K[X]) = (Polynomial.X - Polynomial.C c) + Polynomial.C c := by ring
    conv_lhs => rw [hX]
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul, C_pow, map_natCast]
    ring
  have h := congrArg (fun p : K[X] => p.coeff i) hXPowShiftExpansion
  simp only [coeff_X_pow, finset_sum_coeff, coeff_mul_C] at h
  exact h.symm

theorem symPowMatrix_mul_binomShift {K : Type} [Field K] (c : ℤ) (e : ℕ) :
    symPowMatrix !![1, -(c : K); 0, 1] e * intMatrixCast K (binomShiftMatrix c e e) = 1 := by
  ext i n
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [symPowMatrix_unipotent_apply, intMatrixCast, Matrix.map_apply, binomShiftMatrix, Matrix.of_apply]
  push_cast
  let g : ℕ → K := fun j =>
    ((Polynomial.X - Polynomial.C (c : K)) ^ j).coeff (i : ℕ) * (((n : ℕ).choose j : K) * (c : K) ^ ((n : ℕ) - j))
  have hsum : ∑ j : Fin e, g j = ∑ j ∈ Finset.range (n + 1), g j := by
    rw [(Finset.sum_range g).symm]
    symm
    refine Finset.sum_subset (fun j hj => ?_) (fun j _ hj => ?_)
    · simp only [Finset.mem_range] at hj ⊢
      omega
    · simp only [Finset.mem_range, not_lt] at hj
      simp only [g]
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  refine (hsum.trans (sum_binomial_coeff_eq_ite (c : K) (n : ℕ) (i : ℕ))).trans ?_
  simp [Fin.ext_iff]

theorem cast_binomShift_eq_truncInv {K : Type} [Field K] (c : ℤ) (b e : ℕ) :
    intMatrixCast K (binomShiftMatrix c b e) = truncInvSymPow !![1, -(c : K); 0, 1] b e := by
  have hinv : (symPowMatrix !![1, -(c : K); 0, 1] e)⁻¹ = intMatrixCast K (binomShiftMatrix c e e) :=
    Matrix.inv_eq_right_inv (symPowMatrix_mul_binomShift c e)
  rw [truncInvSymPow, hinv]
  ext j n
  rw [Matrix.mul_apply]
  simp only [trunc, intMatrixCast, Matrix.map_apply, binomShiftMatrix, Matrix.of_apply]
  by_cases hj : (j : ℕ) < e
  · rw [Finset.sum_eq_single ⟨j, hj⟩]
    · simp
    · intro k _ hk
      have : (j : ℕ) ≠ k := fun h => hk (Fin.ext h.symm)
      simp [this]
    · simp
  · have hc : (n : ℕ).choose j = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hz : ∀ k : Fin e, (if (j : ℕ) = k then (1 : K) else 0) = 0 := fun k => by
      have : (j : ℕ) ≠ k := by omega
      simp [this]
    simp [hz, hc]

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

theorem tendsto_growth_nodeCoefficientImage (ℓ : Nat.Primes) {𝔟 : SaturatedFamily A.M} (hFamily14 : 𝔟.HasFiniteDegree) (b : ℕ) (m : Fin k) :
    Filter.Tendsto (fun e => (A.pl ℓ).T.growthRate (nodeCoefficientImage F ℓ 𝔟 b e m)) Filter.atTop
      (nhds (b * 𝔟.growthRate - ZeroEstimates.localDefect2 ℓ 𝔟 (F.node m : ZMod ℓ) b)) := by
  have hkv : ZeroEstimates.zmodToAlgClosure ℓ (F.node m : ZMod ℓ) = ((F.node m : ℤ) : algClosureZMod ℓ) := by
    rw [ZeroEstimates.zmodToAlgClosure, ZMod.natCast_val, ZMod.cast_intCast]
    exact dvd_refl _
  have hNodeMatrixEq : chartMatrix (ZeroEstimates.selectedOnePoint ℓ (F.node m : ZMod ℓ)) = !![1, -((F.node m : ℤ) : algClosureZMod ℓ); 0, 1] := by
    simp only [chartMatrix, ZeroEstimates.selectedOnePoint, OnePoint.elim_some, hkv]
  have hrk : ∀ e, FiniteRankModel.size2 (M := (A.res ℓ).M) ((ZeroEstimates.reducedGradedFamily ℓ 𝔟 e).map
      (truncInvSymPow (chartMatrix (ZeroEstimates.selectedOnePoint ℓ (F.node m : ZMod ℓ))) b e)) = (A.pl ℓ).T.growthRate (nodeCoefficientImage F ℓ 𝔟 b e m) := by
    intro e
    rw [nodeCoefficientImage, ← ZeroEstimates.dim_growth_frobenius_map_comparison ℓ (binomShiftMatrix (F.node m) b e) (𝔟.b e), hNodeMatrixEq, cast_binomShift_eq_truncInv]
    rfl
  have hlim : (b : ℝ) * 𝔟.growthRate - ZeroEstimates.localDefect2 ℓ 𝔟 (F.node m : ZMod ℓ) b =
      FiniteRankModel.size2 (ZeroEstimates.jetSpanSup ℓ 𝔟 (F.node m : ZMod ℓ) b) := by
    unfold ZeroEstimates.localDefect2
    ring
  rw [hlim]
  exact (ZeroEstimates.tendsto_dim_mapped_jets ℓ 𝔟 (F.node m : ZMod ℓ) b).congr hrk

end ZetaTheory.Probabilistic.StackedRelative
