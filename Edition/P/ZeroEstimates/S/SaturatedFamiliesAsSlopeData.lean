/- Reading edition
Uses polynomial division by a linear factor to establish evaluation kernel identities and
packages finite degree saturated families and compatible realizations into slope estimate
data.
-/

module
public import P.ZeroEstimates.S.SlopeEstimateDataAndMatrices
public import P.ZeroEstimates.L.LocalPlaceAndReductionStructures
public import P.Auxiliary.S.SaturatedFamilyGrowthAndDegreePart2

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace ZeroEstimates.Field.SlopeEstimates
open AuxiliaryTheory AuxiliaryTheory.LocalModels

def linearQuotientMatrix {A : Type} [CommRing A] (a : A) (N : ℕ) : Matrix (Fin N) (Fin (N + 1)) A :=
  fun j k => if (j : ℕ) < k then a ^ ((k : ℕ) - j - 1) else 0
def constantRemainderMatrix {A : Type} [CommRing A] (a : A) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) A :=
  fun i k => if (i : ℕ) = 0 then a ^ (k : ℕ) else 0

theorem shift_mul_quotient_add_remainder {A : Type} [CommRing A] (a : A) (N : ℕ) :
    shiftMatrix (1 : A) (-a) N * linearQuotientMatrix a N + constantRemainderMatrix a N = 1 := by
  ext ⟨i, hi⟩ ⟨k, hk⟩
  simp only [Matrix.add_apply, Matrix.mul_apply, shiftMatrix, linearQuotientMatrix, constantRemainderMatrix, Matrix.one_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Fin.mk.injEq]
  rw [Fin.sum_univ_eq_sum_range (fun n => if i = n + 1 then (if n < k then a ^ (k - n - 1) else 0) else 0),
    Fin.sum_univ_eq_sum_range (fun n => if i = n then -a * (if n < k then a ^ (k - n - 1) else 0) else 0)]
  rcases i with _ | m
  · simp only [Finset.sum_ite_eq, Finset.mem_range]
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
      simp [show 0 < N by omega, pow_succ]
      ring
  · simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq, Finset.mem_range, Nat.add_one_ne_zero, ite_false,
      add_zero]
    rcases lt_trichotomy (m + 1) k with h | h | h
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [show m + 1 + t + 1 - m - 1 = t + 1 by omega, show m + 1 + t + 1 - (m + 1) - 1 = t by omega]
      simp [show m < N by omega, show m + 1 < N by omega, show m < m + 1 + t + 1 by omega,
        pow_succ]
      split_ifs with hh
      · omega
      · ring
    · subst h
      simp [show m < N by omega]
    · simp [show ¬ m < k by omega, show ¬ m + 1 < k by omega, show m + 1 ≠ k by omega]

theorem eval_row_mul_shift_matrix {A : Type} [CommRing A] (a : A) (N : ℕ) :
    evalRow (a, 1) (N + 1) * shiftMatrix (1 : A) (-a) N = 0 := by
  ext i j
  simp only [Matrix.mul_apply, shiftMatrix, evalRow, one_pow, mul_one, mul_add, mul_ite, mul_zero,
    Finset.sum_add_distrib, Matrix.zero_apply]
  rw [Fin.sum_univ_eq_sum_range (fun n => if n = (j:ℕ)+1 then a ^ n else 0),
    Fin.sum_univ_eq_sum_range (fun n => if n = (j:ℕ) then a ^ n * -a else 0)]
  have := j.isLt
  simp only [Finset.sum_ite_eq', Finset.mem_range, show (j : ℕ) + 1 < N + 1 by omega,
    show (j : ℕ) < N + 1 by omega, ite_true]
  ring

theorem remainder_action_zero_of_eval_zero {A : Type} [CommRing A] {W : Type} [AddCommGroup W] [Module A W] (a : A) (N : ℕ)
    (x : Fin (N + 1) → W) (hx : act2 W (evalRow (a, 1) (N + 1)) x = 0) : act2 W (constantRemainderMatrix a N) x = 0 := by
  funext i
  rw [arithmeticAction_apply, Pi.zero_apply]
  have h := congrFun hx ()
  rw [arithmeticAction_apply, Pi.zero_apply] at h
  by_cases hi : (i : ℕ) = 0
  · simpa [constantRemainderMatrix, evalRow, hi] using h
  · simp [constantRemainderMatrix, hi]

theorem int_matrix_cast_eval_row {𝔽 : Type} [Field 𝔽] (u : ℤ) (N : ℕ) :
    intMatrixCast 𝔽 (evalRow ((u, 1) : ℤ × ℤ) N) = evalRow ((u : 𝔽), 1) N := by
  ext _ i
  simp [intMatrixCast, evalRow]

theorem int_matrix_cast_shift_matrix {𝔽 : Type} [Field 𝔽] (u : ℤ) (N : ℕ) :
    intMatrixCast 𝔽 (shiftMatrix (1 : ℤ) (-u) N) = shiftMatrix (1 : 𝔽) (-(u : 𝔽)) N := by
  ext i j
  simp only [intMatrixCast, shiftMatrix, Matrix.map_apply]
  split_ifs <;> simp

theorem dim_succ_sub_dim_le_growthRate {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} (𝔟 : SaturatedFamily M) (N : ℕ) :
    FiniteRankModel.size2 (𝔟.b (N + 1)) - FiniteRankModel.size2 (𝔟.b N) ≤ 𝔟.growthRate := by
  have hp : ((0 : 𝔽), (1 : 𝔽)) ≠ 0 := by simp [Prod.ext_iff]
  have hmono : Monotone fun e : ℕ => FiniteRankModel.size2 (𝔟.b (e + 1)) - FiniteRankModel.size2 (𝔟.b e) := by
    intro m n hmn
    simp only [← SaturatedFamily.dim_eval_image_succ_eq_sub 𝔟 hp]
    exact FiniteRankModel.dim_strictMono.monotone (SaturatedFamily.monotone_eval_image 𝔟 hp (Nat.succ_le_succ hmn))
  exact hmono.ge_of_tendsto 𝔟.tendsto_dim_diff_growthRate N

theorem dim_zero_le_zero {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} (𝔟 : SaturatedFamily M) : FiniteRankModel.size2 (𝔟.b 0) ≤ 0 := by
  have h := FiniteRankModel.dim_strictMono.monotone (le_top : 𝔟.b 0 ≤ ⊤)
  rw [FiniteRankModel.dim_top] at h
  simpa using h

theorem dim_le_mul_growthRate2 {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} (𝔟 : SaturatedFamily M) (N : ℕ) :
    FiniteRankModel.size2 (𝔟.b N) ≤ N * 𝔟.growthRate := by
  induction N with
  | zero => simpa using dim_zero_le_zero 𝔟
  | succ n ih =>
    have h := dim_succ_sub_dim_le_growthRate 𝔟 n
    push_cast
    linarith

theorem mul_growthRate_sub_degree_le_dim {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) (N : ℕ) :
    N * 𝔟.growthRate - 𝔟.degree4 ≤ FiniteRankModel.size2 (𝔟.b N) := by
  have h1 : (N : ℝ) * 𝔟.growthRate - FiniteRankModel.size2 (𝔟.b N) ≤ 𝔟.degree4 := le_ciSup h N
  linarith

theorem eval_kernel_eq_shift_map {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} (𝔟 : SaturatedFamily M) (N : ℕ) (u : ℤ) :
    𝔟.b (N + 1) ⊓ (⊥ : M.Sub Unit).comap2 (intMatrixCast 𝔽 (evalRow ((u, 1) : ℤ × ℤ) (N + 1))) =
      (𝔟.b N).map (intMatrixCast 𝔽 (shiftMatrix (1 : ℤ) (-u) N)) := by
  rw [int_matrix_cast_eval_row, int_matrix_cast_shift_matrix]
  apply le_antisymm
  · rw [SubmoduleModel.Sub.le_iff_pointwise]
    intro x hx
    have hx2 : x ∈ (𝔟.b (N + 1)).1 ⊓ ((⊥ : M.Sub Unit).comap2 (evalRow ((u : 𝔽), 1) (N + 1))).1 := by
      rw [← SubmoduleModel.Sub.val_inf]
      exact hx
    obtain ⟨hxS, hxSub⟩ := Submodule.mem_inf.mp hx2
    have hxe := SubmoduleModel.Sub.mem_comap2.mp hxSub
    rw [SubmoduleModel.Sub.val_bot2, Submodule.mem_bot] at hxe
    have hSat := 𝔟.sat 1 (-(u : 𝔽)) N (by simp [Prod.ext_iff])
    have key : act2 M.W (shiftMatrix (1 : 𝔽) (-(u : 𝔽)) N * linearQuotientMatrix (u : 𝔽) N + constantRemainderMatrix (u : 𝔽) N) x = x := by
      rw [shift_mul_quotient_add_remainder]
      simp
    rw [arithmeticAction_add, LinearMap.add_apply, remainder_action_zero_of_eval_zero _ _ x hxe, add_zero, ← arithmeticAction_comp_apply] at key
    refine SubmoduleModel.Sub.mem_map2.mpr ⟨_, ?_, key⟩
    rw [← hSat]
    refine SubmoduleModel.Sub.mem_comap2.mpr ?_
    rw [key]
    exact hxS
  · refine le_inf (𝔟.sat.mul 1 (-(u : 𝔽)) N) ?_
    rw [SubmoduleModel.Sub.map_le_iff_le_comap2, SubmoduleModel.Sub.comap_comap2, eval_row_mul_shift_matrix, SubmoduleModel.Sub.comap_zero2]
    exact le_top

theorem eval_map_le_genericFiber {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} (𝔟 : SaturatedFamily M) (N : ℕ) (u : ℤ) :
    (𝔟.b N).map (intMatrixCast 𝔽 (evalRow ((u, 1) : ℤ × ℤ) N)) ≤ 𝔟.eval2 ((u : 𝔽), 1) := by
  rw [int_matrix_cast_eval_row]
  exact le_iSup (fun e => (𝔟.b e).map (evalRow ((u : 𝔽), 1) e)) N

theorem exists_slope_data_of_finite_degree {𝔽 : Type} [Field 𝔽] {M : FiniteRankModel.{0} 𝔽} (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) :
    ∃ G : GradedSectionData M, G.S = 𝔟.b ∧ (∀ u : ℤ, G.fib u = 𝔟.eval2 ((u : 𝔽), 1)) ∧ G.rk = 𝔟.growthRate ∧ G.dg = 𝔟.degree4 :=
  ⟨{ S := 𝔟.b
     fib := fun u => 𝔟.eval2 ((u : 𝔽), 1)
     rk := 𝔟.growthRate
     dg := 𝔟.degree4
     dimLe := dim_le_mul_growthRate2 𝔟
     dim_lower_bound := mul_growthRate_sub_degree_le_dim 𝔟 h
     hDimStep := dim_succ_sub_dim_le_growthRate 𝔟
     inf_step_eq := eval_kernel_eq_shift_map 𝔟
     mapLeFiber := eval_map_le_genericFiber 𝔟
     dim_eval_eq_growthRate := fun _ => SaturatedFamily.dim_eval_eq_growthRate 𝔟 (by simp [Prod.ext_iff]) }, rfl, fun _ => rfl, rfl, rfl⟩

theorem toF_int_matrix_eq_intMatrixCast {𝔽 O : Type} [Field 𝔽] [CommRing O] [Algebra O 𝔽] {ι κ : Type} (t : Matrix κ ι ℤ) :
    (toF (toCoordPolynomial t : Matrix κ ι O) : Matrix κ ι 𝔽) = intMatrixCast 𝔽 t := by
  ext i j
  simp [toF, toCoordPolynomial, intMatrixCast]

theorem exists_dimension_realization {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : FiniteRankModel.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : ZeroEstimates.Field.IntegralModelData 𝔽 O M P 𝔓) :
    ∃ ib : DimensionRealization M B.T, ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), ib.placeImage S = B.placeImage S := by
  refine ⟨{ placeImage := B.placeImage, pure := B.pure2, bot := ?_, blockSum := B.blockSum3, comap := ?_, map := ?_ },
    fun _ _ _ => rfl⟩
  · intro ι _
    have h := B.pure2 (⊥ : M.Sub ι)
    rw [FiniteRankModel.dim_bot] at h
    exact (Closed2.isIntegralSaturated.eq_of_bound Closed2.saturated_bot_growth_rate.1 h.1 bot_le (by rw [h.2, Closed2.saturated_bot_growth_rate.2])).symm
  · intro ι κ _ _ t S S'
    have h := B.frobeniusLift_comap (toCoordPolynomial t) S S'
    rw [toF_int_matrix_eq_intMatrixCast, B.invIso, OrderIso.apply_symm_apply] at h
    exact h
  · intro ι κ _ _ t S
    have h := B.map_frobenius_lift2 (toCoordPolynomial t) S
    rw [toF_int_matrix_eq_intMatrixCast, B.iso_map, OrderIso.apply_symm_apply] at h
    exact h

end ZeroEstimates.Field.SlopeEstimates
