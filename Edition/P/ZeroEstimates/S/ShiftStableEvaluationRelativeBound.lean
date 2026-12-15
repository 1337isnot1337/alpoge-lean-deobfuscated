/- Reading edition
Develops coordinate-row and shift-matrix divisibility identities to prove a step-shifting
lift inequality and deduce a relative distance bound for shift-stable subobjects under
evaluation rows.
-/

module

public import P.ZeroEstimates.L.LocalPlaceAndReductionStructures
public import P.Auxiliary.E.EvaluationRowsAndTruncation
public import P.ZeroEstimates.C.ConstraintOperatorAlgebraicProperties
public import P.ZeroEstimates.C.ConstraintOperatorMapAndAdjunction
public import P.ZeroEstimates.C.ConstraintOperatorCongruenceBound
public import P.ZeroEstimates.G.GridGeometryPadicValuationProperties
public import P.ZeroEstimates.F.FrobeniusLiftLatticePreservation

@[expose] public section

noncomputable section
open Polynomial
namespace ZeroEstimates.Field.IntegralModelData
open AuxiliaryTheory
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : IntegralModelData 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem val_pow_eq_mul {a : O} (ha : a ≠ 0) : ∀ k : ℕ, B.val (a ^ k) = k * B.val a
  | 0 => by
    have h := B.mem_and_val_mul (a := 1) (b := 1) one_ne_zero one_ne_zero
    simp only [mul_one] at h
    simp only [pow_zero, zero_mul]
    omega
  | k + 1 => by
    rw [pow_succ, B.mem_and_val_mul (pow_ne_zero k ha) ha, val_pow_eq_mul ha k]
    ring

theorem constraintOp_zero (S : B.T.Sub ι) : B.map25 (0 : Matrix κ ι O) S = ⊥ := by
  show B.iso κ _ = ⊥
  rw [SubmoduleModel.Sub.map_zero2, map_bot]

open Classical in
def coordRow {R : Type} [CommRing R] {J : Type} (j : J) : Matrix Unit J R :=
  fun _ i => if i = j then 1 else 0

omit [CharZero 𝔽] [IsDomain O] in
theorem toF_coordRow {n : ℕ} (j : Fin n) : toF (𝔽 := 𝔽) (coordRow (R := O) j) = coordRow j := by
  ext k i
  simp only [toF, Matrix.map_apply, coordRow]
  split_ifs <;> simp

omit [CharZero 𝔽] [IsDomain O] in
theorem toF_multMatrix_X (n : ℕ) : toF (𝔽 := 𝔽) (LocalModels.multMatrix (X : O[X]) n n) = LocalModels.multMatrix (X : 𝔽[X]) n n := by
  ext r i
  simp only [toF, Matrix.map_apply, LocalModels.multMatrix, ← pow_succ', Polynomial.coeff_X_pow]
  split_ifs <;> simp

theorem eval_row_eq_sum_smul (a : O) (n : ℕ) : LocalModels.evalRow (a, 1) n =
    ∑ j : Fin n, a ^ (j : ℕ) • (coordRow j : Matrix Unit (Fin n) O) := by
  ext k i
  rw [Matrix.sum_apply, Finset.sum_eq_single i]
  · simp [coordRow, LocalModels.evalRow]
  · intro b _ hb
    simp [coordRow, Ne.symm hb]
  · simp

theorem constraintOp_evalRow_le_of_coord_le {a : O} (ha : a ≠ 0) {n : ℕ} {U : ℕ → M.Sub Unit} {N : B.T.Sub Unit}
    (hN : ∀ i : ℕ, B.T.scale2 ((i * B.val a : ℕ) : ℝ) (B.placeImage (U i)) ≤ N) {Y : B.T.Sub (Fin n)}
    (hY : ∀ j : Fin n, B.map25 (coordRow j) Y ≤ B.placeImage (U j)) : B.map25 (LocalModels.evalRow (a, 1) n) Y ≤ N := by
  classical
  rw [eval_row_eq_sum_smul]
  refine Finset.sum_induction _ (fun t => B.map25 t Y ≤ N) ?_ ?_ ?_
  · intro t t' h h'
    exact (B.constraintOp_add_le t t' Y).trans (sup_le h h')
  · rw [constraintOp_zero]
    exact bot_le
  · intro j _
    have hmul : B.map25 (a ^ (j : ℕ) • (coordRow j : Matrix Unit (Fin n) O)) Y =
        B.map25 (a ^ (j : ℕ) • (1 : Matrix Unit Unit O)) (B.map25 (coordRow j) Y) := by
      rw [B.constraint_op_comp, Matrix.smul_mul, Matrix.one_mul]
    rw [hmul]
    calc _ ≤ B.map25 (a ^ (j : ℕ) • (1 : Matrix Unit Unit O)) (B.placeImage (U j)) :=
          (B.gc_constraintOp_pullback _).monotone_l (hY j)
      _ = B.T.scale2 (B.val (a ^ (j : ℕ)) : ℝ) (B.placeImage (U j)) :=
          B.scalar _ (pow_ne_zero _ ha) _ (B.pure2 _).1.1
      _ ≤ N := by
          rw [B.val_pow_eq_mul ha]
          exact hN j

omit [IsDomain O] in
theorem pow_dvd_evalRow_mul_shift (a : O) (n : ℕ) (k : Unit) (i : Fin n) :
    a ^ n ∣ (LocalModels.evalRow (a, 1) n * (a • (1 : Matrix (Fin n) (Fin n) O) - LocalModels.multMatrix (X : O[X]) n n)) k i -
      (0 : Matrix Unit (Fin n) O) k i := by
  have hs : (LocalModels.evalRow (a, 1) n * LocalModels.multMatrix (X : O[X]) n n) k i =
      ∑ r : Fin n, if (r : ℕ) = i + 1 then a ^ (r : ℕ) else 0 := by
    simp only [Matrix.mul_apply, LocalModels.evalRow, LocalModels.multMatrix, ← pow_succ', Polynomial.coeff_X_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  rw [Matrix.mul_sub, Matrix.sub_apply, hs, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply]
  simp only [LocalModels.evalRow, one_pow, mul_one, smul_eq_mul, Matrix.zero_apply, sub_zero]
  by_cases h : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, h⟩ : Fin n)
      (fun b _ hb => by
        split_ifs with h'
        · exact absurd (Fin.ext h') hb
        · rfl) (fun h' => absurd (Finset.mem_univ _) h')]
    simp only [ite_true, pow_succ]
    rw [mul_comm, sub_self]
    exact dvd_zero _
  · rw [Finset.sum_eq_zero fun r _ => by
      split_ifs with h'
      · omega
      · rfl]
    have hn : a ^ n = a * a ^ (i : ℕ) := (congrArg (fun m => a ^ m) (by omega : n = (i : ℕ) + 1)).trans (pow_succ' a _)
    rw [sub_zero, hn]

theorem scale_lift_shift_step_le {a : O} (ha : a ≠ 0) {n : ℕ} {U : ℕ → M.Sub Unit} (top : U n = ⊤)
    {N : B.T.Sub Unit} (hN : ∀ i : ℕ, B.T.scale2 ((i * B.val a : ℕ) : ℝ) (B.placeImage (U i)) ≤ N)
    {H : M.Sub (Fin n)} (hMulXStable : H.map (LocalModels.multMatrix (X : 𝔽[X]) n n) ≤ H) (i : ℕ) :
    B.T.scale2 (B.val a : ℝ) (B.placeImage (H ⊓ LocalModels.productSub fun j : Fin n => U (j + (i + 1)))) ≤
      B.placeImage (H ⊓ LocalModels.productSub fun j : Fin n => U (j + i)) ⊔ B.comap9 (LocalModels.evalRow (a, 1) n) N := by
  classical
  have hS := (B.pure2 (H ⊓ LocalModels.productSub fun j : Fin n => U (j + (i + 1)))).1
  have hScalarAct : B.map25 (a • (1 : Matrix (Fin n) (Fin n) O)) (B.placeImage (H ⊓ LocalModels.productSub fun j : Fin n => U (j + (i + 1))))
      = B.T.scale2 (B.val a : ℝ) (B.placeImage (H ⊓ LocalModels.productSub fun j : Fin n => U (j + (i + 1)))) := B.scalar a ha _ hS.1
  rw [← hScalarAct]
  have hsplit : a • (1 : Matrix (Fin n) (Fin n) O) = LocalModels.multMatrix (X : O[X]) n n +
      (a • (1 : Matrix (Fin n) (Fin n) O) - LocalModels.multMatrix (X : O[X]) n n) := by abel
  rw [hsplit]
  refine (B.constraintOp_add_le _ _ _).trans (sup_le_sup ?_ ?_)
  · refine le_trans (B.map_frobenius_lift2 _ _) (B.placeImage.monotone ?_)
    rw [toF_multMatrix_X]
    refine le_inf ((SubmoduleModel.Sub.map_mono2 _ inf_le_left).trans hMulXStable) ?_
    exact (SubmoduleModel.Sub.map_mono2 _ inf_le_right).trans (EvaluationDefects.map_shift_sigma_tensor_le U n i)
  · refine (B.gc_constraintOp_pullback (LocalModels.evalRow (a, 1) n)).le_u ?_
    rw [B.constraint_op_comp]
    refine (B.constraintOp_le_of_dvd_sub (pow_ne_zero n ha) (pow_dvd_evalRow_mul_shift a n) hS.1 hS.2.1).trans ?_
    rw [constraintOp_zero, bot_sup_eq, B.val_pow_eq_mul ha, ← B.lift_top2, ← top]
    exact hN n

theorem eval_rel_bound_of_shift_stable {a : O} (ha : a ≠ 0) {n : ℕ} {U : ℕ → M.Sub Unit} (mono : Monotone U) (top : U n = ⊤)
    {N : B.T.Sub Unit} (hN : ∀ i : ℕ, B.T.scale2 ((i * B.val a : ℕ) : ℝ) (B.placeImage (U i)) ≤ N)
    {H : M.Sub (Fin n)} (hMulXStable : H.map (LocalModels.multMatrix (X : 𝔽[X]) n n) ≤ H) :
    B.T.rel (B.map25 (LocalModels.evalRow (a, 1) n) (B.placeImage H)) N +
      ENNReal.ofReal (B.val a * FiniteRankModel.size2 (H ⊓ LocalModels.productSub fun j : Fin n => U j)) ≤
      ENNReal.ofReal (B.val a * FiniteRankModel.size2 H) := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : ℕ → M.Sub (Fin n), ∀ i, F i = H ⊓ LocalModels.productSub fun j : Fin n => U (j + i) :=
    ⟨_, fun _ => rfl⟩
  have pure : ∀ i, B.T.isIntegralSaturated (B.placeImage (F i)) := fun i => (B.pure2 _).1
  have mono' : ∀ i, B.placeImage (F i) ≤ B.placeImage (F (i + 1)) := fun i => by
    rw [hF, hF]
    exact B.placeImage.monotone (inf_le_inf_left _ (LocalModels.sigmaTensor_mono fun j => mono (by omega)))
  have h₀ : B.placeImage (F 0) ≤ B.comap9 (LocalModels.evalRow (a, 1) n) N := by
    refine (B.gc_constraintOp_pullback _).le_u (B.constraintOp_evalRow_le_of_coord_le ha hN fun j => (B.gc_constraintOp_pullback _).l_le ?_)
    have hle : F 0 ≤ ⊤ ⊓ (U j).comap2 (toF (coordRow (R := O) j)) := by
      rw [toF_coordRow, top_inf_eq, hF]
      refine inf_le_right.trans ?_
      simp only [LocalModels.productSub, add_zero]
      exact iInf_le (fun j' : Fin n => (U j').comap2 (coordRow (R := 𝔽) j')) j
    exact (B.placeImage.monotone hle).trans ((B.frobeniusLift_comap _ _ _).le.trans inf_le_right)
  have step : ∀ i, B.T.scale2 (B.val a : ℝ) (B.placeImage (F (i + 1))) ≤ B.placeImage (F i) ⊔ B.comap9 (LocalModels.evalRow (a, 1) n) N :=
    fun i => by
      rw [hF, hF]
      exact B.scale_lift_shift_step_le ha top hN hMulXStable i
  have hc := EvaluationDefects.rel_chain_le_growth_increment pure mono' h₀ (Nat.cast_nonneg _) step n
  have hFn : F n = H := by
    rw [hF]
    have hU : (fun j : Fin n => U (j + n)) = fun _ => ⊤ :=
      funext fun j => top_le_iff.mp (by rw [← top]; exact mono (by omega))
    rw [hU, LocalModels.sigmaTensor_top, inf_top_eq]
  have hF0 : F 0 = H ⊓ LocalModels.productSub fun j : Fin n => U j := by simp [hF]
  rw [hFn, hF0, (B.pure2 _).2, (B.pure2 _).2] at hc
  have e : B.T.rel (B.map25 (LocalModels.evalRow (a, 1) n) (B.placeImage H)) N =
      B.T.rel (B.placeImage H) (B.comap9 (LocalModels.evalRow (a, 1) n) N) := by
    rw [← B.rel_constraintOp_sup_eq_rel_pullback]
    exact (MeasuredSystem.rel_sup_left _ _ _).symm
  rw [e]
  exact hc

end ZeroEstimates.Field.IntegralModelData
