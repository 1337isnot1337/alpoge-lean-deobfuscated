/- Reading edition
Proves valuation power homogeneity, shows that evaluation rows match their length-n
truncations modulo a^n, and deduces an operator upper bound for lifted subobjects under
truncation.
-/

module
public import P.ZeroEstimates.L.LocalPlaceAndReductionStructures
public import P.ZeroEstimates.C.ConstraintOperatorCongruenceBound
public import P.ZeroEstimates.G.GridGeometryPadicValuationProperties
public import P.ZeroEstimates.C.ConstraintOperatorAlgebraicProperties

@[expose] public section

noncomputable section
namespace ZeroEstimates.Field.IntegralModelData
open AuxiliaryTheory
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteRankModel.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : IntegralModelData 𝔽 O M P 𝔓) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem val_pow2 {a : O} (ha : a ≠ 0) (n : ℕ) : B.val (a ^ n) = n * B.val a := by
  have h1 : B.val (1 : O) = 0 := by
    have h := B.mem_and_val_mul (one_ne_zero (α := O)) (one_ne_zero (α := O))
    rw [mul_one] at h
    omega
  induction n with
  | zero => simpa using h1
  | succ k ih =>
    rw [pow_succ, B.mem_and_val_mul (pow_ne_zero k ha) ha, ih]
    ring

theorem pow_dvd_evalRow_sub_trunc (a : O) (e n : ℕ) (k : Unit) (i : Fin e) :
    a ^ n ∣ LocalModels.evalRow (a, 1) e k i - (LocalModels.evalRow (a, 1) n * LocalModels.trunc O n e) k i := by
  simp only [LocalModels.evalRow, LocalModels.trunc, Matrix.mul_apply, one_pow, mul_one, mul_ite, mul_zero]
  by_cases h : (i : ℕ) < n
  · rw [Finset.sum_eq_single (⟨i, h⟩ : Fin n)]
    · simp
    · intro j _ hj
      rw [ite_eq_right_iff]
      intro hji
      exact absurd (Fin.ext hji) hj
    · intro hj
      exact absurd (Finset.mem_univ _) hj
  · rw [Finset.sum_eq_zero]
    · rw [sub_zero]
      exact pow_dvd_pow a (not_lt.1 h)
    · intro j _
      rw [ite_eq_right_iff]
      intro hji
      exact absurd (hji ▸ j.2) h

theorem map_ev_le_of_trunc_le {a : O} (ha : a ≠ 0) {e n : ℕ} {Γ : M.Sub (Fin e)} {H : M.Sub (Fin n)}
    (hIndexJ : Γ.map (LocalModels.trunc 𝔽 n e) ≤ H) :
    B.map25 (LocalModels.evalRow (a, 1) e) (B.placeImage Γ) ≤
      B.map25 (LocalModels.evalRow (a, 1) n) (B.placeImage H) ⊔ B.T.scale2 ((n * B.val a : ℕ) : ℝ) (B.T.o.pow Unit) := by
  have hY := B.pure2 Γ
  have h1 := B.constraintOp_le_of_dvd_sub (pow_ne_zero n ha) (pow_dvd_evalRow_sub_trunc a e n) hY.1.1 hY.1.2.1
  rw [val_pow2 B ha n] at h1
  refine h1.trans (sup_le_sup_right ?_ _)
  rw [← B.constraint_op_comp]
  apply (B.gc_constraintOp_pullback _).monotone_l
  have hToFTrunc : toF (𝔽 := 𝔽) (LocalModels.trunc O n e) = LocalModels.trunc 𝔽 n e := by
    ext i j
    simp only [toF, Matrix.map_apply, LocalModels.trunc]
    split_ifs <;> simp
  calc B.map25 (LocalModels.trunc O n e) (B.placeImage Γ) ≤ B.placeImage (Γ.map (toF (𝔽 := 𝔽) (LocalModels.trunc O n e))) := B.map_frobenius_lift2 _ Γ
    _ = B.placeImage (Γ.map (LocalModels.trunc 𝔽 n e)) := by rw [hToFTrunc]
    _ ≤ B.placeImage H := B.placeImage.monotone hIndexJ

end ZeroEstimates.Field.IntegralModelData
