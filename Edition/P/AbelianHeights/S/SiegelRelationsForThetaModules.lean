/- Reading edition
Combines product expansion bounds, the count of symmetry signatures, and a Fourier
determination hypothesis. It produces a nonzero integer polynomial relation of controlled
degree and coefficient size among given modular functions.
-/

module
public import P.AbelianHeights.T.ThetaRelationBudgets
public import P.AbelianHeights.B.BoundedCyclotomicFourierExpansions
public import P.AbelianHeights.W.WeightedExponentVectorCounting
public import P.Arithmetic.S.SmallIntegerKernelVector
public import P.AbelianHeights.M.ModularTransformationComposition
public import P.AbelianHeights.T.ThetaTransformationDiscreteData

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations

open Matrix Complex MvPolynomial

variable {g M : ℕ}

private theorem card_symmetric_index3 (g : ℕ) : Fintype.card (SymmetricIndex g) = normalizedDimensionGain g := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_comm, normalizedDimensionGain]

private theorem degree_bound_pow2 {d : ℕ} {F : SiegelChartAlgebra g} (hF : isHomogeneousInScale d F) (e : ℕ) :
    isHomogeneousInScale (d * e) (F ^ e) := by
  induction e with
  | zero => simpa using is_homogeneous_in_scale_const (g := g) 1
  | succ e ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul hF

private theorem degree_bound_prod2 {ι : Type*} (s : Finset ι) (d : ι → ℕ) (F : ι → SiegelChartAlgebra g)
    (hF : ∀ i ∈ s, isHomogeneousInScale (d i) (F i)) : isHomogeneousInScale (∑ i ∈ s, d i) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using is_homogeneous_in_scale_const (g := g) 1
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem bounded_expansion_monomial (hM : 0 < M) {ι : Type} [Fintype ι] (Y : ι → SiegelChartAlgebra g) (w e : ι → ℕ)
    {H E W : ℕ} (hH : 1 ≤ H) (hExpansion34 : ∀ i, hasBoundedCyclotomicExpansion M (w i) H E (Y i)) (hwe : ∑ i, w i * e i = W)
    (hde : ∑ i, e i ≤ W) :
    hasBoundedCyclotomicExpansion M W (2 ^ (normalizedDimensionGain g * Fintype.card ι) * (2 ^ normalizedDimensionGain g * H) ^ W)
      ((E + normalizedDimensionGain g) * W + normalizedDimensionGain g * Fintype.card ι) (∏ i, Y i ^ e i) := by
  have h := bounded_expansion_prod hM Finset.univ (fun i => w i * e i)
    (fun i => (2 ^ Fintype.card (SymmetricIndex g) * H) ^ e i) (fun i => (E + Fintype.card (SymmetricIndex g)) * e i)
    (fun i => Y i ^ e i) fun i _ => (hExpansion34 i).pow hM (e i)
  rw [hwe, card_symmetric_index3] at h
  refine h.mono ?_ ?_
  · rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_comm (Fintype.card ι)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.one_le_iff_ne_zero.2 (by positivity)) hde)
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_comm (Fintype.card ι)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hde) _

private theorem card_action_signature (hM : 0 < M) :
    haveI : NeZero (8 * M ^ 2) := ⟨by positivity⟩
    Fintype.card (ActionSignature g M) = actionSignatureCount g M := by
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  simp only [ActionSignature, ThetaCharacteristic, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, actionSignatureCount]
  ring_nf

theorem exists_bounded_relation_of_determination (hM : 0 < M) {ι : Type} [Fintype ι] [DecidableEq ι] (X : ι → SiegelChartAlgebra g)
    (Y : ActionSignature g M → ι → SiegelChartAlgebra g) (w : ι → ℕ) {k H E C : ℕ} (i₀ : ι)
    (hcard : normalizedDimensionGain g + 2 ≤ Fintype.card ι) (hi₀ : w i₀ = 1) (hw : ∀ i, 1 ≤ w i ∧ w i ≤ k) (hH : 1 ≤ H)
    (hC : 1 ≤ C) (hX : ∀ i, X i ∈ thetaJacobianAlgebra g M ∧ isHomogeneousInScale (w i) (X i))
    (hY : ∀ (Γ : ThetaChartTransformation g M) (i : ι), Γ.comap7 (Y Γ.discreteData2 i) = X i)
    (hExpansion34 : ∀ κ i, hasBoundedCyclotomicExpansion M (w i) H E (Y κ i)) (hVanishing14 : lowFourierVanishingImpliesZero g M C) :
    ∃ P : MvPolynomial ι ℤ, P ≠ 0 ∧ P.totalDegree ≤ relationDegreeBound3 g M (Fintype.card ι) k C ∧
      ∑ a ∈ P.support, (P.coeff a).natAbs ≤ relationSizeBound2 g M (Fintype.card ι) k H E C ∧ aeval X P = 0 := by
  classical
  have : NeZero (8 * M ^ 2) := ⟨by positivity⟩
  obtain ⟨r, hr⟩ : ∃ r, r = Fintype.card ι := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S, S = monomialCountBound3 g M r k C := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = relationDegreeBound3 g M r k C := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = C * (W + 1) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = coefficientHeightBound g M r k H E C := ⟨_, rfl⟩
  rw [← hr, ← hW]
  have hk : 1 ≤ k := hi₀ ▸ (hw i₀).2
  have hr1 : 1 ≤ r := by omega
  have hS' : S = 2 * (actionSignatureCount g M * (8 * M ^ 2)) * (3 * C * k * r) ^ normalizedDimensionGain g := by
    rw [hS, monomialCountBound3]
    ring
  have hScalePos : 0 < actionSignatureCount g M := by
    unfold actionSignatureCount
    have := Nat.factorial_pos (M ^ (2 * g))
    positivity
  have hOneLeS : 1 ≤ S := by
    rw [hS']
    have : 0 < 3 * C * k * r := by positivity
    have := pow_pos this (normalizedDimensionGain g)
    have : 0 < 8 * M ^ 2 := by positivity
    nlinarith [Nat.mul_le_mul hScalePos this]
  have hWEqMul : W = r * k * (S - 1) := by rw [hW, hS, relationDegreeBound3]
  have hsub : Fintype.card {j // j ≠ i₀} = r - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hr]
  have hsum : ∑ j : {j // j ≠ i₀}, w j * (S - 1) ≤ W := by
    calc ∑ j : {j // j ≠ i₀}, w j * (S - 1) ≤ ∑ _j : {j // j ≠ i₀}, k * (S - 1) :=
          Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hw j).2
      _ = (r - 1) * (k * (S - 1)) := by rw [Finset.sum_const, Finset.card_univ, hsub, smul_eq_mul]
      _ ≤ W := by rw [hWEqMul, mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.sub_le r 1)
  set e := weightedExponentVector w i₀ W (S - 1)
  have hwe : ∀ a, ∑ i, w i * e a i = W := fun a => weighted_sum_eq hi₀ hsum a
  have hde : ∀ a, ∑ i, e a i ≤ W := fun a => sum_exponents_le (fun i => (hw i).1) hi₀ hsum a
  have hUniformBound : ∀ κ a, hasBoundedCyclotomicExpansion M W (2 ^ (normalizedDimensionGain g * r) * (2 ^ normalizedDimensionGain g * H) ^ W)
      ((E + normalizedDimensionGain g) * W + normalizedDimensionGain g * r) (∏ i, Y κ i ^ e a i) := fun κ a => by
    rw [hr]
    exact bounded_expansion_monomial hM (Y κ) w (fun i => e a i) hH (hExpansion34 κ) (hwe a) (hde a)
  choose wt hwt using fun κ a m => (hUniformBound κ a).2.2 m
  let dec : (SymmetricIndex g → Fin (2 * T + 1)) → SymmetricIndex g → ℤ := fun i p => (i p : ℤ) - T
  let Mat : Matrix (ActionSignature g M × (SymmetricIndex g → Fin (2 * T + 1)) × Fin (8 * M ^ 2))
      ({j // j ≠ i₀} → Fin (S - 1 + 1)) ℤ := fun x a =>
    if frequencyTrace (dec x.2.1) ≤ (T : ℤ) then wt x.1 a (dec x.2.1) x.2.2 else 0
  have hMatEntryBound : ∀ x a, |Mat x a| ≤ (A : ℤ) := by
    rintro ⟨κ, i, j⟩ a
    simp only [Mat]
    split_ifs with hStepError
    · obtain ⟨-, hb⟩ := hwt κ a (dec i)
      have hDecSuccLe : (frequencyTrace (dec i)).toNat + 1 ≤ T + 1 := by omega
      calc |wt κ a (dec i) j| ≤ ∑ j', |wt κ a (dec i) j'| :=
            Finset.single_le_sum (f := fun j' => |wt κ a (dec i) j'|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ j)
        _ ≤ _ := hb
        _ ≤ (A : ℤ) := by
          rw [hA, coefficientHeightBound, ← hW, ← hT]
          exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hDecSuccLe _)
    · simp
  have hcol : Fintype.card ({j // j ≠ i₀} → Fin (S - 1 + 1)) = S ^ (r - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, hsub, Nat.sub_add_cancel hOneLeS]
  have hrows : 2 * Fintype.card (ActionSignature g M × (SymmetricIndex g → Fin (2 * T + 1)) × Fin (8 * M ^ 2)) ≤
      Fintype.card ({j // j ≠ i₀} → Fin (S - 1 + 1)) := by
    rw [hcol, Fintype.card_prod (ActionSignature g M), card_action_signature hM, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, card_symmetric_index3, hT, hWEqMul, hS']
    have h := count_bound_inequality (normalizedDimensionGain g) r k C (actionSignatureCount g M * (8 * M ^ 2)) (by omega) hk hC
    calc _ = 2 * (actionSignatureCount g M * (8 * M ^ 2) * (2 * (C * (r * k * (2 * (actionSignatureCount g M * (8 * M ^ 2)) *
          (3 * C * k * r) ^ normalizedDimensionGain g - 1) + 1)) + 1) ^ normalizedDimensionGain g) := by ring
      _ ≤ _ := h
  obtain ⟨c, hc0, hcM, hcb⟩ := ArithmeticCore.HeightUnderFieldExtension.exists_small_int_kernel_vector Mat A hMatEntryBound hrows Fintype.card_pos
  rw [hcol] at hcb
  let P : MvPolynomial ι ℤ := ∑ a, monomial (e a) (c a)
  have hExponentInjective : Function.Injective e := weighted_exponent_vector_injective w i₀ W (S - 1)
  have hcoeff : ∀ b, P.coeff (e b) = c b := fun b => by
    simp only [P, coeff_sum, coeff_monomial, hExponentInjective.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hsupp : P.support ⊆ Finset.univ.image e := fun b hb => by
    rw [mem_support_iff] at hb
    by_contra hn
    refine hb ?_
    simp only [P, coeff_sum, coeff_monomial]
    exact Finset.sum_eq_zero fun a _ =>
      ite_eq_right_iff.2 fun h => absurd (Finset.mem_image.2 ⟨a, Finset.mem_univ a, h⟩) hn
  have hAevalEqSum : aeval X P = ∑ a, (c a : ℂ) • ∏ i, X i ^ e a i := by
    simp only [P, map_sum, aeval_monomial]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.prod_fintype _ _ fun i => pow_zero _, Int.cast_smul_eq_zsmul, zsmul_eq_mul, eq_intCast]
  refine ⟨P, fun hP => ?_, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := Function.ne_iff.1 hc0
    exact hb (by rw [← hcoeff b, hP]; simp)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a _ => (totalDegree_monomial_le _ _).trans ?_)
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    exact hde a
  · calc ∑ b ∈ P.support, (P.coeff b).natAbs ≤ ∑ b ∈ Finset.univ.image e, (P.coeff b).natAbs :=
          Finset.sum_le_sum_of_subset hsupp
      _ = ∑ a, (c a).natAbs := by
          rw [Finset.sum_image fun a _ b _ h => hExponentInjective h]
          simp only [hcoeff]
      _ ≤ ∑ _a : {j // j ≠ i₀} → Fin (S - 1 + 1), S ^ (r - 1) * (A + 1) := Finset.sum_le_sum fun a _ => by
          have h := hcb a
          rw [← Int.natCast_natAbs] at h
          exact_mod_cast h
      _ = relationSizeBound2 g M r k H E C := by
          rw [Finset.sum_const, Finset.card_univ, hcol, smul_eq_mul, relationSizeBound2, ← hS, ← hA, mul_assoc]
  ·
    have hMonomialSpec : ∀ a, ∏ i, X i ^ e a i ∈ thetaJacobianAlgebra g M ∧ isHomogeneousInScale W (∏ i, X i ^ e a i) := fun a => by
      refine ⟨Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hX i).1 _, ?_⟩
      have h := degree_bound_prod2 Finset.univ (fun i => w i * e a i) (fun i => X i ^ e a i)
        fun i _ => degree_bound_pow2 (hX i).2 (e a i)
      rwa [hwe a] at h
    rw [hAevalEqSum]
    refine hVanishing14 W _ (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span (hMonomialSpec a)))
      fun Γ G _ hG m hm => ?_
    have hMapSumEq : Γ.comap7 (∑ a, (c a : ℂ) • ∏ i, Y Γ.discreteData2 i ^ e a i) = ∑ a, (c a : ℂ) • ∏ i, X i ^ e a i := by
      simp only [map_sum, map_smul, map_prod, map_pow, hY]
    rw [Γ.liftLaurent_injective (hG.trans hMapSumEq.symm), map_sum]
    simp only [map_smul, smul_eq_mul]
    by_cases hadm : isAdmissibleFrequency m
    · have hWeightLeT : frequencyTrace m ≤ (T : ℤ) := by rw [hT]; push_cast; exact hm
      have hAbsMLeT : ∀ p, |m p| ≤ (T : ℤ) := abs_le_of_frequency_trace_le hadm hWeightLeT
      let i : SymmetricIndex g → Fin (2 * T + 1) := fun p =>
        ⟨(m p + T).toNat, by have := abs_le.1 (hAbsMLeT p); omega⟩
      have hDecEqM : dec i = m := funext fun p => by
        have := abs_le.1 (hAbsMLeT p)
        simp only [dec, i]
        omega
      have hWeightedSumZero : ∀ j, ∑ a, wt Γ.discreteData2 a m j * c a = 0 := fun j => by
        have h := congrFun hcM (Γ.discreteData2, i, j)
        simp only [mulVec, dotProduct, Mat, hDecEqM, hWeightLeT, ite_true, Pi.zero_apply] at h
        exact h
      simp only [fun a => (hwt Γ.discreteData2 a m).1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have h := congrArg (fun z : ℤ => (z : ℂ) * thetaRootOfUnity M ^ (j : ℕ)) (hWeightedSumZero j)
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_zero, zero_mul, Finset.sum_mul] at h
      rw [← h]
      refine Finset.sum_congr rfl fun a _ => ?_
      ring
    · refine Finset.sum_eq_zero fun a _ => ?_
      rw [(hUniformBound Γ.discreteData2 a).1.fourier_coeff_eq_zero_of_inadmissible hM W hadm, mul_zero]

end ArithmeticCore.AbelianHeights2.BoundedDifferenceChartEquations
