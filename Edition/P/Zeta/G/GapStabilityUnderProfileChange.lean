/- Reading edition
Combines injectivity transfer, rational entry bounds, and logarithmic cost estimates to
show the score gap changes by at most C·b times the symmetric dimension difference plus
C·b·log(2b).
-/

module
public import P.Zeta.P.PresentationMatricesForLocalExpansion
public import P.Zeta.T.TriangularPresentationMatrix
public import P.Zeta.T.TorusConjugateMatrixBounds
public import P.Zeta.V.VertexFlaggedInvariance
public import P.Zeta.P.PresentationEntryBounds
public import P.ZeroEstimates.F.FrobeniusScoreInjectiveMatrixBound
public import P.ZeroEstimates.R.RegularRepresentationAlgebra
public import P.ZeroEstimates.I.IntegralBasisHouseBounds

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ZetaTheory.GridApproximation.Scatter

open AuxiliaryTheory ZeroEstimates ZeroEstimates.Field MetricCone

namespace NormBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem mulVec_injective_of_cast {κ ι : Type} [Fintype ι] {t : Matrix κ ι (𝓞 L)}
    (ht : Function.Injective (toF t : Matrix κ ι L).mulVec) : Function.Injective t.mulVec := by
  intro x y hxy
  have hinj : Function.Injective (algebraMap (𝓞 L) L) := FaithfulSMul.algebraMap_injective (𝓞 L) L
  have key : ∀ w : ι → 𝓞 L, (toF t : Matrix κ ι L).mulVec (fun i => algebraMap (𝓞 L) L (w i)) =
      fun j => algebraMap (𝓞 L) L (t.mulVec w j) := by
    intro w
    funext j
    exact (RingHom.map_mulVec (algebraMap (𝓞 L) L) t w j).symm
  have h2 : (fun j => algebraMap (𝓞 L) L (t.mulVec x j)) = fun j => algebraMap (𝓞 L) L (t.mulVec y j) := by
    rw [hxy]
  have h1 := ht ((key x).trans (h2.trans (key y).symm))
  funext i
  exact hinj (congrFun h1 i)

theorem exists_regular_entries_bound : ∃ A : ℝ, 1 ≤ A ∧ ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (g : Matrix κ' κ (𝓞 L))
    (X : ℝ), (∀ i j, NumberField.house ((g i j : 𝓞 L) : L) ≤ X) → entriesBoundedBy (intMatrixCast ℚ (reg2 h.ω g)) (A * X) := by
  obtain ⟨c0, hc0, hOmegaBound⟩ := exists_basis_coord_le_mul_house h.ω
  set S : ℝ := ∑ d, NumberField.house ((h.ω d : 𝓞 L) : L) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun d _ => NumberField.house_nonneg _
  refine ⟨c0 * S + 1, by nlinarith [mul_nonneg hc0 hS0], ?_⟩
  intro κ κ' _ _ g X hX p q
  show |(((h.ω.repr (g p.1 q.1 * h.ω q.2) p.2 : ℤ) : ℚ) : ℝ)| ≤ _
  rw [Rat.cast_intCast]
  refine (hOmegaBound _ _).trans ?_
  have hXNonneg : 0 ≤ X := (NumberField.house_nonneg _).trans (hX p.1 q.1)
  have hw : NumberField.house ((h.ω q.2 : 𝓞 L) : L) ≤ S :=
    Finset.single_le_sum (f := fun d => NumberField.house ((h.ω d : 𝓞 L) : L))
      (fun d _ => NumberField.house_nonneg _) (Finset.mem_univ q.2)
  have hm : NumberField.house (((g p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) ≤ X * S := by
    have hmul : (((g p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) = ((g p.1 q.1 : 𝓞 L) : L) * ((h.ω q.2 : 𝓞 L) : L) := by
      push_cast; rfl
    rw [hmul]
    exact (NumberField.house_mul_le _ _).trans (mul_le_mul (hX p.1 q.1) hw (NumberField.house_nonneg _) hXNonneg)
  calc c0 * NumberField.house (((g p.1 q.1 * h.ω q.2 : 𝓞 L)) : L) ≤ c0 * (X * S) :=
        mul_le_mul_of_nonneg_left hm hc0
    _ ≤ (c0 * S + 1) * X := by nlinarith [mul_nonneg hc0 hS0]

theorem entries_bounded_by_mono {κ κ' : Type} {t : Matrix κ' κ ℚ} {N N' : ℝ} (ht : entriesBoundedBy t N) (hN : N ≤ N') :
    entriesBoundedBy t N' := fun i j => (ht i j).trans hN

theorem nat_ceil_pos_and_log_le {A K : ℝ} (hA : 1 ≤ A) (hK : 1 ≤ K) (k b : ℕ) (hb : 1 ≤ b) :
    1 ≤ ⌈A * K ^ expansionSize k b⌉₊ ∧
      Real.log (⌈A * K ^ expansionSize k b⌉₊ : ℝ) ≤ (Real.log (2 * A) + 2 * k * Real.log K) * b := by
  have hOneLeKPow : 1 ≤ K ^ expansionSize k b := one_le_pow₀ hK
  have hY : 1 ≤ A * K ^ expansionSize k b := by nlinarith
  have hc : A * K ^ expansionSize k b ≤ (⌈A * K ^ expansionSize k b⌉₊ : ℝ) := Nat.le_ceil _
  refine ⟨Nat.one_le_cast.mp (hY.trans hc), ?_⟩
  have hlt : (⌈A * K ^ expansionSize k b⌉₊ : ℝ) < A * K ^ expansionSize k b + 1 := Nat.ceil_lt_add_one (by linarith)
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have h1 : Real.log (⌈A * K ^ expansionSize k b⌉₊ : ℝ) ≤ Real.log (2 * A * K ^ expansionSize k b) :=
    Real.log_le_log (by linarith) (by nlinarith)
  rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at h1
  have hExponentCast : ((expansionSize k b : ℕ) : ℝ) = 2 * k * b := by simp [expansionSize]
  rw [hExponentCast] at h1
  have hLogTwoANonneg : 0 ≤ Real.log (2 * A) := Real.log_nonneg (by linarith)
  have hLogKNonneg : 0 ≤ Real.log K := Real.log_nonneg hK
  have h3 := mul_le_mul_of_nonneg_left hb' hLogTwoANonneg
  nlinarith

theorem log_cost_bound_six_kb {k b n1 hHouseNonneg d : ℕ} (hn : n1 + 2 * hHouseNonneg = 6 * k * b) (hd : 1 ≤ d) (hb : 1 ≤ b) :
    3 * sizeLogCost (n1 + 2 * hHouseNonneg) + 3 * ((n1 : ℝ) + 2 * (hHouseNonneg : ℝ)) * Real.log d ≤
      18 * k * (1 + (Real.log (6 * (k + 1)) + Real.log d) / Real.log 2) * b * Real.log (2 * b) := by
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hCardNe2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hScaleAux24 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hLogTwoLe3 : Real.log 2 ≤ Real.log (2 * b) := Real.log_le_log (by norm_num) (by linarith)
  have hLogDNonneg : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hlk : 0 ≤ Real.log (6 * (k + 1)) := Real.log_nonneg (by linarith)
  have hnR : ((n1 : ℝ) + 2 * (hHouseNonneg : ℝ)) = 6 * k * b := by exact_mod_cast hn
  set S := Real.log (6 * (k + 1)) + Real.log d with hSEq3
  have hS : 0 ≤ S := add_nonneg hlk hLogDNonneg
  have h0 : (0 : ℝ) ≤ 6 * k * b := by positivity
  have hCombinedIndexLogBound : sizeLogCost (n1 + 2 * hHouseNonneg) ≤ 6 * k * b * (Real.log (2 * b) + Real.log (6 * (k + 1))) := by
    unfold sizeLogCost
    rw [hn]
    push_cast
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · have hOneLeKCast : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h1 : Real.log (2 * (6 * k    * b)) ≤ Real.log (2 * b) + Real.log (6 * (k + 1)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]
        exact Real.log_le_log (by positivity) (by nlinarith)
      exact mul_le_mul_of_nonneg_left   h1 h0
  have hSLeScaledLogTwoB : S ≤ S / Real.log 2 * Real.log (2 * b) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hScaleAux24]
    exact mul_le_mul_of_nonneg_left hLogTwoLe3 hS
  calc 3 * sizeLogCost (n1 + 2 * hHouseNonneg) + 3 * ((n1 : ℝ) + 2 * (hHouseNonneg : ℝ)) * Real.log d
      ≤ 3 * (6 * k * b * (Real.log (2 * b) + Real.log (6 * (k + 1)))) + 3 * (6 * k * b) * Real.log d := by
        rw [hnR]; linarith
    _ = 18 * k * b * (Real.log (2 * b) + S) := by rw [hSEq3]; ring
    _ ≤ 18 * k * b * (Real.log (2 * b) + S / Real.log 2 * Real.log (2 * b)) := by
        have : (0 : ℝ) ≤ 18 * k * b := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) this
    _ = _ := by ring

theorem map_smul_of_ne_zero2 {ι κ : Type} [Fintype ι] [Fintype κ] {c : L} (hc : c ≠ 0) (t : Matrix κ ι L)
    (X : h.W.M.Sub ι) : SubmoduleModel.Sub.map (c • t) X = SubmoduleModel.Sub.map t X := by
  apply Subtype.ext
  ext y
  rw [SubmoduleModel.Sub.mem_map2, SubmoduleModel.Sub.mem_map2]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c • x, X.1.smul_mem c hx, by rw [AuxiliaryTheory.arithmeticAction_smul_apply, map_smul]⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨c⁻¹ • x, X.1.smul_mem _ hx, ?_⟩
    rw [AuxiliaryTheory.arithmeticAction_smul_apply, map_smul, _root_.smul_smul, mul_inv_cancel₀ hc, _root_.one_smul]

end NormBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L)

theorem gap_stable_under_profile_change (k H : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (E : h.ExpansionData k), E.H ≤ H → E.IsAdapted (0, 1) → ∀ b : ℕ, 1 ≤ b →
    ∀ z u : Fin k → h.W.M.F, h.W.Generated (stepTensor2 h z b) → h.W.Generated (stepTensor2 h u b) →
      normalizedDegreeScoreDiff h E u b - C * b * ((FiniteRankModel.size2 (stepTensor2 h z b) - FiniteRankModel.size2 (stepTensor2 h z b ⊓ stepTensor2 h u b)) +
          (FiniteRankModel.size2 (stepTensor2 h u b) - FiniteRankModel.size2 (stepTensor2 h z b ⊓ stepTensor2 h u b))) - C * b * Real.log (2 * b) ≤
        normalizedDegreeScoreDiff h E z b := by
  classical
  obtain ⟨powerBase, hPowerBase, hpp⟩ := exists_presentation_quotient_bound (h := h) k H
  obtain ⟨Cb, hCb, hBSq⟩ := PresentationEntryBounds.exists_presentation_entry_bound h k H
  obtain ⟨A, hA, hnorm⟩ := NormBound.exists_regular_entries_bound h
  have hCardNe2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hHCastNonneg : (0 : ℝ) ≤ H := Nat.cast_nonneg H
  have hK2 : 1 ≤ 2 * (2 * (H : ℝ) + 1) * Cb := by nlinarith
  obtain ⟨c1, hc1, hFirstBoundForB⟩ : ∃ c1 : ℝ, 0 ≤ c1 ∧ ∀ b : ℕ, 1 ≤ b →
      1 ≤ ⌈A * powerBase ^ expansionSize k b⌉₊ ∧ Real.log (⌈A * powerBase ^ expansionSize k b⌉₊ : ℝ) ≤ c1 * b :=
    ⟨Real.log (2 * A) + 2 * k * Real.log powerBase,
      add_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by positivity) (Real.log_nonneg hPowerBase)),
      fun b hb => NormBound.nat_ceil_pos_and_log_le hA hPowerBase k b hb⟩
  obtain ⟨c2, hSecondConstNonneg, hScaleAux24⟩ : ∃ c2 : ℝ, 0 ≤ c2 ∧ ∀ b : ℕ, 1 ≤ b →
      1 ≤ ⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ expansionSize k b⌉₊ ∧
        Real.log (⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ expansionSize k b⌉₊ : ℝ) ≤ c2 * b :=
    ⟨Real.log (2 * A) + 2 * k * Real.log (2 * (2 * (H : ℝ) + 1) * Cb),
      add_nonneg (Real.log_nonneg (by linarith)) (mul_nonneg (by positivity) (Real.log_nonneg hK2)),
      fun b hb => NormBound.nat_ceil_pos_and_log_le hA hK2 k b hb⟩
  have hd : 1 ≤ Fintype.card h.D := by
    have hIndexNonempty : Nonempty h.D := h.ω.index_nonempty
    exact Fintype.card_pos
  obtain ⟨indexBoundConst, hIndexBoundConstNonneg, hm⟩ : ∃ indexBoundConst : ℝ, 0 ≤ indexBoundConst ∧ ∀ b n1 hHouseNonneg : ℕ, n1 + 2 * hHouseNonneg = 6 * k * b → 1 ≤ b →
      3 * sizeLogCost (n1 + 2 * hHouseNonneg) + 3 * ((n1 : ℝ) + 2 * (hHouseNonneg : ℝ)) * Real.log (Fintype.card h.D) ≤
        indexBoundConst * b * Real.log (2 * b) := by
    have hScaleAux24 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hS : 0 ≤ (Real.log (6 * (k + 1)) + Real.log (Fintype.card h.D)) / Real.log 2 :=
      div_nonneg (add_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by exact_mod_cast hd))) hScaleAux24.le
    exact ⟨18 * k * (1 + (Real.log (6 * (k + 1)) + Real.log (Fintype.card h.D)) / Real.log 2),
      by positivity, fun b n1 hHouseNonneg hn hb => NormBound.log_cost_bound_six_kb hn hd hb⟩
  refine ⟨c1 + c2 + 2 * indexBoundConst, by positivity, ?_⟩
  intro E hEq h₀ b hb z u hz hu
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hBCastNonneg : (0 : ℝ) ≤ b := by linarith
  obtain ⟨Q, hQ, hQBound⟩ := hpp E hEq h₀ b
  have hc : ((((linearFactorProduct2 E).coeff 0 : 𝓞 L) : L) ^ expansionSize k b) ≠ 0 := pow_ne_zero _ (VertexFlaggedInvariance.coeff_zero_shiftedHeight_ne_zero E h₀)
  have hProductMulVecInjective : Function.Injective (Matrix.mulVec (((toF (vertexProduct E b) : Matrix (Fin k × Fin (2 * b)) (Fin (expansionSize k b)) L) * (toF (expansionCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin k × Fin (2 * b)) L) : Matrix (Fin k × Fin (2 * b)) (Fin k × Fin (2 * b)) L))) := by
    rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact VertexFlaggedInvariance.vertex_flagged_det_ne_zero E b
  have hMatrixProduct2 : (toF (vertexProduct E b) : Matrix (Fin k × Fin (2 * b)) (Fin (expansionSize k b)) L) * (toF (productPowerCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin (expansionSize k b)) L) * (toF Q : Matrix (Fin (expansionSize k b)) (Fin k × Fin (2 * b)) L) =
      ((((linearFactorProduct2 E).coeff 0 : 𝓞 L) : L) ^ expansionSize k b) • ((toF (vertexProduct E b) : Matrix (Fin k × Fin (2 * b)) (Fin (expansionSize k b)) L) *
        (toF (expansionCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin k × Fin (2 * b)) L)) := by
    rw [Matrix.mul_assoc, show (toF (productPowerCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin (expansionSize k b)) L) *
        (toF Q : Matrix (Fin (expansionSize k b)) (Fin k × Fin (2 * b)) L) =
        ((((linearFactorProduct2 E).coeff 0 : 𝓞 L) : L) ^ expansionSize k b) • (toF (expansionCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin k × Fin (2 * b)) L) from hQ,
      Matrix.mul_smul]
  have hQMulVecInjective : Function.Injective (toF Q : Matrix (Fin (expansionSize k b)) (Fin k × Fin (2 * b)) L).mulVec := by
    intro x y hxy
    apply hProductMulVecInjective
    have h1 := congrArg (fun w => Matrix.mulVec (((toF (vertexProduct E b) : Matrix (Fin k × Fin (2 * b)) (Fin (expansionSize k b)) L) * (toF (productPowerCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin (expansionSize k b)) L) : Matrix (Fin k × Fin (2 * b)) (Fin (expansionSize k b)) L)) w) hxy
    simp only [Matrix.mulVec_mulVec, hMatrixProduct2, Matrix.smul_mulVec] at h1
    exact smul_right_injective _ hc h1
  have hMulVecInjective : Function.Injective (Matrix.mulVec (((toF (vertexProduct E b) : Matrix (Fin k × Fin (2 * b)) (Fin (expansionSize k b)) L) * (toF (productPowerCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin (expansionSize k b)) L) : Matrix (Fin k × Fin (2 * b)) (Fin (expansionSize k b)) L))) := by
    intro x y hxy
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hxy
    exact presentation_mulVec_injective (h := h) E h₀ b (vertexProduct_mulVec_injective (h := h) E b hxy)
  have hToFMul : (toF (vertexProduct E b * productPowerCoeffMatrix E b) : Matrix (Fin k × Fin (2 * b)) (Fin (expansionSize k b)) L) =
      (toF (vertexProduct E b) : Matrix (Fin k × Fin (2 * b)) (Fin (expansionSize k b)) L) * (toF (productPowerCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin (expansionSize k b)) L) := Matrix.map_mul
  have hQRegBound := reg_mulVec_injective h.ω (NormBound.mulVec_injective_of_cast hQMulVecInjective)
  have hProductRegBound := reg_mulVec_injective h.ω
    (NormBound.mulVec_injective_of_cast (t := vertexProduct E b * productPowerCoeffMatrix E b) (by rw [hToFMul]; exact hMulVecInjective))
  obtain ⟨hN1, hFirstCeilBound⟩ := hFirstBoundForB b hb
  have hRegQEntriesBounded : entriesBoundedBy (intMatrixCast ℚ (reg2 h.ω Q)) ((⌈A * powerBase ^ expansionSize k b⌉₊ : ℕ) : ℝ) :=
    NormBound.entries_bounded_by_mono (hnorm Q (powerBase ^ expansionSize k b) hQBound) (Nat.le_ceil _)
  have hHouseEntryBound : ∀ i j, NumberField.house (((vertexProduct E b * productPowerCoeffMatrix E b) i j : 𝓞 L) : L) ≤
      (2 * (2 * (H : ℝ) + 1) * Cb) ^ expansionSize k b := by
    intro i j
    rw [Matrix.mul_apply]
    push_cast
    refine (NumberField.house_sum_le_sum_house _ _).trans ?_
    have hEntryProductHouseBound : ∀ m, NumberField.house (((vertexProduct E b i m : 𝓞 L) : L) * ((productPowerCoeffMatrix E b m j : 𝓞 L) : L)) ≤
        (2 * (H : ℝ) + 1) ^ expansionSize k b * Cb ^ expansionSize k b := by
      intro m
      refine (NumberField.house_mul_le _ _).trans (mul_le_mul ?_ (hBSq E hEq b m j) (NumberField.house_nonneg _)
        (by positivity))
      refine (house_vertexProduct_coe_le (h := h) E b i m).trans (pow_le_pow_left₀ (by positivity) ?_ _)
      have : (E.H : ℝ) ≤ H := by exact_mod_cast hEq
      linarith
    refine (Finset.sum_le_sum fun m _ => hEntryProductHouseBound m).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2 : ((expansionSize k b : ℕ) : ℝ) ≤ 2 ^ expansionSize k b := by exact_mod_cast (Nat.lt_two_pow_self (n := expansionSize k b)).le
    have hCbPowNonneg : 0 ≤ Cb ^ expansionSize k b := pow_nonneg (by linarith) _
    calc ((expansionSize k b : ℕ) : ℝ) * ((2 * (H : ℝ) + 1) ^ expansionSize k b * Cb ^ expansionSize k b)
        ≤ 2 ^ expansionSize k b * ((2 * (H : ℝ) + 1) ^ expansionSize k b * Cb ^ expansionSize k b) :=
          mul_le_mul_of_nonneg_right h2 (mul_nonneg (by positivity) hCbPowNonneg)
      _ = (2 * (2 * (H : ℝ) + 1) * Cb) ^ expansionSize k b := by rw [mul_pow, mul_pow]; ring
  obtain ⟨hN2, hSecondCeilBound⟩ := hScaleAux24 b hb
  have hEntriesBounded : entriesBoundedBy (intMatrixCast ℚ (reg2 h.ω (vertexProduct E b * productPowerCoeffMatrix E b)))
      ((⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ expansionSize k b⌉₊ : ℕ) : ℝ) :=
    NormBound.entries_bounded_by_mono (hnorm _ _ hHouseEntryBound) (Nat.le_ceil _)
  have hInfGenerated : h.W.Generated (stepTensor2 h z b ⊓ stepTensor2 h u b) := SubmoduleModel.Generated.inf hz hu
  have hDimAux := map_quotient_eq_roundedGamma (h := h) E h₀ z b Q hc hQ
  have hMapEqRoundedGamma := map_quotient_eq_roundedGamma (h := h) E h₀ u b Q hc hQ
  have hRoundedGammaGenerated : h.W.Generated (expansionComap h E u b) := by rw [← hMapEqRoundedGamma]; exact SubmoduleModel.Generated.map _ hu
  have hMapInfGenerated : h.W.Generated (SubmoduleModel.Sub.map (toF Q) (stepTensor2 h z b ⊓ stepTensor2 h u b)) := SubmoduleModel.Generated.map _ hInfGenerated
  have hMapInfLeRoundedGamma : SubmoduleModel.Sub.map (toF Q) (stepTensor2 h z b ⊓ stepTensor2 h u b) ≤ expansionComap h E u b := by
    rw [← hMapEqRoundedGamma]; exact SubmoduleModel.Sub.map_mono2 _ inf_le_right
  have s1 := Ext.score_diff_le_map_of_bounded_matrix h.toExt hz hInfGenerated inf_le_left Q hQRegBound hN1 hRegQEntriesBounded
  have s2 := Ext.score_diff_le_map_of_bounded_matrix h.toExt hRoundedGammaGenerated hMapInfGenerated hMapInfLeRoundedGamma (vertexProduct E b * productPowerCoeffMatrix E b) hProductRegBound hN2 hEntriesBounded
  have hProductMap : ∀ X : h.W.M.Sub (Fin k × Fin (2 * b)),
      SubmoduleModel.Sub.map ((toF (vertexProduct E b) : Matrix (Fin k × Fin (2 * b)) (Fin (expansionSize k b)) L) *
        (toF (expansionCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin k × Fin (2 * b)) L)) X ≤ X →
      (SubmoduleModel.Sub.map (toF Q) X).map (toF (vertexProduct E b * productPowerCoeffMatrix E b)) = X := by
    intro X hX
    rw [SubmoduleModel.Sub.map_map2, hToFMul, hMatrixProduct2, NormBound.map_smul_of_ne_zero2 h hc]
    exact VertexFlaggedInvariance.map_eq_of_det_ne_zero_of_le (VertexFlaggedInvariance.vertex_flagged_det_ne_zero E b) hX
  have hSubMapEq : SubmoduleModel.Sub.map ((toF (vertexProduct E b) : Matrix (Fin k × Fin (2 * b)) (Fin (expansionSize k b)) L) *
      (toF (expansionCoeffMatrix E b) : Matrix (Fin (expansionSize k b)) (Fin k × Fin (2 * b)) L)) (stepTensor2 h z b ⊓ stepTensor2 h u b) ≤
        stepTensor2 h z b ⊓ stepTensor2 h u b :=
    le_inf ((SubmoduleModel.Sub.map_mono2 _ inf_le_left).trans (VertexFlaggedInvariance.map_vertex_flagged_le E z b))
      ((SubmoduleModel.Sub.map_mono2 _ inf_le_right).trans (VertexFlaggedInvariance.map_vertex_flagged_le E u b))
  rw [← hMapEqRoundedGamma, hProductMap _ (VertexFlaggedInvariance.map_vertex_flagged_le E u b), hProductMap _ hSubMapEq] at s2
  have hmono := (FiniteRankModel.dim_strictMono (M := h.W.M) (ι := Fin k × Fin (2 * b))).monotone
  have hDimZSubInfNonneg : 0 ≤ FiniteRankModel.size2 (stepTensor2 h z b) - FiniteRankModel.size2 (stepTensor2 h z b ⊓ stepTensor2 h u b) := sub_nonneg.2 (hmono inf_le_left)
  have hDimUSubInfNonneg : 0 ≤ FiniteRankModel.size2 (stepTensor2 h u b) - FiniteRankModel.size2 (stepTensor2 h z b ⊓ stepTensor2 h u b) := sub_nonneg.2 (hmono inf_le_right)
  have hDimMono := (FiniteRankModel.dim_strictMono (M := h.W.M) (ι := Fin (expansionSize k b))).monotone
  have hDimMapUSubMapInfNonneg : 0 ≤ FiniteRankModel.size2 (SubmoduleModel.Sub.map (toF Q) (stepTensor2 h u b)) - FiniteRankModel.size2 (SubmoduleModel.Sub.map (toF Q) (stepTensor2 h z b ⊓ stepTensor2 h u b)) :=
    sub_nonneg.2 (hDimMono (SubmoduleModel.Sub.map_mono2 _ inf_le_right))
  have hDimDiffLe : FiniteRankModel.size2 (SubmoduleModel.Sub.map (toF Q) (stepTensor2 h u b)) - FiniteRankModel.size2 (SubmoduleModel.Sub.map (toF Q) (stepTensor2 h z b ⊓ stepTensor2 h u b)) ≤
      FiniteRankModel.size2 (stepTensor2 h u b) - FiniteRankModel.size2 (stepTensor2 h z b ⊓ stepTensor2 h u b) := by
    have e1 := FiniteRankModel.dim_eq_map_add_ker (toF Q : Matrix (Fin (expansionSize k b)) (Fin k × Fin (2 * b)) L) (stepTensor2 h u b)
    have e2 := FiniteRankModel.dim_eq_map_add_ker (toF Q : Matrix (Fin (expansionSize k b)) (Fin k × Fin (2 * b)) L) (stepTensor2 h z b ⊓ stepTensor2 h u b)
    have hDimInfKernelMono := hmono (inf_le_inf_right (SubmoduleModel.Sub.comap2 (toF Q : Matrix (Fin (expansionSize k b)) (Fin k × Fin (2 * b)) L) ⊥)
      (inf_le_right : stepTensor2 h z b ⊓ stepTensor2 h u b ≤ stepTensor2 h u b))
    linarith
  have hn1 : Fintype.card (Fin k × Fin (2 * b)) + 2 * Fintype.card (Fin (expansionSize k b)) = 6 * k * b := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, expansionSize]; ring
  have hn2 : Fintype.card (Fin (expansionSize k b)) + 2 * Fintype.card (Fin k × Fin (2 * b)) = 6 * k * b := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, expansionSize]; ring
  have m1 := hm b _ _ hn1 hb
  have hIndexBound := hm b _ _ hn2 hb
  have hL : 0 ≤ Real.log (2 * b) := Real.log_nonneg (by linarith)
  have hLogCeilNonneg : 0 ≤ Real.log (⌈A * (2 * (2 * (H : ℝ) + 1) * Cb) ^ expansionSize k b⌉₊ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hN2)
  have p1 := mul_le_mul_of_nonneg_left hFirstCeilBound hDimZSubInfNonneg
  have p2 := mul_le_mul_of_nonneg_right hDimDiffLe hLogCeilNonneg
  have hScaledIndexBound := mul_le_mul_of_nonneg_left hSecondCeilBound hDimUSubInfNonneg
  have hFirstConstProductNonneg := mul_nonneg (mul_nonneg hc1 hBCastNonneg) hDimUSubInfNonneg
  have hSecondConstProductNonneg := mul_nonneg (mul_nonneg hSecondConstNonneg hBCastNonneg) hDimZSubInfNonneg
  have hIndexConstProductNonneg := mul_nonneg (mul_nonneg hIndexBoundConstNonneg hBCastNonneg) hDimZSubInfNonneg
  have hIndexConstAuxNonneg := mul_nonneg (mul_nonneg hIndexBoundConstNonneg hBCastNonneg) hDimUSubInfNonneg
  have hFirstConstLogNonneg := mul_nonneg (mul_nonneg hc1 hBCastNonneg) hL
  have hSecondConstLogNonneg := mul_nonneg (mul_nonneg hSecondConstNonneg hBCastNonneg) hL
  unfold normalizedDegreeScoreDiff
  rw [← hDimAux, ← hMapEqRoundedGamma]
  linarith

end ZetaTheory.GridApproximation.Scatter
