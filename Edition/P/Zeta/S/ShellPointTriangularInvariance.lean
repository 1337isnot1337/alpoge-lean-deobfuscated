/- Reading edition
Proves cone points are invariant under unit triangular coordinate changes, then derives
additivity, scaling, invariance, sign bounds and gram formulas for node shell points at
equal or distinct nodes.
-/

module
public import P.Zeta.P.PascalShiftMatrixAlgebra
public import P.ZeroEstimates.P.PartitionPairingsAndSignedDigits
public import P.Zeta.P.PScaledTransvectionInvariance
import P.CoordinateModels.W.WindowSchemeGeneratorCone
import P.Auxiliary.F.FiniteBoxSumsAndGramPairings
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry
import P.PrimeCoordinates.I.IndependenceAndDeterminacy
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix Rational2 ScaledTransvectionInvariance

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {n r : ℕ}

theorem cone_invariant_lower_triangular {a : ProfileFamily r} (ha : IsDecreasingTable n a) (hTableCondition : isModuliDominated p a)
    {T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hT : T.BlockTriangular OrderDual.toDual)
    (hDiagUnit2 : ∀ i, IsUnit (T i i)) {F : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hF : Uniform2 F) :
    ZeroEstimates.Cone.coneSum2 S n a (fun ω => T *ᵥ F ω) = ZeroEstimates.Cone.coneSum2 S n a F := by
  have key : ∀ d : ℕ, ZeroEstimates.Cone.coneSum2 S n a (fun ω => truncatedRows2 T (r + 1 - d) *ᵥ F ω) =
      ZeroEstimates.Cone.coneSum2 S n a F := by
    intro d
    induction d with
    | zero =>
      congr 1
      funext ω
      ext i
      rw [truncated_rows_mul_vec, if_neg (by have := i.isLt; omega)]
    | succ d ih =>
      by_cases hd : r + 1 ≤ d
      · rwa [show r + 1 - (d + 1) = r + 1 - d by omega]
      set m : Fin (r + 1) := ⟨r - d, by omega⟩ with hm
      have hMVal : (m : ℕ) = r - d := rfl
      have hY : Uniform2 fun ω => truncatedRows2 T (r + 1 - d) *ᵥ F ω := nondegenerate_mul_vec_of_is_unit_det hF (is_unit_det_truncated_rows hT hDiagUnit2 _)
      set Y : SampleDomain → Fin (r + 1) → ZMod (p ^ n) := fun ω => truncatedRows2 T (r + 1 - d) *ᵥ F ω with hYDef
      have hYApply : ∀ ω j, Y ω j = if r + 1 - d ≤ (j : ℕ) then (T *ᵥ F ω) j else F ω j :=
        fun ω j => truncated_rows_mul_vec T _ (F ω) j
      set c : Fin (r + 1) → ZMod (p ^ n) := fun j => if (j : ℕ) < m then T m j else 0 with hc
      have hCMZero : c m = 0 := show (if (m : ℕ) < m then T m m else 0) = 0 from if_neg (lt_irrefl _)
      have hAMLeAGamma : ∀ γ, c γ ≠ 0 → ∀ k, ∀ μ ∈ admissibleWindow p, a m k μ ≤ a γ k μ := by
        intro γ hγ k μ hμ
        have hGammaLtM : (γ : ℕ) < m := by
          by_contra h
          exact hγ (show (if (γ : ℕ) < m then T m γ else 0) = 0 from if_neg h)
        exact dominated_table_antitone_index hTableCondition (Fin.le_def.2 hGammaLtM.le) k μ hμ
      have step := cone_sum_update_row_invariant S ha m (hDiagUnit2 m).unit c hCMZero hAMLeAGamma Finset.univ Y hY
      rw [← ih, ← step]
      congr 1
      funext ω
      ext i
      by_cases hi : i = m
      · rw [hi, Function.update_self, truncated_rows_mul_vec, if_pos (by omega), IsUnit.unit_spec,
          hYApply ω m, if_neg (by omega)]
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), ← Finset.add_sum_erase _ _ (Finset.mem_univ m),
          hCMZero, zero_mul, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hJNeM : (j : ℕ) ≠ m := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
        rw [hYApply ω j]
        simp only [hc]
        rcases Nat.lt_or_gt_of_ne hJNeM with h | h
        · rw [if_pos h, if_neg (by omega)]
        · rw [if_neg (by omega), zero_mul, hT (OrderDual.toDual_lt_toDual.2 (Fin.lt_def.2 h)), zero_mul]
      · have hiv : (i : ℕ) ≠ m := fun h => hi (Fin.ext h)
        rw [Function.update_of_ne hi, truncated_rows_mul_vec, hYApply]
        split_ifs <;> first | rfl | omega
  have h0 : truncatedRows2 T (r + 1 - (r + 1)) = T := by
    ext i j
    simp [truncatedRows2]
  simpa only [h0] using key (r + 1)

theorem cone_invariant_upper_triangular {a : ProfileFamily r} (ha : IsDecreasingTable n a) (hra : isRowIncreasing p a)
    {T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hT : T.BlockTriangular id)
    (hDiagUnit2 : ∀ i, IsUnit (T i i)) {F : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} (hF : Uniform2 F) :
    ZeroEstimates.Cone.coneSum2 S n a (fun ω => T *ᵥ F ω) = ZeroEstimates.Cone.coneSum2 S n a F := by
  have hTFNondegenerate : Uniform2 fun ω => T *ᵥ F ω := nondegenerate_mul_vec_of_is_unit_det hF (is_unit_det_block_tri hT hDiagUnit2)
  have hT' : (T.submatrix Fin.rev Fin.rev).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have : Fin.rev j < Fin.rev i :=
      Fin.rev_lt_iff.2 (by rw [Fin.rev_rev]; exact OrderDual.toDual_lt_toDual.1 hij)
    exact hT this
  have h := cone_invariant_lower_triangular S (a := a ∘ Fin.rev) (fun i => ha _) (dominated_rev_of_increasing hra) hT' (fun i => hDiagUnit2 _)
    (nondegenerate_comp_rev hF)
  rw [cone_sum_rev_eq S ha hTFNondegenerate, cone_sum_rev_eq S ha hF, ← h]
  congr 1
  funext ω
  ext i
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  exact (Equiv.sum_comp Fin.revPerm fun j => T (Fin.rev i) j * F ω j).symm

variable {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

private theorem exists_common_basis_change {y a : ProfileFamily r} (hy : IsDecreasingTable n y) (ha : IsDecreasingTable n a) (hfy : isModuliDominated p y)
    (hTableCondition : isModuliDominated p a) (hDataZ : Uniform2 Z) {u v : IntegralProjectivePoint} (huv : IntegralProjectivePoint.weightLevelSet p u ≠ IntegralProjectivePoint.weightLevelSet p v) :
    ∃ C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), IsUnit C.det ∧
      nodeShellPoint S n y Z v = ZeroEstimates.Cone.coneSum2 S n y (fun ω => C *ᵥ Z ω) ∧
      nodeShellPoint S n a Z u = ZeroEstimates.Cone.coneSum2 S n (a ∘ Fin.rev) (fun ω => C *ᵥ Z ω) := by
  rcases v with _ | v <;> rcases u with _ | u
  · exact absurd rfl huv
  · obtain ⟨T₂, h1, hTUnit, hTwoMLeT⟩ := one_eq_triangular_mul_pascal r (u : ZMod (p ^ n))
    have hMatrixAux := nondegenerate_binomialMatrix_map hDataZ (u : ZMod (p ^ n))
    refine ⟨(pascalShiftMatrix r (u : ZMod (p ^ n))).submatrix Fin.rev id,
      is_unit_det_submatrix_rev _ (by rw [det_binomial_matrix]; exact isUnit_one), ?_, ?_⟩
    · show ZeroEstimates.Cone.coneSum2 S n (y ∘ Fin.rev) Z = _
      have e1 : ZeroEstimates.Cone.coneSum2 S n (y ∘ Fin.rev) Z =
          ZeroEstimates.Cone.coneSum2 S n (y ∘ Fin.rev) (fun ω => binomialMatrix (u : ZMod (p ^ n)) (Z ω)) := by
        conv_lhs => rw [show Z = fun ω => T₂ *ᵥ binomialMatrix (u : ZMod (p ^ n)) (Z ω) from
          funext fun ω => by simp only [binomialMatrix, Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]]
        exact cone_invariant_upper_triangular S (a := y ∘ Fin.rev) (fun i => hy _) (rev_increasing_of_dominated hfy) hTUnit hTwoMLeT hMatrixAux
      have hRevRev : (y ∘ Fin.rev) ∘ Fin.rev = y := funext fun i => by simp
      rw [e1, cone_sum_rev_eq S (a := y ∘ Fin.rev) (fun i => hy _) hMatrixAux, hRevRev]
      rfl
    · show ZeroEstimates.Cone.coneSum2 S n a (fun ω => binomialMatrix (u : ZMod (p ^ n)) (Z ω)) = _
      rw [cone_sum_rev_eq S ha hMatrixAux]
      rfl
  · obtain ⟨T₂, h1, hTUnit, hTwoMLeT⟩ := one_eq_triangular_mul_pascal r (v : ZMod (p ^ n))
    refine ⟨pascalShiftMatrix r (v : ZMod (p ^ n)), by rw [det_binomial_matrix]; exact isUnit_one, rfl, ?_⟩
    show ZeroEstimates.Cone.coneSum2 S n (a ∘ Fin.rev) Z = _
    conv_lhs => rw [show Z = fun ω => T₂ *ᵥ (pascalShiftMatrix r (v : ZMod (p ^ n)) *ᵥ Z ω) from
      funext fun ω => by rw [Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]]
    exact cone_invariant_upper_triangular S (a := a ∘ Fin.rev) (fun i => ha _) (rev_increasing_of_dominated hTableCondition) hTUnit hTwoMLeT (nondegenerate_binomialMatrix_map hDataZ _)
  · have hCastNe : ((u : ℤ) : ZMod p) ≠ (v : ZMod p) := fun h => huv (by simp only [IntegralProjectivePoint.weightLevelSet, h])
    obtain ⟨C, T₁, T₂, hC, h1, h2, hFirst, hSecond, hTUnit, hTwoMLeT⟩ :=
      pascalShiftMatrix_triangular_factor r (u : ZMod (p ^ n)) (v : ZMod (p ^ n)) (is_unit_sub_of_ne_mod_prime hCastNe)
    have hCZNondegenerate : Uniform2 fun ω => C *ᵥ Z ω := nondegenerate_mul_vec_of_is_unit_det hDataZ hC
    refine ⟨C, hC, ?_, ?_⟩
    · show ZeroEstimates.Cone.coneSum2 S n y (fun ω => binomialMatrix (v : ZMod (p ^ n)) (Z ω)) = _
      simp only [binomialMatrix, h1, ← Matrix.mulVec_mulVec]
      exact cone_invariant_lower_triangular S hy hfy hFirst hSecond hCZNondegenerate
    · show ZeroEstimates.Cone.coneSum2 S n a (fun ω => binomialMatrix (u : ZMod (p ^ n)) (Z ω)) = _
      rw [cone_sum_rev_eq S ha (nondegenerate_binomialMatrix_map hDataZ _)]
      have e : (fun ω => binomialMatrix (u : ZMod (p ^ n)) (Z ω) ∘ Fin.rev) = fun ω => T₂ *ᵥ (C *ᵥ Z ω) := by
        funext ω
        rw [Matrix.mulVec_mulVec, ← h2]
        rfl
      rw [e]
      exact cone_invariant_upper_triangular S (a := a ∘ Fin.rev) (fun i => ha _) (rev_increasing_of_dominated hTableCondition) hTUnit hTwoMLeT hCZNondegenerate

theorem finiteShellPoint_congr_mod_p {a : ProfileFamily r} (ha : IsDecreasingTable n a) (hia : isInterlaced p a) (hDataZ : Uniform2 Z) {v v' : ℤ}
    (hWitness : (v : ZMod p) = v') : finiteShellPoint S n a Z v = finiteShellPoint S n a Z v' := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub v v' p).1 hWitness
  have hQ := pascalShiftMatrix_induction_transvection r (fun M => M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧
      ∀ G : SampleDomain → Fin (r + 1) → ZMod (p ^ n), Uniform2 G →
        ZeroEstimates.Cone.coneSum2 S n a (fun ω => pPowerScaleMod M *ᵥ G ω) = ZeroEstimates.Cone.coneSum2 S n a G)
    ⟨Matrix.blockTriangular_one, fun j => Matrix.one_apply_eq j,
      fun G _ => by simp only [p_power_scale_mod_one, Matrix.one_mulVec]⟩
    (fun M i y hM => transformed_filtration_eq S ha hia M i y hM) (k : ZMod (p ^ n))
  have h := hQ.2.2 _ (nondegenerate_binomialMatrix_map hDataZ (v : ZMod (p ^ n)))
  rw [p_power_scale_mod_binomial] at h
  have hx : (p : ZMod (p ^ n)) * k + v = v' := by
    have : (v' : ℤ) = p * k + v := by linarith
    rw [this]
    push_cast
    ring
  unfold finiteShellPoint
  rw [← h]
  congr 1
  funext ω
  simp only [binomialMatrix, Matrix.mulVec_mulVec, pascalShiftMatrix_mul, hx]

theorem nodeShellPoint_of_constant_rows {a : ProfileFamily r} (ha : IsDecreasingTable n a) (hc : ∀ i, a i = a 0) (hDataZ : Uniform2 Z) (v : IntegralProjectivePoint) :
    nodeShellPoint S n a Z v = ZeroEstimates.Cone.coneSum2 S n a Z := by
  cases v with
  | none =>
    show ZeroEstimates.Cone.coneSum2 S n (a ∘ Fin.rev) Z = _
    congr 1
    funext i
    simp only [Function.comp_apply]
    rw [hc (Fin.rev i), hc i]
  | some v =>
    show ZeroEstimates.Cone.coneSum2 S n a (fun ω => pascalShiftMatrix r (v : ZMod (p ^ n)) *ᵥ Z ω) = _
    exact cone_invariant_upper_triangular S ha (fun i j μ _ => by rw [hc i.castSucc, hc i.succ]) (pascalShiftMatrix_upper_unitriangular r _).1
      (fun i => by rw [(pascalShiftMatrix_upper_unitriangular r _).2 i]; exact isUnit_one) hDataZ

theorem gram_nodeShellPoint_distinct {y a : ProfileFamily r} (hy : IsDecreasingTable n y) (ha : IsDecreasingTable n a) (hfy : isModuliDominated p y)
    (hTableCondition : isModuliDominated p a) (hDataZ : Uniform2 Z) {u v : IntegralProjectivePoint} (huv : IntegralProjectivePoint.weightLevelSet p u ≠ IntegralProjectivePoint.weightLevelSet p v) :
    pairing2 (nodeShellPoint S n y Z v) (nodeShellPoint S n a Z u) = tableGramRev p n y a := by
  obtain ⟨C, hC, h1, h2⟩ := exists_common_basis_change S hy ha hfy hTableCondition hDataZ huv
  rw [h1, h2]
  exact ZeroEstimates.Cone.gram_cone_sum_eq_block_sum S (B := a ∘ Fin.rev) hy (fun i => ha _) (nondegenerate_mul_vec_of_is_unit_det hDataZ hC)

theorem add_nodeShellPoint_distinct {y a : ProfileFamily r} (hy : IsDecreasingTable n y) (ha : IsDecreasingTable n a) (hfy : isModuliDominated p y)
    (hTableCondition : isModuliDominated p a) (hDataZ : Uniform2 Z) {u v : IntegralProjectivePoint} (huv : IntegralProjectivePoint.weightLevelSet p u ≠ IntegralProjectivePoint.weightLevelSet p v) :
    ∃ C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), IsUnit C.det ∧
      nodeShellPoint S n y Z v ⊞₂ nodeShellPoint S n a Z u = ZeroEstimates.Cone.coneSum2 S n (y + a ∘ Fin.rev) fun ω => C *ᵥ Z ω := by
  obtain ⟨C, hC, h1, h2⟩ := exists_common_basis_change S hy ha hfy hTableCondition hDataZ huv
  refine ⟨C, hC, ?_⟩
  rw [h1, h2]
  exact (ZeroEstimates.Cone.cone_add_eq_join S (B := a ∘ Fin.rev) hy (fun i => ha _) (nondegenerate_mul_vec_of_is_unit_det hDataZ hC)).symm

theorem finiteShellPoint_eq_zero_of_increasing {y : ProfileFamily r} (hy : IsDecreasingTable n y) (hReduced8 : isRowIncreasing p y) (hDataZ : Uniform2 Z) (s : ℤ) :
    finiteShellPoint S n y Z s = finiteShellPoint S n y Z 0 := by
  unfold finiteShellPoint
  have h0 : (fun ω => binomialMatrix ((0 : ℤ) : ZMod (p ^ n)) (Z ω)) = Z := by
    funext ω
    simp [binomialMatrix, pascalShiftMatrix_zero]
  rw [h0]
  exact cone_invariant_upper_triangular S hy hReduced8 (pascalShiftMatrix_upper_unitriangular r _).1 (fun i => by rw [(pascalShiftMatrix_upper_unitriangular r _).2 i]; exact isUnit_one) hDataZ

theorem gram_nodeShellPoint_same {y a : ProfileFamily r} (hy : IsDecreasingTable n y) (ha : IsDecreasingTable n a) (hDataZ : Uniform2 Z) (v : IntegralProjectivePoint) :
    pairing2 (nodeShellPoint S n y Z v) (nodeShellPoint S n a Z v) = tableGram p n y a := by
  cases v with
  | none =>
    show pairing2 (ZeroEstimates.Cone.coneSum2 S n (y ∘ Fin.rev) Z) (ZeroEstimates.Cone.coneSum2 S n (a ∘ Fin.rev) Z) = _
    rw [ZeroEstimates.Cone.gram_cone_sum_eq_block_sum S (A := y ∘ Fin.rev) (B := a ∘ Fin.rev) (fun i => hy _) (fun i => ha _) hDataZ]
    exact Equiv.sum_comp Fin.revPerm fun i => ZeroEstimates.Cone.blockMinGram p n (y i) (a i)
  | some v => exact ZeroEstimates.Cone.gram_cone_sum_eq_block_sum S hy ha (nondegenerate_binomialMatrix_map hDataZ _)

theorem nodeShellPoint_add {a b : ProfileFamily r} (ha : IsDecreasingTable n a) (hb : IsDecreasingTable n b) (hDataZ : Uniform2 Z) (v : IntegralProjectivePoint) :
    nodeShellPoint S n (a + b) Z v = nodeShellPoint S n a Z v ⊞₂ nodeShellPoint S n b Z v := by
  cases v with
  | none => exact ZeroEstimates.Cone.cone_add_eq_join S (A := a ∘ Fin.rev) (B := b ∘ Fin.rev) (fun i => ha _) (fun i => hb _) hDataZ
  | some v => exact ZeroEstimates.Cone.cone_add_eq_join S ha hb (nondegenerate_binomialMatrix_map hDataZ _)

theorem windowTerm_smul {a : ProfileFamily r} (ha : IsDecreasingTable n a) (t : ℝ≥0) (hDataZ : Uniform2 Z) (v : IntegralProjectivePoint) :
    nodeShellPoint S n (t • a) Z v = t • nodeShellPoint S n a Z v := by
  cases v with
  | none => exact ZeroEstimates.Cone.cone_sum_smul S (A := a ∘ Fin.rev) (fun i => ha _) t hDataZ
  | some v => exact ZeroEstimates.Cone.cone_sum_smul S ha t (nondegenerate_binomialMatrix_map hDataZ _)

theorem nodeShellPoint_fixedByStabilizer {a : ProfileFamily r} (ha : IsDecreasingTable n a) (hDataZ : Uniform2 Z) (v : IntegralProjectivePoint) : Invariant2 Z (nodeShellPoint S n a Z v) := by
  cases v with
  | none => exact ZeroEstimates.Cone.cone_sum_fixed_by_stabilizer S (A := a ∘ Fin.rev) (fun i => ha _) hDataZ
  | some v =>
    exact (ZeroEstimates.Cone.cone_sum_fixed_by_stabilizer S ha (nondegenerate_binomialMatrix_map hDataZ (v : ZMod (p ^ n)))).mono
      (EquivariantIndependence.determined_comp (binomialMatrix (v : ZMod (p ^ n))) Z)

theorem nodeShellPoint_inFixedPolar {a : ProfileFamily r} (ha : IsDecreasingTable n a) (hDataZ : Uniform2 Z) (v : IntegralProjectivePoint) : InFixedPolar (nodeShellPoint S n a Z v) := by
  cases v with
  | none => exact (ZeroEstimates.Cone.cone_sum_equivariant_polar S (A := a ∘ Fin.rev) fun i => ha _).outputNode Z hDataZ
  | some v => exact (ZeroEstimates.Cone.cone_sum_equivariant_polar S ha).outputNode _ (nondegenerate_binomialMatrix_map hDataZ _)

theorem gram_nodeShellPoint_nonneg {a : ProfileFamily r} (ha : IsDecreasingTable n a) (hDataZ : Uniform2 Z) (v : IntegralProjectivePoint) {u : W.M.F} (hu : FixedByFiniteCoordStabilizer u) :
    0 ≤ pairing2 (nodeShellPoint S n a Z v) u := by
  cases v with
  | none => exact cone_sum_gram_fixed_nonneg S (A := a ∘ Fin.rev) (fun i => ha _) hDataZ hu
  | some v => exact cone_sum_gram_fixed_nonneg S ha (nondegenerate_binomialMatrix_map hDataZ _) hu

theorem gram_nodeShellPoint_neg_ge_mass {a : ProfileFamily r} (ha : IsDecreasingTable n a) (hDataZ : Uniform2 Z) (v : IntegralProjectivePoint) (B : SignedDigitExpansion) :
    -hCellDim p n a ≤ pairing2 (nodeShellPoint S n a Z v) (B.neg2 W) := by
  cases v with
  | none =>
    have h := ZeroEstimates.Cone.neg_mass_sum_le_gram_cone S (A := a ∘ Fin.rev) (fun i => ha _) hDataZ B
    have hm : ∑ α, ZeroEstimates.Cone.mass2 p n ((a ∘ Fin.rev) α) = hCellDim p n a :=
      Equiv.sum_comp Fin.revPerm fun i => ZeroEstimates.Cone.mass2 p n (a i)
    rw [hm] at h
    exact h
  | some v => exact ZeroEstimates.Cone.neg_mass_sum_le_gram_cone S ha (nondegenerate_binomialMatrix_map hDataZ _) B

theorem renaming_smul_finiteShellPoint {a : ProfileFamily r} (ha : IsDecreasingTable n a) (hDataZ : Uniform2 Z) {g : RenamingGroup} {v : ℤ}
    (hg : rename2 g Z = fun ω => binomialMatrix (v : ZMod (p ^ n)) (Z ω)) (s : ℤ) :
    g • finiteShellPoint S n a Z s = finiteShellPoint S n a Z (s + v) := by
  unfold finiteShellPoint
  rw [(ZeroEstimates.Cone.cone_sum_equivariant_polar S ha).eqv g _ (nondegenerate_binomialMatrix_map hDataZ _)]
  congr 1
  funext ω
  show binomialMatrix (s : ZMod (p ^ n)) (rename2 g Z ω) = _
  simp only [hg, binomialMatrix, Matrix.mulVec_mulVec, pascalShiftMatrix_mul, Int.cast_add]

end ZetaTheory.ProjectiveLineShells
