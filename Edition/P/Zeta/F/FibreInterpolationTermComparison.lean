/- Reading edition
Establishes a comparison involving the interpolated box sum and an individual transformed
term at the same residue under the window and profile hypotheses.
-/

module

public import P.Zeta.B.BinomialShellPointDefinitions
public import P.Zeta.S.ShellPackageLowerBounds
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.ZeroEstimates.P.PrimeWeightedApproximationFramework
public import P.ZeroEstimates.P.PlainLimitApproximationDefinitions
public import P.ZeroEstimates.R.ResidueConeCombinationLaws
public import P.ZeroEstimates.L.LayerDecompositionAndFlatSubconeAlgebra
public import P.ZeroEstimates.S.SingleCoordinateLayeredDigitSumProperties
public import P.Zeta.P.PascalShiftMatrixAlgebra
public import P.Zeta.A.AdjacentProfileTableInequalities
public import P.Zeta.T.TransformedTablePairingIdentity
public import P.Zeta.B.BinomialConeFlatSubcones
public import P.Zeta.N.NondegenerateFamilyProjection
public import P.Zeta.D.DecreasingTablesAndConeTransport

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.GridApproximation.FibreInterpolationEstimates

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W}

open Classical in
theorem fibre_interp_term_comparison (S : Scheme2 D) (hW : ZeroEstimates.StandardWindowConventions) {n r : ℕ} (hn : 1 ≤ n) (hp : 3 < p) (hrp : r < p)
    {𝔅 : Type} [Fintype 𝔅] [DecidableEq 𝔅] {Z : SampleDomain → 𝔅 → Fin (r + 1) → ZMod (p ^ n)} (hDataZ : Uniform2 Z) {a : ℝ≥0}
    (ha : 0 < a) (b c : 𝔅 → ℕ → ℝ → ℝ≥0) (hb : ∀ β, ZeroEstimates.IsDecreasingProfile n (b β)) (hc : ∀ β, ZeroEstimates.IsDecreasingProfile n (c β))
    (hb01 : ∀ β j μ, b β j μ = 0 ∨ b β j μ = 1)
    (hbs : ∀ β j μ, b β j μ ≠ 0 → μ ∈ admissibleWindow p ∧ (a : ℝ) ≤ μ ∧ μ ≤ 1.4 * a)
    (hcb : ∀ β j μ, b β j μ + c β (j + 1) μ ≤ c β j μ) (K combinedKernel : 𝔅 → ProfileFamily r)
    (hK : ∀ β i j μ, K β i j μ = ((r - (i : ℕ) : ℕ) : ℝ≥0) * b β j μ + c β j μ)
    (hWeightDef2 : ∀ β i j μ, combinedKernel β i j μ = c β j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * rho2 r i).toNNReal * b β j μ)
    (ν : OnePoint (ZMod p) → ℤ) (hNuOne2 : ν (OnePoint.some 1) = 1) (hNuTwo : ν (OnePoint.some 2) = 2)
    (hNuThree2 : ν (OnePoint.some 3) = 3) (s : ℤ) (β : 𝔅) :
    norm2 (finiteShellPoint S n ((3 * a) • combinedKernel β) (fun ω => Z ω β) s) ^ 2 ≤ pairing2 (fibreInterp p {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3}
            (fun v => coneSum Finset.univ fun β => finiteShellPoint S n (a • K β) (fun ω => Z ω β) (ν v)) (OnePoint.some (s : ZMod p))) (finiteShellPoint S n ((3 * a) • combinedKernel β) (fun ω => Z ω β) s) := by
  classical
  have hKFun : K = fun β => linearStageWeights r (b β) (c β) :=
    funext fun β => funext fun i => funext fun j => funext fun μ => hK β i j μ
  have hFamilyDef : combinedKernel = fun β => tiltedStageWeights r a (b β) (c β) :=
    funext fun β => funext fun i => funext fun j => funext fun μ => hWeightDef2 β i j μ
  subst hKFun hFamilyDef
  obtain ⟨N, hN⟩ : ∃ N : Finset (OnePoint (ZMod p)), N = {OnePoint.some 1, OnePoint.some 2, OnePoint.some 3} :=
    ⟨_, rfl⟩
  rw [← hN]
  have hScaledAll : ∀ β', IsDecreasingTable n (a • linearStageWeights r (b β') (c β')) := fun β' =>
    ZetaTheory.GridApproximation.TableConeTransport.scaled_linear_table_decreasing a (hb β') (hc β')
  have hσ : IsDecreasingTable n ((3 * a) • tiltedStageWeights r a (b β) (c β)) :=
    ZetaTheory.GridApproximation.TableConeTransport.scaled_transformed_table_decreasing ha (hb β) (hc β) (hb01 β) fun j μ h => (hbs β j μ h).2
  have hInterlaced : isInterlaced p ((3 * a) • tiltedStageWeights r a (b β) (c β)) :=
    BinomialConeFamilies.transformed_table_dominated_interlaces r ha (hb β) (hb01 β) (fun j μ h => (hbs β j μ h).2) (hcb β)
  have hZUniform : Uniform2 fun ω => Z ω β := BinomialConeFamilies.nondegenerate_coord12 hDataZ β
  have hlift : ∀ v : OnePoint (ZMod p), ∃ w : IntegralProjectivePoint, w.weightLevelSet p = v := by
    intro v
    induction v using OnePoint.rec with
    | infty => exact ⟨none, rfl⟩
    | coe k => exact ⟨some ((k.val : ℕ) : ℤ), by simp only [IntegralProjectivePoint.weightLevelSet, Int.cast_natCast, ZMod.natCast_zmod_val]⟩
  choose lift hlift using hlift
  obtain ⟨ℓ, hEllDef⟩ : ∃ ℓ : OnePoint (ZMod p) → IntegralProjectivePoint, ℓ = fun v => if v ∈ N then some (ν v) else lift v :=
    ⟨_, rfl⟩
  obtain ⟨y, hyDef⟩ : ∃ y : OnePoint (ZMod p) → ProfileFamily r,
      y = fun v => if v ∈ N then a • linearStageWeights r (b β) (c β) else 0 := ⟨_, rfl⟩
  obtain ⟨u, huDef⟩ : ∃ u : OnePoint (ZMod p) → W.M.F, u = fun v => if v ∈ N then
      coneSum (Finset.univ.erase β) (fun β' => finiteShellPoint S n (a • linearStageWeights r (b β') (c β')) (fun ω => Z ω β') (ν v))
      else coneSum Finset.univ (fun β' => finiteShellPoint S n (a • linearStageWeights r (b β') (c β')) (fun ω => Z ω β') (ν v)) :=
    ⟨_, rfl⟩
  have hℓ : ∀ v, (ℓ v).weightLevelSet p = v := by
    intro v
    rw [hEllDef]
    dsimp only
    split_ifs with hWitness
    · rw [hN] at hWitness
      simp only [Finset.mem_insert, Finset.mem_singleton] at hWitness
      rcases hWitness with rfl | rfl | rfl
      · rw [hNuOne2]; simp [IntegralProjectivePoint.weightLevelSet]
      · rw [hNuTwo]; simp [IntegralProjectivePoint.weightLevelSet]
      · rw [hNuThree2]; simp [IntegralProjectivePoint.weightLevelSet]
    · exact hlift v
  have hy : ∀ v, IsDecreasingTable n (y v) := by
    intro v
    rw [hyDef]
    dsimp only
    split_ifs
    · exact hScaledAll β
    · exact BinomialConeFamilies.zero_is_decreasing_table n r
  have hyDominated : ∀ v, isModuliDominated p (y v) := by
    intro v
    rw [hyDef]
    dsimp only
    split_ifs
    · exact BinomialConeFamilies.scaled_linear_table_moduli_dominated r a (b β) (c β)
    · exact BinomialConeFamilies.zero_table_moduli_dominated r
  have hAdjacentLe : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ admissibleWindow p, (∃ i' l', ((3 * a) • tiltedStageWeights r a (b β) (c β)) i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + μ.toNNReal := by
    intro v i l μ _ _
    rw [hyDef]
    dsimp only
    split_ifs
    · exact BinomialConeFamilies.linear_table_adjacent_le_add_mu r a (hb01 β) (fun j μ h => (hbs β j μ h).2.1) i l μ
    · simp
  have hu : ∀ v, FixedByFiniteCoordStabilizer (u v) := by
    intro v
    rw [huDef]
    dsimp only
    split_ifs
    · exact BinomialConeFamilies.box_sum_fixed_by_finite_stabilizer S hDataZ _ hScaledAll _ _
    · exact BinomialConeFamilies.box_sum_fixed_by_finite_stabilizer S hDataZ _ hScaledAll _ _
  have key := ZetaTheory.ProjectiveLineShells.gram_fibreInterp_lower_bound S hW hn hZUniform hσ hInterlaced N y (fun _ => (0 : ProfileFamily r)) hy
    (fun _ => BinomialConeFamilies.zero_is_decreasing_table n r) (fun _ => BinomialConeFamilies.zero_table_moduli_dominated r) hAdjacentLe ℓ lift hℓ hlift
    (fun v _ => hyDominated v) u hu (some s)
  have hCombine : (fun v => nodeShellPoint S n (y v) (fun ω => Z ω β) (ℓ v) ⊞₂
      nodeShellPoint S n ((fun _ => (0 : ProfileFamily r)) v) (fun ω => Z ω β) (lift v) ⊞₂ u v) =
      fun v => coneSum Finset.univ fun β' => finiteShellPoint S n (a • linearStageWeights r (b β') (c β')) (fun ω => Z ω β') (ν v) := by
    funext v
    rw [hyDef, hEllDef, huDef]
    dsimp only
    rw [BinomialConeFamilies.zero_table_node_eq_zero S _ hZUniform, box_zero]
    split_ifs with hWitness
    · exact (BinomialConeFamilies.box_sum_eq_term_box_erase S hDataZ _ hScaledAll β (ν v)).symm
    · rw [BinomialConeFamilies.zero_table_node_eq_zero S _ hZUniform, zero_box]
  have hCastInj : ∀ x z : ℕ, x < p → z < p → x ≠ z → ((x : ℕ) : ZMod p) ≠ (z : ZMod p) := by
    intro x z hx hz hxz h
    rw [ZMod.natCast_eq_natCast_iff'] at h
    rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hz] at h
    exact hxz h
  have h3 : N.card = 3 := by
    rw [hN]
    refine Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩
    · intro h
      have := hCastInj 1 2 (by omega) (by omega) (by omega)
      simp only [Nat.cast_one, Nat.cast_ofNat] at this
      exact this (OnePoint.coe_injective h)
    · intro h
      have := hCastInj 1 3 (by omega) (by omega) (by omega)
      simp only [Nat.cast_one, Nat.cast_ofNat] at this
      exact this (OnePoint.coe_injective h)
    · intro h
      have := hCastInj 2 3 (by omega) (by omega) (by omega)
      simp only [Nat.cast_ofNat] at this
      exact this (OnePoint.coe_injective h)
  have hsum : ∑ v ∈ N, (tableGram p n (y v) ((3 * a) • tiltedStageWeights r a (b β) (c β)) +
      tableGramRev p n (0 : ProfileFamily r) ((3 * a) • tiltedStageWeights r a (b β) (c β))) =
      3 * tableGram p n (a • linearStageWeights r (b β) (c β)) ((3 * a) • tiltedStageWeights r a (b β) (c β)) := by
    have hcg : ∀ v ∈ N, tableGram p n (y v) ((3 * a) • tiltedStageWeights r a (b β) (c β)) +
        tableGramRev p n (0 : ProfileFamily r) ((3 * a) • tiltedStageWeights r a (b β) (c β)) =
        tableGram p n (a • linearStageWeights r (b β) (c β)) ((3 * a) • tiltedStageWeights r a (b β) (c β)) := by
      intro v hWitness
      rw [hyDef]
      dsimp only
      rw [if_pos hWitness, BinomialConeFamilies.reversed_pairing_zero_left, add_zero]
    rw [Finset.sum_congr rfl hcg, Finset.sum_const, h3, nsmul_eq_mul]
    norm_num
  have hL : norm2 (finiteShellPoint S n ((3 * a) • tiltedStageWeights r a (b β) (c β)) (fun ω => Z ω β) s) ^ 2 =
      ∑ v ∈ N, (tableGram p n (y v) ((3 * a) • tiltedStageWeights r a (b β) (c β)) +
        tableGramRev p n (0 : ProfileFamily r) ((3 * a) • tiltedStageWeights r a (b β) (c β))) -
        rhoWeightedEnergy p n ((3 * a) • tiltedStageWeights r a (b β) (c β)) := by
    rw [hsum, BinomialConeFamilies.three_mixed_sub_correction_eq_self ha (hb β) (hc β) (hb01 β) (hbs β)]
    rw [← ZetaTheory.ProjectiveLineShells.gram_nodeShellPoint_same S hσ hσ hZUniform (some s)]
    show _ = pairing2 (finiteShellPoint S n _ (fun ω => Z ω β) s) (finiteShellPoint S n _ (fun ω => Z ω β) s)
    unfold pairing2
    rw [dist_self]
    ring
  calc _ = _ := hL
    _ ≤ _ := key
    _ = _ := by rw [hCombine]; rfl

end ZetaTheory.GridApproximation.FibreInterpolationEstimates
