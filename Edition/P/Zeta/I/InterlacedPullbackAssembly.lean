/- Reading edition
Combines window conventions, interlacing, admissibility predicates and a coprime
polynomial pair to deduce a weighted pairing estimate. The exact conclusion depends on
several predicates not defined in the excerpt.
-/

module
public import P.Zeta.E.ExistenceOfPulledBackFiltration
public import P.Zeta.S.ShellPackageLowerBounds
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.ZeroEstimates.P.ProfileSuperpositionAndGramFormulas
public import P.Auxiliary.M.MetricConeGramBasics

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.WeightedSupport2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} {r n : ℕ}
variable (S : Scheme2 D) {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} {σ : ProfileFamily r}

theorem interlaced_pullback_pairing_bound (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hDataZ : Uniform2 Z) (hσ : IsDecreasingTable n σ)
    (hScaledAdmissible : isInterlaced p σ) (f g : (ZMod p)[X]) (hfg : IsCoprime f g) (hδ : 1 ≤ pairDegree f g)
    (N : Finset (OnePoint (ZMod p))) (e : OnePoint (ZMod p) → ℕ)
    (he : ∀ v ∈ N, e v ≠ 0 → projectiveMapOverClosure f g (embed2 p v) = embed2 p v ∧ e v ≤ ramificationOrder f g (embed2 p v))
    (y y₀ : OnePoint (ZMod p) → ProfileFamily r) (hy : ∀ v, IsDecreasingTable n (y v)) (hy0 : ∀ v, e v = 0 → y v = 0)
    (hy₀ : ∀ v, IsDecreasingTable n (y₀ v)) (hAllValid : ∀ v, isModuliDominated p (y₀ v))
    (hEval13 : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ admissibleWindow p, (∃ i' l', σ i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + ((e v : ℝ) * μ).toNNReal)
    (ℓ baseNode : OnePoint (ZMod p) → IntegralProjectivePoint) (hℓ : ∀ v, (ℓ v).weightLevelSet p = v) (hBaseNodeLevel : ∀ v, (baseNode v).weightLevelSet p = v)
    (hNoneValid : ∀ v, ℓ v = none → isModuliDominated p (y v)) (u : OnePoint (ZMod p) → W.M.F) (hu : ∀ v, FixedByFiniteCoordStabilizer (u v))
    (s t : IntegralProjectivePoint) (ht : embed2 (K := PrimeFieldClosure p) p (t.weightLevelSet p) = projectiveMapOverClosure f g (embed2 p (s.weightLevelSet p))) :
    ∑ v ∈ N, (tableGram p n (y v) σ + tableGramRev p n (y₀ v) σ) - pairDegree f g * rhoWeightedEnergy p n σ ≤
      pairing2 (fibreInterp p N (fun v => nodeShellPoint S n (y v) Z (ℓ v) ⊞₂ nodeShellPoint S n (y₀ v) Z (baseNode v) ⊞₂ u v) (s.weightLevelSet p))
        (nodeShellPoint S n σ Z t) := by
  classical
  set z : OnePoint (ZMod p) → W.M.F :=
    fun v => nodeShellPoint S n (y v) Z (ℓ v) ⊞₂ nodeShellPoint S n (y₀ v) Z (baseNode v) ⊞₂ u v with hz
  set L : ℝ := ∑ v ∈ N, (tableGram p n (y v) σ + tableGramRev p n (y₀ v) σ) - (pairDegree f g : ℝ) * rhoWeightedEnergy p n σ with hL
  set hh : W.M.F := fibreInterp p N z (s.weightLevelSet p) with hHeightBound3
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set E : ℝ := ∑ v ∈ N, ((e v : ℝ) + 1) with hE
  have hENonneg : 0 ≤ E := Finset.sum_nonneg fun v _ => by positivity
  have hPairDegNonneg : (0 : ℝ) ≤ (pairDegree f g : ℝ) := by positivity
  have hK : 0 < E + (pairDegree f g : ℝ) + norm2 hh + 1 := by
    have := normOf_nonneg hh; linarith
  set δ : ℝ := ε / (E + (pairDegree f g : ℝ) + norm2 hh + 1) with hDeltaDef
  have hDeltaPos : 0 < δ := div_pos hε hK
  have hDeltaEq : (E + (pairDegree f g : ℝ) + norm2 hh + 1) * δ = ε := by
    rw [hDeltaDef]; field_simp
  set y' : OnePoint (ZMod p) → ProfileFamily r := fun v => ((e v : ℝ≥0)⁻¹) • y v with hy'
  have hYPrimeProp : ∀ v, IsDecreasingTable n (y' v) := fun v i => ZeroEstimates.Independence5.isDecreasingProfile_smul3 (hy v i) _
  have hyy' : ∀ v, (e v : ℝ≥0) • y' v = y v := by
    intro v
    show (e v : ℝ≥0) • ((e v : ℝ≥0)⁻¹ • y v) = y v
    by_cases h0 : e v = 0
    · rw [hy0 v h0, h0]; simp
    · rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast h0), one_smul]
  have hCoeffProp : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ admissibleWindow p, (∃ i' l', σ i' l' μ ≠ 0) →
      y' v i.castSucc l μ ≤ y' v i.succ l μ + μ.toNNReal := by
    intro v i l μ hμ hSigmaNe
    simp only [hy', Pi.smul_apply, smul_eq_mul]
    by_cases h0 : e v = 0
    · simp [h0]
    · have h := hEval13 v i l μ hμ hSigmaNe
      have hm : ((e v : ℝ) * μ).toNNReal = (e v : ℝ≥0) * μ.toNNReal := by
        rw [Real.toNNReal_mul (Nat.cast_nonneg _)]; simp
      rw [hm] at h
      calc (e v : ℝ≥0)⁻¹ * y v i.castSucc l μ
          ≤ (e v : ℝ≥0)⁻¹ * (y v i.succ l μ + (e v : ℝ≥0) * μ.toNNReal) := by gcongr
        _ = (e v : ℝ≥0)⁻¹ * y v i.succ l μ + μ.toNNReal := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast h0), one_mul]
  have hNonePoints : ∀ v, ℓ v = none → isModuliDominated p (y' v) := by
    intro v hWitness i j μ hμ
    simp only [hy', Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hNoneValid v hWitness i j μ hμ) zero_le
  have hgr : ∀ v, tableGram p n (y v) σ = (e v : ℝ) * tableGram p n (y' v) σ := by
    intro v
    rw [← gram_nodeShellPoint_same S (hy v) hσ hDataZ (some 0), ← hyy' v, windowTerm_smul S (hYPrimeProp v) _ hDataZ, inner_smul_left2,
      gram_nodeShellPoint_same S (hYPrimeProp v) hσ hDataZ]
    simp
  let combinedPoints : OnePoint (ZMod p) ⊕ OnePoint (ZMod p) → ProfileFamily r := Sum.elim y' y₀
  have hCombined : ∀ j, IsDecreasingTable n (combinedPoints j) := by
    rintro (v | v)
    · exact hYPrimeProp v
    · exact hy₀ v
  obtain ⟨c⟩ := exists_shellApproxPackage S hW hn hDataZ hσ hScaledAdmissible combinedPoints hCombined hDeltaPos
  obtain ⟨η, hEtaPos, hEtaBound6, hEtaSpec, hDepthLower2, hEtaAux4, -⟩ := exists_finite_degree_projective_pullback f g hfg hδ c.hasFiniteDegree
  have hinj : Function.Injective (embed2 (K := PrimeFieldClosure p) p) := (embed2 (K := PrimeFieldClosure p) p).injective
  have hcon : ∀ v ∈ N, tableGram p n (y v) σ - (e v : ℝ) * δ ≤
      ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (nodeShellPoint S n (y v) Z (ℓ v)) η := by
    intro v hWitness
    by_cases h0 : e v = 0
    · have hValueZero : nodeShellPoint S n (y v) Z (ℓ v) = 0 := by
        rw [← hyy' v, windowTerm_smul S (hYPrimeProp v) _ hDataZ, h0, Nat.cast_zero, MetricCone.zero_smul2]
      rw [hValueZero, ProjectiveFiltration.local_pairing_zero_left, hgr v, h0]; simp
    · obtain ⟨hfix, hle⟩ := he v hWitness h0
      have hEmbeddedValuePos : 0 < ramificationOrder f g (embed2 (K := PrimeFieldClosure p) p v) := lt_of_lt_of_le (Nat.pos_of_ne_zero h0) hle
      have h1 := c.con (Sum.inl v) (hCoeffProp v) (ℓ v) (hNonePoints v)
      simp only [combinedPoints, Sum.elim_inl] at h1
      rw [hℓ v] at h1
      have hEmbeddedValue := hDepthLower2 (embed2 (K := PrimeFieldClosure p) p v) (nodeShellPoint S n (y' v) Z (ℓ v))
      rw [hfix] at hEmbeddedValue
      set R : ℕ := ramificationOrder f g (embed2 (K := PrimeFieldClosure p) p v) with hRDef
      set a : ℝ≥0 := (e v : ℝ≥0) / (R : ℝ≥0) with ha
      have hRNeZero : (R : ℝ≥0) ≠ 0 := by exact_mod_cast hEmbeddedValuePos.ne'
      have haLeOne : a ≤ 1 := by
        rw [ha]; exact div_le_one_of_le₀ (by exact_mod_cast hle) zero_le
      have haMulR : a * (R : ℝ≥0) = (e v : ℝ≥0) := by rw [ha, div_mul_cancel₀ _ hRNeZero]
      have haRReal : (a : ℝ) * (R : ℝ) = (e v : ℝ) := by exact_mod_cast haMulR
      have hPairingZero := ProjectiveFiltration.local_pairing_concave (ξ := η) (s := embed2 (K := PrimeFieldClosure p) p v) 0
        ((R : ℝ≥0) • nodeShellPoint S n (y' v) Z (ℓ v)) (a : ℝ) ⟨a.2, by exact_mod_cast haLeOne⟩
      beta_reduce at hPairingZero
      rw [MetricCone2.geodesic_zero_left _ haLeOne, smul_smul, haMulR, ProjectiveFiltration.local_pairing_zero_left,
        ← windowTerm_smul S (hYPrimeProp v) (e v : ℝ≥0) hDataZ, hyy' v] at hPairingZero
      have h7 : (a : ℝ) * ((R : ℝ) * (tableGram p n (y' v) σ - δ)) ≤
          (a : ℝ) * ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) ((R : ℝ≥0) • nodeShellPoint S n (y' v) Z (ℓ v)) η :=
        mul_le_mul_of_nonneg_left
          (le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) hEmbeddedValue) a.2
      have hScaledProduct : (a : ℝ) * ((R : ℝ) * (tableGram p n (y' v) σ - δ)) =
          (e v : ℝ) * tableGram p n (y' v) σ - (e v : ℝ) * δ := by
        rw [← mul_assoc, haRReal]; ring
      rw [hgr v]
      linarith
  have hLocalLower : ∀ v ∈ N, tableGram p n (y v) σ + tableGramRev p n (y₀ v) σ - ((e v : ℝ) + 1) * δ ≤
      ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (z v) η := by
    intro v hWitness
    have h1 := hcon v hWitness
    have h2 := c.gen (Sum.inr v) (hAllValid v) (baseNode v)
    have h3 := c.pos (u v) (hu v)
    simp only [combinedPoints, Sum.elim_inr] at h2
    rw [← hEtaAux4] at h2 h3
    have h4 := ProjectiveFiltration.local_pairing_add_limit_le (ξ := η) (s := embed2 (K := PrimeFieldClosure p) p v) (z := nodeShellPoint S n (y v) Z (ℓ v))
      (z' := nodeShellPoint S n (y₀ v) Z (baseNode v))
    have h5 := ProjectiveFiltration.local_pairing_add_limit_le (ξ := η) (s := embed2 (K := PrimeFieldClosure p) p v)
      (z := nodeShellPoint S n (y v) Z (ℓ v) ⊞₂ nodeShellPoint S n (y₀ v) Z (baseNode v)) (z' := u v)
    simp only [hz]
    linarith
  set N' : Finset (OnePoint (PrimeFieldClosure p)) := N.map (embed2 (K := PrimeFieldClosure p) p) with hN'
  set z' : OnePoint (PrimeFieldClosure p) → W.M.F := fun w => z (Function.invFun (embed2 (K := PrimeFieldClosure p) p) w) with hz'
  have hZOnEmbedding : ∀ v, z' (embed2 (K := PrimeFieldClosure p) p v) = z v := fun v => by
    simp only [hz']
    rw [Function.leftInverse_invFun hinj v]
  have hScoreLower : L - E * δ - (pairDegree f g : ℝ) * δ ≤ ProjectiveFiltration.filtrationScore N' z' η := by
    have hsum : ∑ v ∈ N, (tableGram p n (y v) σ + tableGramRev p n (y₀ v) σ - ((e v : ℝ) + 1) * δ) ≤
        ∑ v ∈ N, ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (z v) η := Finset.sum_le_sum hLocalLower
    have hScoreSum : ProjectiveFiltration.filtrationScore N' z' η = ∑ v ∈ N, ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (z v) η - η.degree4 := by
      simp only [ProjectiveFiltration.filtrationScore, hN', Finset.sum_map, hZOnEmbedding]
    have hErrorSum : ∑ v ∈ N, ((e v : ℝ) + 1) * δ = E * δ := by rw [hE, Finset.sum_mul]
    rw [Finset.sum_sub_distrib, hErrorSum] at hsum
    have hDegreeUpper : η.degree4 ≤ (pairDegree f g : ℝ) * (rhoWeightedEnergy p n σ + δ) :=
      le_trans hEtaSpec (mul_le_mul_of_nonneg_left c.degree_le2 hPairDegNonneg)
    rw [mul_add] at hDegreeUpper
    rw [hScoreSum, hL]
    linarith
  have hle := (projective_limit_condition p N' z').le η hEtaPos
  have hFiberComparison := ProjectiveFiltration.gram_le_gram_genericFiber (ξ := η) (η := projectiveLimit p N' z') (s := embed2 (K := PrimeFieldClosure p) p (s.weightLevelSet p))
  have hCf : (projectiveLimit p N' z').eval2 (embed2 (K := PrimeFieldClosure p) p (s.weightLevelSet p)) = hh := by
    rw [generic_fiber_projective_limit]; rfl
  have hGenericFiberEq : η.eval2 (embed2 (K := PrimeFieldClosure p) p (s.weightLevelSet p)) = c.η.eval2 (embed2 (K := PrimeFieldClosure p) p (t.weightLevelSet p)) := by
    rw [hEtaBound6, ← ht]
  rw [hCf, hGenericFiberEq] at hFiberComparison
  have hFiberApprox := c.hGenericFiberApprox t
  have hlip := abs_inner_sub_le_norm_mul_dist hh (c.η.eval2 (embed2 (K := PrimeFieldClosure p) p (t.weightLevelSet p))) (nodeShellPoint S n σ Z t)
  rw [inner_comm hh, inner_comm hh] at hlip
  have hLipUpper := (abs_le.1 hlip).2
  have hm : norm2 hh * dist (c.η.eval2 (embed2 (K := PrimeFieldClosure p) p (t.weightLevelSet p))) (nodeShellPoint S n σ Z t) ≤ norm2 hh * δ :=
    mul_le_mul_of_nonneg_left hFiberApprox (normOf_nonneg _)
  rw [inner_comm]
  nlinarith [hDeltaEq]

end ZetaTheory.WeightedSupport2
