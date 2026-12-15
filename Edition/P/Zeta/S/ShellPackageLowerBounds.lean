/- Reading edition
Repackages approximate shell certificates, proves they exist for interlaced tables, and
derives lower bounds for pairings of fibre interpolations and for averaged pairings
against finite shells.
-/

module
public import P.Zeta.A.ApproximateShellCertificate
public import P.Zeta.F.FrobeniusConstantLiftsAndCertificates
public import P.Zeta.A.ApproxCertificateLowerBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} {r n : ℕ}

structure ShellApproxPackage (S : Scheme2 D) (n : ℕ) (σ : ProfileFamily r) (Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)) {J : Type}
    (y : J → ProfileFamily r) (δ : ℝ) where
  η : FrobeniusProjectiveFiltration p W.M
  hasFiniteDegree : η.HasFiniteDegree2
  hFixed46 : ∀ s : OnePoint (PrimeFieldClosure p), Invariant2 Z (η.eval2 s)
  hGenericFiberApprox : ∀ v : IntegralProjectivePoint, dist (η.eval2 (embed2 (K := PrimeFieldClosure p) p (v.weightLevelSet p))) (nodeShellPoint S n σ Z v) ≤ δ
  pos : ∀ u : W.M.F, FixedByFiniteCoordStabilizer u → 0 ≤ pairing2 (ProjectiveFiltration.constantLift _ u) η
  neg : ∀ B : SignedDigitExpansion, -hCellDim p n σ - δ ≤ pairing2 (ProjectiveFiltration.constantLift _ (B.neg2 W)) η
  degree_le2 : η.degree4 ≤ rhoWeightedEnergy p n σ + δ
  gen : ∀ j, isModuliDominated p (y j) → ∀ v : IntegralProjectivePoint, tableGramRev p n (y j) σ - δ ≤ pairing2 (ProjectiveFiltration.constantLift _ (nodeShellPoint S n (y j) Z v)) η
  con : ∀ j, (∀ (i : Fin r) (l : ℕ), ∀ μ ∈ admissibleWindow p, (∃ i' l', σ i' l' μ ≠ 0) →
      y j i.castSucc l μ ≤ y j i.succ l μ + μ.toNNReal) →
    ∀ v : IntegralProjectivePoint, (v = none → isModuliDominated p (y j)) →
      tableGram p n (y j) σ - δ ≤ ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p (v.weightLevelSet p)) (nodeShellPoint S n (y j) Z v) η

variable (S : Scheme2 D) {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} {σ : ProfileFamily r}

def ShellApproxPackage.ofApproximationData {J : Type} {y : J → ProfileFamily r} {δ : ℝ} (c : ApproxShellCertificate S n σ Z y δ) :
    ShellApproxPackage S n σ Z y δ :=
  ⟨c.η, c.hasFiniteDegree, c.hFixed46, c.hGenericFiberApprox, c.pos, c.neg, c.degree_le2, c.gen, c.con⟩

theorem exists_shellApproxPackage (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hDataZ : Uniform2 Z) (hσ : IsDecreasingTable n σ)
    (hScaledAdmissible : isInterlaced p σ) {J : Type} [Fintype J] (y : J → ProfileFamily r) (hy : ∀ j, IsDecreasingTable n (y j)) {δ : ℝ}
    (hδ : 0 < δ) : Nonempty (ShellApproxPackage S n σ Z y δ) := by
  exact (RenamingEquivariance.nonempty_approxShellCertificate S hW hn hDataZ hσ hScaledAdmissible y hy hδ).map (ShellApproxPackage.ofApproximationData S)

theorem gram_fibreInterp_lower_bound (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hDataZ : Uniform2 Z) (hσ : IsDecreasingTable n σ)
    (hScaledAdmissible : isInterlaced p σ) (N : Finset (OnePoint (ZMod p))) (y y₀ : OnePoint (ZMod p) → ProfileFamily r)
    (hy : ∀ v, IsDecreasingTable n (y v)) (hy₀ : ∀ v, IsDecreasingTable n (y₀ v)) (hAllValid : ∀ v, isModuliDominated p (y₀ v))
    (hEval13 : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ admissibleWindow p, (∃ i' l', σ i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + μ.toNNReal)
    (ℓ baseNode : OnePoint (ZMod p) → IntegralProjectivePoint) (hℓ : ∀ v, (ℓ v).weightLevelSet p = v) (hBaseNodeLevel : ∀ v, (baseNode v).weightLevelSet p = v)
    (hNoneValid : ∀ v, ℓ v = none → isModuliDominated p (y v)) (u : OnePoint (ZMod p) → W.M.F) (hu : ∀ v, FixedByFiniteCoordStabilizer (u v))
    (s : IntegralProjectivePoint) :
    ∑ v ∈ N, (tableGram p n (y v) σ + tableGramRev p n (y₀ v) σ) - rhoWeightedEnergy p n σ ≤
      pairing2 (fibreInterp p N (fun v => nodeShellPoint S n (y v) Z (ℓ v) ⊞₂ nodeShellPoint S n (y₀ v) Z (baseNode v) ⊞₂ u v) (s.weightLevelSet p))
        (nodeShellPoint S n σ Z s) := by
  classical
  set z : OnePoint (ZMod p) → W.M.F :=
    fun v => nodeShellPoint S n (y v) Z (ℓ v) ⊞₂ nodeShellPoint S n (y₀ v) Z (baseNode v) ⊞₂ u v with hz
  set L : ℝ := ∑ v ∈ N, (tableGram p n (y v) σ + tableGramRev p n (y₀ v) σ) - rhoWeightedEnergy p n σ with hL
  set hh : W.M.F := fibreInterp p N z (s.weightLevelSet p) with hHeightBound3
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hK : 0 < 2 * (N.card : ℝ) + 1 + norm2 hh := by
    have := normOf_nonneg hh; have := (Nat.cast_nonneg N.card : (0 : ℝ) ≤ N.card); linarith
  set δ : ℝ := ε / (2 * (N.card : ℝ) + 1 + norm2 hh) with hDeltaDef
  have hδ : 0 < δ := div_pos hε hK
  have hDeltaMulEqEps : (2 * (N.card : ℝ) + 1 + norm2 hh) * δ = ε := by
    rw [hDeltaDef]; field_simp
  let label2 : OnePoint (ZMod p) ⊕ OnePoint (ZMod p) → ProfileFamily r := Sum.elim y y₀
  have hCoordValid2 : ∀ j, IsDecreasingTable n (label2 j) := by
    rintro (v | v)
    · exact hy v
    · exact hy₀ v
  obtain ⟨c⟩ := exists_shellApproxPackage S hW hn hDataZ hσ hScaledAdmissible label2 hCoordValid2 hδ
  have hinj : Function.Injective (embed2 (K := PrimeFieldClosure p) p) := (embed2 (K := PrimeFieldClosure p) p).injective
  set N' : Finset (OnePoint (PrimeFieldClosure p)) := N.map (embed2 (K := PrimeFieldClosure p) p) with hN'
  set z' : OnePoint (PrimeFieldClosure p) → W.M.F := fun w => z (Function.invFun (embed2 (K := PrimeFieldClosure p) p) w) with hz'
  have hZOnEmbedding : ∀ v, z' (embed2 (K := PrimeFieldClosure p) p v) = z v := fun v => by
    simp only [hz']
    rw [Function.leftInverse_invFun hinj v]
  have hPointwiseLower : ∀ v ∈ N, tableGram p n (y v) σ + tableGramRev p n (y₀ v) σ - 2 * δ ≤
      ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (z v) c.η := by
    intro v _
    have h1 := c.con (Sum.inl v) (hEval13 v) (ℓ v) (hNoneValid v)
    have h2 := c.gen (Sum.inr v) (hAllValid v) (baseNode v)
    have h3 := c.pos (u v) (hu v)
    rw [hℓ v] at h1
    have h4 := ProjectiveFiltration.local_pairing_add_limit_le (ξ := c.η) (s := embed2 (K := PrimeFieldClosure p) p v) (z := nodeShellPoint S n (y v) Z (ℓ v))
      (z' := nodeShellPoint S n (y₀ v) Z (baseNode v))
    have h5 := ProjectiveFiltration.local_pairing_add_limit_le (ξ := c.η) (s := embed2 (K := PrimeFieldClosure p) p v)
      (z := nodeShellPoint S n (y v) Z (ℓ v) ⊞₂ nodeShellPoint S n (y₀ v) Z (baseNode v)) (z' := u v)
    simp only [label2, Sum.elim_inl, Sum.elim_inr] at h1 h2
    simp only [hz]
    linarith
  have hScoreLower : L - (2 * (N.card : ℝ) + 1) * δ ≤ ProjectiveFiltration.filtrationScore N' z' c.η := by
    have hsum : ∑ v ∈ N, (tableGram p n (y v) σ + tableGramRev p n (y₀ v) σ - 2 * δ) ≤
        ∑ v ∈ N, ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (z v) c.η := Finset.sum_le_sum hPointwiseLower
    have hScoreEqSum : ProjectiveFiltration.filtrationScore N' z' c.η = ∑ v ∈ N, ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p v) (z v) c.η - c.η.degree4 := by
      simp only [ProjectiveFiltration.filtrationScore, hN', Finset.sum_map, hZOnEmbedding]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    have hCertificateBound := c.degree_le2
    rw [hScoreEqSum, hL]
    linarith
  have hle := (projective_limit_condition p N' z').le c.η c.hasFiniteDegree
  have hFiltrationComparison := ProjectiveFiltration.gram_le_gram_genericFiber (ξ := c.η) (η := projectiveLimit p N' z') (s := embed2 (K := PrimeFieldClosure p) p (s.weightLevelSet p))
  have hCf : (projectiveLimit p N' z').eval2 (embed2 (K := PrimeFieldClosure p) p (s.weightLevelSet p)) = hh := by
    rw [generic_fiber_projective_limit]; rfl
  rw [hCf] at hFiltrationComparison
  have hFiberEstimate := c.hGenericFiberApprox s
  have hlip := abs_inner_sub_le_norm_mul_dist hh (c.η.eval2 (embed2 (K := PrimeFieldClosure p) p (s.weightLevelSet p))) (nodeShellPoint S n σ Z s)
  rw [inner_comm hh, inner_comm hh] at hlip
  have hLipUpper := (abs_le.1 hlip).2
  have hm : norm2 hh * dist (c.η.eval2 (embed2 (K := PrimeFieldClosure p) p (s.weightLevelSet p))) (nodeShellPoint S n σ Z s) ≤ norm2 hh * δ :=
    mul_le_mul_of_nonneg_left hFiberEstimate (normOf_nonneg _)
  rw [inner_comm]
  nlinarith [hDeltaMulEqEps]


theorem exists_shell_with_average_lower_bound (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hDataZ : Uniform2 Z) (hσ : IsDecreasingTable n σ)
    (hScaledAdmissible : isInterlaced p σ) {g : ℝ} (hg : 1 ≤ g) (hSizeBound28 : isGapBounded p (fun μ => (g * μ).toNNReal) σ)
    {J : Type} [Fintype J] (y : J → ProfileFamily r) (hy : ∀ j, IsDecreasingTable n (y j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ShellApproxPackage S n σ Z y δ, ∀ u : W.M.F,
      (p : ℝ)⁻¹ * ∑ v ∈ Finset.range p, pairing2 u (finiteShellPoint S n σ Z v) -
          norm2 u * (√(2 * g * rhoWeightedEnergy p n σ / p) + δ) ≤ pairing2 (ProjectiveFiltration.constantLift _ u) c.η := by
  classical
  have hgPos : (0 : ℝ) < g := by linarith
  set g' : ℝ≥0 := g.toNNReal with hg'
  have hCoeGPrime : (g' : ℝ) = g := Real.coe_toNNReal g hgPos.le
  have hgPrimeNeZero : g' ≠ 0 := by
    intro h0; rw [h0] at hCoeGPrime; simp at hCoeGPrime; linarith
  set t : ℝ≥0 := g'⁻¹ with ht
  have htMulGPrime : t * g' = 1 := inv_mul_cancel₀ hgPrimeNeZero
  have hCoeTEqInv : (t : ℝ) = g⁻¹ := by rw [ht, NNReal.coe_inv, hCoeGPrime]
  have hScaledSigma : IsDecreasingTable n (t • σ) := fun i => by
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := hσ i
    refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hB m μ
    · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hd m μ
    · funext μ; simp only [Pi.smul_apply, smul_eq_mul, hz m hm', Pi.zero_apply, mul_zero]
  have hSigmaWindow : ∀ (i : Fin r) (l : ℕ), ∀ μ ∈ admissibleWindow p, (∃ i' l', σ i' l' μ ≠ 0) →
      (t • σ) i.castSucc l μ ≤ (t • σ) i.succ l μ + μ.toNNReal := by
    intro i l μ hμ _
    have h : σ i.castSucc l μ ≤ σ i.succ l μ + (g * μ).toNNReal := hSizeBound28 i l μ hμ
    simp only [Pi.smul_apply, smul_eq_mul]
    have hgm : (g * μ).toNNReal = g' * μ.toNNReal := by
      rw [hg', Real.toNNReal_mul hgPos.le]
    rw [hgm] at h
    calc t * σ i.castSucc l μ ≤ t * (σ i.succ l μ + g' * μ.toNNReal) := by gcongr
      _ = t * σ i.succ l μ + μ.toNNReal := by rw [mul_add, ← mul_assoc, htMulGPrime, one_mul]
  set G : ℝ := tableGram p n σ σ with hG
  have hNormSqEqG : ∀ v : IntegralProjectivePoint, norm2 (nodeShellPoint S n σ Z v) ^ 2 = G := fun v => by
    rw [← inner_self, gram_nodeShellPoint_same S hσ hσ hDataZ v]
  have hGNonneg : 0 ≤ G := by rw [← hNormSqEqG none]; positivity
  set A : ℝ := √G with hA
  have hANonneg : 0 ≤ A := Real.sqrt_nonneg _
  have hnA : ∀ v : IntegralProjectivePoint, norm2 (nodeShellPoint S n σ Z v) = A := fun v => by
    rw [hA, ← hNormSqEqG v, Real.sqrt_sq (normOf_nonneg _)]
  set C : ℝ := 2 * g / p + 2 * g + 2 * A + 1 with hC
  have hCPos : 0 < C := by
    have : 0 ≤ 2 * g / p := div_nonneg (by linarith) (Nat.cast_nonneg p)
    rw [hC]; linarith
  set δ' : ℝ := min 1 (min δ (δ ^ 2 / C)) with hOneLePairDegree
  have hDeltaPrimePos : 0 < δ' := lt_min one_pos (lt_min hδ (div_pos (pow_pos hδ 2) hCPos))
  have hDeltaPrimeLeOne : δ' ≤ 1 := min_le_left _ _
  have hDeltaPrimeLeDelta : δ' ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hDeltaMulCLeSq : δ' * C ≤ δ ^ 2 := by
    have h : δ' ≤ δ ^ 2 / C := (min_le_right _ _).trans (min_le_right _ _)
    calc δ' * C ≤ δ ^ 2 / C * C := by gcongr
      _ = δ ^ 2 := div_mul_cancel₀ _ hCPos.ne'
  let label2 : Option J → ProfileFamily r := fun o => o.elim (t • σ) y
  have hCoordValid2 : ∀ j, IsDecreasingTable n (label2 j) := by
    rintro (_ | j)
    · exact hScaledSigma
    · exact hy j
  obtain ⟨c⟩ := RenamingEquivariance.nonempty_approxShellCertificate S hW hn hDataZ hσ hScaledAdmissible label2 hCoordValid2 hDeltaPrimePos
  exact ⟨ShellApproxPackage.ofApproximationData S (c.restrict2 S some (fun _ => rfl) hDeltaPrimeLeDelta), fun u =>
    RenamingEquivariance.average_gram_sub_error_le_gram_lift S hDataZ hσ c none rfl hScaledSigma hSigmaWindow hgPos hCoeTEqInv hANonneg hnA hDeltaPrimePos hDeltaPrimeLeOne hδ hDeltaMulCLeSq u⟩

end ZetaTheory.ProjectiveLineShells
