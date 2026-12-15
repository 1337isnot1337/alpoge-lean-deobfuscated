/- Reading edition
Combines a shell approximation certificate with norm and energy hypotheses to bound the
Gram pairing with the certificate filtration below by an averaged shell pairing minus a
square-root error.
-/

module
public import P.Zeta.A.ApproximateShellCertificate

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.RenamingEquivariance
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} {r n : ℕ}
variable (S : Scheme2 D) {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)} {σ : ProfileFamily r}

theorem average_gram_sub_error_le_gram_lift (hDataZ : Uniform2 Z) (hσ : IsDecreasingTable n σ) {J' : Type} {label2 : J' → ProfileFamily r} {δ' : ℝ}
    (c : ApproxShellCertificate S n σ Z label2 δ') {t : ℝ≥0} (slotIdx : J') (hj0 : label2 slotIdx = t • σ) (hSigma12 : IsDecreasingTable n (t • σ))
    (hSigmaWindow : ∀ (i : Fin r) (l : ℕ), ∀ μ ∈ admissibleWindow p, (∃ i' l', σ i' l' μ ≠ 0) →
      (t • σ) i.castSucc l μ ≤ (t • σ) i.succ l μ + μ.toNNReal)
    {g : ℝ} (hgPos : 0 < g) (htEq : (t : ℝ) = g⁻¹) {A : ℝ} (hANonneg3 : 0 ≤ A)
    (hnA : ∀ v : IntegralProjectivePoint, norm2 (nodeShellPoint S n σ Z v) = A) (hKLower10 : 0 < δ') (hDeltaLe12 : δ' ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (hDeltaMulCLeSq : δ' * (2 * g / p + 2 * g + 2 * A + 1) ≤ δ ^ 2) (u : W.M.F) :
    (p : ℝ)⁻¹ * ∑ v ∈ Finset.range p, pairing2 u (finiteShellPoint S n σ Z v) -
        norm2 u * (√(2 * g * rhoWeightedEnergy p n σ / p) + δ) ≤ pairing2 (ProjectiveFiltration.constantLift _ u) c.η := by
  classical
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  set η := c.η with hη
  set finitePoints : Finset (OnePoint (ZMod p)) :=
    Finset.univ.map ⟨((↑) : ZMod p → OnePoint (ZMod p)), OnePoint.coe_injective⟩ with hNPos7
  set z0 : OnePoint (ZMod p) → W.M.F :=
    fun w => OnePoint.elim w 0 (fun x => t • nodeShellPoint S n σ Z (some (x.val : ℤ))) with hZNonneg3
  have hinj : Function.Injective (embed2 (K := PrimeFieldClosure p) p) := (embed2 (K := PrimeFieldClosure p) p).injective
  set N' : Finset (OnePoint (PrimeFieldClosure p)) := finitePoints.map (embed2 (K := PrimeFieldClosure p) p) with hN'
  set z' : OnePoint (PrimeFieldClosure p) → W.M.F := fun w => z0 (Function.invFun (embed2 (K := PrimeFieldClosure p) p) w) with hz'
  have hSumEmbeddedPoints : ∀ F : OnePoint (PrimeFieldClosure p) → ℝ,
      ∑ w ∈ N', F w = ∑ x : ZMod p, F (embed2 (K := PrimeFieldClosure p) p (x : OnePoint (ZMod p))) := fun F => by
    simp only [hN', hNPos7, Finset.sum_map, Function.Embedding.coeFn_mk]
  have hZPrimeOnEmbedding : ∀ x : ZMod p, z' (embed2 (K := PrimeFieldClosure p) p (x : OnePoint (ZMod p))) =
      t • nodeShellPoint S n σ Z (some (x.val : ℤ)) := fun x => by
    simp only [hz']
    rw [Function.leftInverse_invFun hinj]
    rfl
  have hLevelSetVal : ∀ x : ZMod p, IntegralProjectivePoint.weightLevelSet p (some (x.val : ℤ)) = (x : OnePoint (ZMod p)) := fun x => by
    simp only [IntegralProjectivePoint.weightLevelSet, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hScaledPairingEq : tableGram p n (t • σ) σ = t * A ^ 2 := by
    rw [← gram_nodeShellPoint_same S hSigma12 hσ hDataZ (some 0), windowTerm_smul S hσ t hDataZ, inner_smul_left2, inner_self, hnA]
  have hPointwiseLower : ∀ x : ZMod p, (t : ℝ) * A ^ 2 - δ' ≤
      ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p (x : OnePoint (ZMod p))) (t • nodeShellPoint S n σ Z (some (x.val : ℤ))) η := by
    intro x
    have h1 := c.con slotIdx (by rw [hj0]; exact hSigmaWindow) (some (x.val : ℤ))
      (fun h => absurd h (Option.some_ne_none _))
    rw [hj0, hLevelSetVal, windowTerm_smul S hσ t hDataZ, hScaledPairingEq] at h1
    exact h1
  have hFiltrationScoreLower : (p : ℝ) * ((t : ℝ) * A ^ 2 - δ') - η.degree4 ≤ ProjectiveFiltration.filtrationScore N' z' η := by
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod p))) fun x _ => hPointwiseLower x
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hsum
    have hD : ProjectiveFiltration.filtrationScore N' z' η = ∑ x : ZMod p, ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p (x : OnePoint (ZMod p)))
        (t • nodeShellPoint S n σ Z (some (x.val : ℤ))) η - η.degree4 := by
      simp only [ProjectiveFiltration.filtrationScore]
      rw [hSumEmbeddedPoints (fun w => ProjectiveFiltration.localPairing w (z' w) η)]
      simp only [hZPrimeOnEmbedding]
    rw [hD]
    linarith
  set a : ℝ≥0 := (p : ℝ≥0) * t with ha
  have haCast : (a : ℝ) = p * g⁻¹ := by rw [ha, NNReal.coe_mul, NNReal.coe_natCast, htEq]
  have ha0 : (0 : ℝ) < a := by rw [haCast]; exact mul_pos hp0 (inv_pos.2 hgPos)
  have haMulG : (a : ℝ) * g = p := by rw [haCast]; field_simp
  set h := projectiveLimit p N' z' with hh
  have LocalModels := projective_limit_condition p N' z'
  have hLocalPairingLe : ∀ (w : OnePoint (PrimeFieldClosure p)) (vec3 : W.M.F), ProjectiveFiltration.localPairing w vec3 h ≤ norm2 vec3 * norm2 h := fun w vec3 => by
    have h1 := ProjectiveFiltration.local_pairing_le_fiber_gram (ξ := h) (s := w) (z := vec3)
    have h2 := le_abs_self (pairing2 vec3 (h.eval2 w))
    have h3 := abs_inner_le_norm_mul_norm vec3 (h.eval2 w)
    rw [ProjectiveFiltration.normFromZero_genericFiber] at h3
    linarith
  have hNormHLe : norm2 h ≤ a * A := by
    have hD : ProjectiveFiltration.filtrationScore N' z' h ≤ (a : ℝ) * A * norm2 h := by
      simp only [ProjectiveFiltration.filtrationScore]
      rw [hSumEmbeddedPoints (fun w => ProjectiveFiltration.localPairing w (z' w) h)]
      have third_joint_of_generation_and_bounds : 0 ≤ h.degree4 := ENNReal.toReal_nonneg
      have hs : ∑ x : ZMod p, ProjectiveFiltration.localPairing (embed2 (K := PrimeFieldClosure p) p (x : OnePoint (ZMod p)))
          (z' (embed2 (K := PrimeFieldClosure p) p (x : OnePoint (ZMod p)))) h ≤ ∑ _x : ZMod p, (t : ℝ) * A * norm2 h :=
        Finset.sum_le_sum fun x _ => by
          rw [hZPrimeOnEmbedding]
          have := hLocalPairingLe (embed2 (K := PrimeFieldClosure p) p (x : OnePoint (ZMod p))) (t • nodeShellPoint S n σ Z (some (x.val : ℤ)))
          rwa [normOf_smul, hnA] at this
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hs
      have haEq2 : (a : ℝ) = p * t := by rw [ha, NNReal.coe_mul, NNReal.coe_natCast]
      rw [haEq2]
      linarith
    rw [LocalModels.eq] at hD
    have hx := normOf_nonneg h
    have hk : 0 ≤ (a : ℝ) * A := mul_nonneg ha0.le hANonneg3
    by_contra hc
    rw [not_le] at hc
    have hpos : 0 < norm2 h := lt_of_le_of_lt hk hc
    have hlt := mul_lt_mul_of_pos_left hc hpos
    rw [_root_.sq] at hD
    linarith
  have hNormEtaLe : norm2 η ≤ A + δ' := by
    have h1 := c.hGenericFiberApprox (some 0)
    set q := embed2 (K := PrimeFieldClosure p) p (IntegralProjectivePoint.weightLevelSet p (some 0))
    have h2 := dist_triangle (η.eval2 q) (nodeShellPoint S n σ Z (some 0)) 0
    have e1 : norm2 (η.eval2 q) = dist (η.eval2 q) 0 := rfl
    have e2 : norm2 (nodeShellPoint S n σ Z (some 0)) = dist (nodeShellPoint S n σ Z (some 0)) 0 := rfl
    rw [← ProjectiveFiltration.normFromZero_genericFiber (ξ := η) (s := q)]
    linarith [hnA (some 0)]
  have hGradedSmul := LocalModels.twice_score_sub_norm_sq_le (c.hasFiniteDegree.smul a)
  rw [ProjectiveFiltration.filtrationScore_smul, normOf_smul] at hGradedSmul
  have hDistSqLe : dist h (a • η) ^ 2 ≤
      2 * a * η.degree4 + 2 * a * p * δ' + (a : ℝ) ^ 2 * (2 * A * δ' + δ' ^ 2) := by
    have e1 : ((a : ℝ) * norm2 η) ^ 2 ≤ ((a : ℝ) * (A + δ')) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hNormEtaLe ha0.le
      exact pow_le_pow_left₀ (mul_nonneg ha0.le (normOf_nonneg _)) this 2
    have e2 : norm2 h ^ 2 ≤ ((a : ℝ) * A) ^ 2 := pow_le_pow_left₀ (normOf_nonneg _) hNormHLe 2
    have hScaledScoreLower := mul_le_mul_of_nonneg_left hFiltrationScoreLower ha0.le
    have haMulPTASq : (a : ℝ) * ((p : ℝ) * ((t : ℝ) * A ^ 2)) = (a : ℝ) ^ 2 * A ^ 2 := by
      have haEq2 : (a : ℝ) = p * t := by rw [ha, NNReal.coe_mul, NNReal.coe_natCast]
      rw [haEq2]; ring
    rw [dist_comm]
    linarith
  have hip : (t : ℝ) * ∑ x : ZMod p, pairing2 (nodeShellPoint S n σ Z (some (x.val : ℤ))) u ≤ pairing2 (ProjectiveFiltration.constantLift _ u) h := by
    have hfc : (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) u).HasFiniteDegree2 := by
      simp [ProjectiveFiltration.HasFiniteDegree2, ProjectiveFiltration.extendedDegree_constantLift]
    have h1 := LocalModels.le (ProjectiveFiltration.constantLift _ u) hfc
    rw [ProjectiveFiltration.filtrationScore_constantLift, hSumEmbeddedPoints (fun w => pairing2 (z' w) u)] at h1
    simp only [hZPrimeOnEmbedding, inner_smul_left2] at h1
    rw [Finset.mul_sum]
    exact h1
  have hcst : norm2 (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) u) = norm2 u := by
    rw [← ProjectiveFiltration.normFromZero_genericFiber (ξ := ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) u) (s := OnePoint.infty), ProjectiveFiltration.genericFiber_constantLift]
  have hlip := abs_inner_sub_le_norm_mul_dist (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) u) h (a • η)
  rw [hcst, inner_smul_right2] at hlip
  have hLipUpper := (abs_le.1 hlip).2
  set X : ℝ := 2 * g * rhoWeightedEnergy p n σ / p with hX
  have hSqrtXAddDeltaNonneg : 0 ≤ √X + δ := add_nonneg (Real.sqrt_nonneg _) hδ.le
  have hXAddDeltaSqLe : X + δ ^ 2 ≤ (√X + δ) ^ 2 := by
    rcases le_or_gt 0 X with hXSign | hXSign
    · have e1 := Real.sq_sqrt hXSign
      have e2 := mul_nonneg (Real.sqrt_nonneg X) hδ.le
      linarith
    · rw [Real.sqrt_eq_zero'.2 hXSign.le]
      linarith
  have haSqMulX : (a : ℝ) ^ 2 * X = 2 * a * rhoWeightedEnergy p n σ := by
    have e : (a : ℝ) ^ 2 * X = 2 * a * rhoWeightedEnergy p n σ * ((a * g) / p) := by rw [hX]; ring
    rw [e, haMulG, div_self hp0.ne', mul_one]
  have hErrorLeASqDeltaSq : 2 * a * δ' + 2 * a * p * δ' + (a : ℝ) ^ 2 * (2 * A * δ' + δ' ^ 2) ≤ (a : ℝ) ^ 2 * δ ^ 2 := by
    have f1 := mul_le_mul_of_nonneg_left hDeltaMulCLeSq (sq_nonneg (a : ℝ))
    have f2 : (a : ℝ) ^ 2 * (δ' * (2 * g / p + 2 * g + 2 * A + 1)) =
        2 * a * δ' * ((a * g) / p) + 2 * δ' * ((a : ℝ) * (a * g)) + (a : ℝ) ^ 2 * (2 * A * δ' + δ') := by ring
    rw [f2, haMulG, div_self hp0.ne'] at f1
    have hDeltaPrimeSqLe : δ' ^ 2 ≤ δ' := by rw [_root_.sq]; exact mul_le_of_le_one_right hKLower10.le hDeltaLe12
    have haSqMulBound := mul_le_mul_of_nonneg_left hDeltaPrimeSqLe (sq_nonneg (a : ℝ))
    linarith
  have hDistLe : dist h (a • η) ≤ a * (√X + δ) := by
    have third_joint_of_generation_and_bounds := c.degree_le2
    have hScaledDegreeLe : 2 * (a : ℝ) * η.degree4 ≤ 2 * a * (rhoWeightedEnergy p n σ + δ') := by
      have := mul_le_mul_of_nonneg_left third_joint_of_generation_and_bounds ha0.le
      linarith
    have haSqMulSumLe : (a : ℝ) ^ 2 * (X + δ ^ 2) ≤ (a : ℝ) ^ 2 * (√X + δ) ^ 2 :=
      mul_le_mul_of_nonneg_left hXAddDeltaSqLe (sq_nonneg _)
    have hQ : dist h (a • η) ^ 2 ≤ ((a : ℝ) * (√X + δ)) ^ 2 := by linarith
    have hk : 0 ≤ (a : ℝ) * (√X + δ) := mul_nonneg ha0.le hSqrtXAddDeltaNonneg
    by_contra hc
    rw [not_le] at hc
    have hlt := mul_self_lt_mul_self hk hc
    rw [_root_.sq, _root_.sq] at hQ
    linarith
  have hGramSumEq : ∑ v ∈ Finset.range p, pairing2 u (finiteShellPoint S n σ Z v) =
      ∑ x : ZMod p, pairing2 (nodeShellPoint S n σ Z (some (x.val : ℤ))) u := by
    symm
    refine Finset.sum_nbij' (fun x => x.val) (fun v => (v : ZMod p)) ?_ ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
    · intro v _; exact Finset.mem_univ _
    · intro x _; exact ZMod.natCast_zmod_val x
    · intro v hvMemRange; exact ZMod.val_cast_of_lt (Finset.mem_range.1 hvMemRange)
    · intro x _; rw [inner_comm]; rfl
  rw [hGramSumEq]
  have key : (a : ℝ) * ((p : ℝ)⁻¹ * ∑ x : ZMod p, pairing2 (nodeShellPoint S n σ Z (some (x.val : ℤ))) u -
      norm2 u * (√X + δ)) ≤ a * pairing2 (ProjectiveFiltration.constantLift _ u) η := by
    have hap : (a : ℝ) * (p : ℝ)⁻¹ = t := by rw [haCast, htEq]; field_simp
    have hNormUNonneg := normOf_nonneg u
    have hm := mul_le_mul_of_nonneg_left hDistLe hNormUNonneg
    rw [mul_sub, ← mul_assoc, hap]
    linarith
  exact le_of_mul_le_mul_left key ha0

end ZetaTheory.ProjectiveLineShells.RenamingEquivariance
