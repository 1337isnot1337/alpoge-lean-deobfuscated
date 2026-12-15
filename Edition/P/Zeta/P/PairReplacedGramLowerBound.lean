/- Reading edition
Combines zero table facts and a block gram computation to bound below the pairing of the
pair replaced interpolation with a shell point by its scaled squared norm plus a constant
shell pairing.
-/

module

public import P.Zeta.B.BinomialShellPointDefinitions
public import P.CoordinateModels.E.ExtendedFiltrationForCofiniteBlocks
import P.Zeta.S.ShellPackageLowerBounds
import P.Zeta.S.ShellPointTriangularInvariance
import P.ZeroEstimates.S.StepProfileSubtractionAndDistanceIdentities
import P.ZeroEstimates.P.ProfileSuperpositionAndGramFormulas
import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation
import P.Auxiliary.C.ConeMetricInnerProductLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.PairNodeComputation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone CompleteCATZeroSpace LocalModels

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D) {r n : ℕ}
  {Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)}

open Classical in
def pairReplacedFamily2 (U : Set ℝ) (a : ProfileFamily r) (Z : SampleDomain → Fin (r + 1) → ZMod (p ^ n)) (v₁ v₂ : OnePoint (ZMod p))
    (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint) (v : OnePoint (ZMod p)) : W.M.F :=
  if v = v₁ ∨ v = v₂ then nodeShellPoint S n (descendingProfileFamily r n (indicatorWeight U)) Z (ℓ v) else nodeShellPoint S n a Z (ℓ v)

private theorem zero_table_decreasing2 : IsDecreasingTable n (0 : ProfileFamily r) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

omit [W.IsDense] in
private theorem zero_fixedByFiniteStabilizer : FixedByFiniteCoordStabilizer (0 : W.M.F) := ⟨∅, AuxiliaryTheory.PrimeCoordinates.ImportedChain.fixedByStabilizer_zero _⟩

private theorem nodeShellPoint_zero_table (hDataZ : Uniform2 Z) (v : IntegralProjectivePoint) : nodeShellPoint S n (0 : ProfileFamily r) Z v = 0 := by
  have h0 : (0 : ProfileFamily r) = (0 : ℝ≥0) • (0 : ProfileFamily r) := (_root_.zero_smul ℝ≥0 (0 : ProfileFamily r)).symm
  rw [h0, windowTerm_smul S zero_table_decreasing2 0 hDataZ v, MetricCone.zero_smul2]

private theorem tableGramRev_zero_left (b : ProfileFamily r) : tableGramRev p n (0 : ProfileFamily r) b = 0 := by
  simp [tableGramRev, tableGram, ZeroEstimates.Cone.blockMinGram, ZeroEstimates.cut2, logInner]

private theorem is_decreasing_profile_nsmul {f : ℕ → ℝ → ℝ≥0} (hf : ZeroEstimates.IsDecreasingProfile n f) (k : ℕ) : ZeroEstimates.IsDecreasingProfile n (k • f) := by
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0 k f]
  exact ZeroEstimates.Independence5.isDecreasingProfile_smul3 hf _

private theorem blockMinGram_constant_window {U : Set ℝ} (hUI : U ⊆ admissibleWindow p) {f : ℕ → ℝ → ℝ≥0} (hfU : ∀ j, ∀ μ ∉ U, f j μ = 0)
    (c : ℕ) :
    ZeroEstimates.Cone.blockMinGram p n (c • ZeroEstimates.Cone.prefixProfile n (indicatorWeight U)) f =
      c * ∑ j ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (f j)) (ZeroEstimates.cut2 p fun μ => μ.toNNReal) := by
  unfold ZeroEstimates.Cone.blockMinGram
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j < n := Finset.mem_range.mp hj
  unfold logInner
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, ZeroEstimates.Cone.prefixProfile, hjn, ↓reduceIte, ZeroEstimates.cut2, Set.indicator, indicatorWeight]
  by_cases hμU : μ ∈ U
  · have hMemWindow : μ ∈ admissibleWindow p := hUI hμU
    simp only [hμU, hMemWindow, ↓reduceIte, nsmul_eq_mul]
    push_cast
    ring
  · simp only [hμU, ↓reduceIte, hfU j μ hμU, _root_.smul_zero]
    split_ifs <;> simp

open Classical in
theorem gram_fibreInterp_pairReplaced_lower (hW : ZeroEstimates.StandardWindowConventions) (hn : 1 ≤ n) (hDataZ : Uniform2 Z) {U : Set ℝ} (hUo : IsOpen U)
    (hUI : U ⊆ admissibleWindow p) {lam : ℝ≥0} (hLamSpec : withinBounds p (indicatorWeight U) lam) {a : ProfileFamily r} (ha : IsDecreasingTable n a)
    (haI : isInterlaced p a) (hBounded12 : isGapBounded p (fun μ => μ.toNNReal) a) (haU : ∀ i j, ∀ μ ∉ U, a i j μ = 0)
    {v₁ v₂ : OnePoint (ZMod p)} (h₁₂ : v₁ ≠ v₂) {K : Finset (OnePoint (ZMod p))} (h₁ : v₁ ∉ K)
    (h₂ : v₂ ∉ K) (ℓ : OnePoint (ZMod p) → IntegralProjectivePoint) (hℓ : ∀ v, (ℓ v).weightLevelSet p = v) (s : OnePoint (ZMod p)) :
    (K.card : ℝ) * norm2 (nodeShellPoint S n a Z (ℓ s)) ^ 2 + pairing2 (finiteShellPoint S n (constantProfileFamily r n (indicatorWeight U)) Z 0) (nodeShellPoint S n a Z (ℓ s)) ≤
      pairing2 (fibreInterp p (insert v₁ (insert v₂ K)) (pairReplacedFamily2 S U a Z v₁ v₂ ℓ) s) (nodeShellPoint S n a Z (ℓ s)) := by
  classical
  have hMeas : MeasurableSet U := hUo.measurableSet
  have hB : ZeroEstimates.IsDecreasingProfile n (ZeroEstimates.Cone.prefixProfile n (indicatorWeight U)) :=
    ZeroEstimates.Cone.InterlacingWeights.decreasing_truncated_conj hW hMeas hUI le_rfl
  have hUT : IsDecreasingTable n (descendingProfileFamily r n (indicatorWeight U)) := fun _ => is_decreasing_profile_nsmul hB _
  have hCone : IsDecreasingTable n (constantProfileFamily r n (indicatorWeight U)) := fun _ => is_decreasing_profile_nsmul hB _
  have hRefines : isModuliDominated p (descendingProfileFamily r n (indicatorWeight U)) := by
    intro i j μ _
    simp only [descendingProfileFamily, Pi.smul_apply, Fin.val_castSucc, Fin.val_succ]
    exact nsmul_le_nsmul_left (by positivity) (by omega)
  let y : OnePoint (ZMod p) → ProfileFamily r := fun v => if v = v₁ ∨ v = v₂ then descendingProfileFamily r n (indicatorWeight U) else a
  have hy : ∀ v, IsDecreasingTable n (y v) := fun v => by
    dsimp only [y]; split_ifs
    · exact hUT
    · exact ha
  have hNonzero2 : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ admissibleWindow p, (∃ i' l', a i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + μ.toNNReal := by
    intro v i l μ hμ hNonzero
    dsimp only [y]
    split_ifs
    · have hμU : μ ∈ U := by
        by_contra h
        obtain ⟨i', l', h'⟩ := hNonzero
        exact h' (haU i' l' μ h)
      simp only [descendingProfileFamily, Pi.smul_apply, Fin.val_castSucc, Fin.val_succ]
      have hb : ZeroEstimates.Cone.prefixProfile n (indicatorWeight U) l μ ≤ μ.toNNReal := by
        unfold ZeroEstimates.Cone.prefixProfile
        split_ifs
        · simp [indicatorWeight, hμU]
        · simp
      have hi := i.isLt
      have hr : r - (i : ℕ) = (r - ((i : ℕ) + 1)) + 1 := by omega
      rw [hr, succ_nsmul]
      exact add_le_add le_rfl hb
    · exact hBounded12 i l μ hμ
  have hNone : ∀ v, ℓ v = none → isModuliDominated p (y v) := fun v _ => by
    dsimp only [y]; split_ifs
    · exact hRefines
    · exact haI.1
  have key := gram_fibreInterp_lower_bound S hW hn hDataZ ha haI (insert v₁ (insert v₂ K)) y (fun _ => (0 : ProfileFamily r)) hy
    (fun _ => zero_table_decreasing2) (fun _ _ _ _ _ => le_rfl) hNonzero2 ℓ ℓ hℓ hℓ hNone (fun _ => (0 : W.M.F))
    (fun _ => zero_fixedByFiniteStabilizer) (ℓ s)
  have hEq : fibreInterp p (insert v₁ (insert v₂ K))
      (fun v => nodeShellPoint S n (y v) Z (ℓ v) ⊞₂ nodeShellPoint S n (0 : ProfileFamily r) Z (ℓ v) ⊞₂ (0 : W.M.F)) ((ℓ s).weightLevelSet p) =
      fibreInterp p (insert v₁ (insert v₂ K)) (pairReplacedFamily2 S U a Z v₁ v₂ ℓ) s := by
    rw [hℓ s]
    congr 1
    funext v
    simp only [nodeShellPoint_zero_table S hDataZ, MetricCone.box_zero, pairReplacedFamily2, y]
    split_ifs <;> rfl
  refine le_trans ?_ (key.trans_eq (congrArg (fun x => pairing2 x (nodeShellPoint S n a Z (ℓ s))) hEq))
  set A := nodeShellPoint S n a Z (ℓ s) with hAEq5
  have hA : norm2 A ^ 2 = tableGram p n a a := by
    rw [← MetricCone.inner_self]; exact gram_nodeShellPoint_same S ha ha hDataZ (ℓ s)
  have hV : pairing2 (finiteShellPoint S n (constantProfileFamily r n (indicatorWeight U)) Z 0) A = tableGram p n (constantProfileFamily r n (indicatorWeight U)) a := by
    have e : finiteShellPoint S n (constantProfileFamily r n (indicatorWeight U)) Z 0 = nodeShellPoint S n (constantProfileFamily r n (indicatorWeight U)) Z (ℓ s) := by
      rw [nodeShellPoint_of_constant_rows S hCone (fun _ => rfl) hDataZ (ℓ s)]
      exact nodeShellPoint_of_constant_rows S hCone (fun _ => rfl) hDataZ (some 0)
    rw [e]; exact gram_nodeShellPoint_same S hCone ha hDataZ (ℓ s)
  let Dg : Fin (r + 1) → ℝ := fun i =>
    ∑ j ∈ Finset.range n, logInner p (ZeroEstimates.cut2 p (a i j)) (ZeroEstimates.cut2 p fun μ => μ.toNNReal)
  have hUg : tableGram p n (descendingProfileFamily r n (indicatorWeight U)) a = ∑ i : Fin (r + 1), ((r - (i : ℕ) : ℕ) : ℝ) * Dg i :=
    Finset.sum_congr rfl fun i _ => blockMinGram_constant_window hUI (fun j μ hμ => haU i j μ hμ) _
  have hSum : tableGram p n (constantProfileFamily r n (indicatorWeight U)) a = ∑ i : Fin (r + 1), (r : ℝ) * Dg i :=
    Finset.sum_congr rfl fun i _ => blockMinGram_constant_window hUI (fun j μ hμ => haU i j μ hμ) _
  have hDef : rhoWeightedEnergy p n a = 2 * ∑ i, rho2 r i * Dg i := rfl
  have hDiff : 2 * ∑ i : Fin (r + 1), ((r - (i : ℕ) : ℕ) : ℝ) * Dg i - 2 * ∑ i, rho2 r i * Dg i =
      ∑ i : Fin (r + 1), (r : ℝ) * Dg i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
    rw [Nat.cast_sub hi]
    unfold rho2
    ring
  have hm₁ : v₁ ∉ insert v₂ K := by simp [h₁₂, h₁]
  have hy1 : y v₁ = descendingProfileFamily r n (indicatorWeight U) := ite_eq_left (Or.inl rfl)
  have hy2 : y v₂ = descendingProfileFamily r n (indicatorWeight U) := ite_eq_left (Or.inr rfl)
  have hSumEq : ∀ v ∈ K, tableGram p n (y v) a + tableGramRev p n (0 : ProfileFamily r) a = tableGram p n a a := fun v hv => by
    have hv1 : v ≠ v₁ := fun e => h₁ (e ▸ hv)
    have hNeV2 : v ≠ v₂ := fun e => h₂ (e ▸ hv)
    have hya : y v = a := ite_eq_right (by rintro (h | h) <;> contradiction)
    rw [hya, tableGramRev_zero_left, add_zero]
  show (K.card : ℝ) * norm2 A ^ 2 + pairing2 (finiteShellPoint S n (constantProfileFamily r n (indicatorWeight U)) Z 0) A ≤
    ∑ v ∈ insert v₁ (insert v₂ K), (tableGram p n (y v) a + tableGramRev p n (0 : ProfileFamily r) a) - rhoWeightedEnergy p n a
  rw [Finset.sum_insert hm₁, Finset.sum_insert h₂, Finset.sum_congr rfl hSumEq, Finset.sum_const,
    nsmul_eq_mul, hy1, hy2, tableGramRev_zero_left, add_zero, hA, hV, hSum, hUg, hDef]
  linarith [hDiff]

end ZetaTheory.ProjectiveLineShells.PairNodeComputation
