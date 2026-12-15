/- Reading edition
Expresses sheared field elements through coordinate updates and develops an interpolation
estimate for interlacing profiles whose nonzero gaps lie in a prescribed interval.
-/

module

public import P.AuxiliaryBounds.S.ShearedFieldElementsAndErrorBound
public import P.AuxiliaryBounds.C.ConeSumGramAndDistanceBounds
public import P.AuxiliaryBounds.S.ShearedConeFibreInterpolation
import P.AuxiliaryBounds.C.ConeTransferGramImprovement
import P.PrimeCoordinates.T.TransportedProjectiveLinePairs
import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
import P.AuxiliaryBounds.I.ImportedChainScaleConstants
import P.AuxiliaryBounds.W.WeightedGeneratorSumsOnFlatSubcones

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels MassTransfer

section ImportedGeneralCase

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportData W} (S : AuxiliaryTheory.CoordinateModels.Scheme2 D) {n : ℕ}

private theorem sheared_field_element_eq_update {σ : Type} [Fintype σ] [DecidableEq σ] (b : σ → ℕ → ℝ → ℝ≥0)
    (E : σ → SampleDomain → ZMod (p ^ n)) (i j : σ) (s : ℤ) :
    shearedFieldElement S n b E i j s =
      Cone.coneSum2 S n b (fun ω => Function.update (fun α => E α ω) i (E i ω + (s : ZMod (p ^ n)) * E j ω)) := by
  unfold shearedFieldElement rowShear2
  congr 1
  funext ω α
  by_cases h : α = i
  · subst h; simp
  · simp [Function.update_of_ne h]

private theorem nondegenerate_update_add_mul2 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 fun ω α => E α ω) {i j : σ} (hij : i ≠ j) (c : ZMod (p ^ n)) :
    Uniform2 fun ω => Function.update (fun α => E α ω) i (E i ω + c * E j ω) := by
  have h := AuxiliaryTheory.PrimeCoordinates.ExpansionData2.nondegenerate_update_of_injective hE hij 1 c
  convert h using 2 with ω
  funext α
  by_cases h' : α = i
  · subst h'; simp
  · simp [Function.update_of_ne h']

private theorem sum_comp_two_updates {ι X : Type} [Fintype ι] [DecidableEq ι] (f : ι → X) {i j : ι} (hij : i ≠ j)
    (u v : X) (g : X → ℝ) :
    ∑ β, g (Function.update (Function.update f i u) j v β) =
      ∑ β, g (f β) + (g u - g (f i)) + (g v - g (f j)) := by
  have h : ∀ β, g (Function.update (Function.update f i u) j v β) =
      g (f β) + (if β = i then g u - g (f i) else 0) + (if β = j then g v - g (f j) else 0) := by
    intro β
    by_cases hj : β = j
    · subst hj; simp [Ne.symm hij]
    · by_cases hi : β = i
      · subst hi; simp [hj]
      · simp [hi, hj]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

end ImportedGeneralCase

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportData W} (S : AuxiliaryTheory.CoordinateModels.Scheme2 D)
  {n : ℕ} {T scale12 lo hi : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
  (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (N : Finset (OnePoint (ZMod p)))

theorem shear_estimate_of_windowed_gap (hW : StandardWindowConventions) (hT : 1 ≤ T) (hn : n * Real.log p ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T)
    (hb : ∀ α, IsDecreasingProfile n (b α)) (hLowerBound17 : ∀ α m μ, (b α m μ : ℝ) ≤ scale12)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < p)
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (hInftyNotMem : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    (hEval13 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ scale12)
    (E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod (p ^ n)) (hE : Uniform2 fun ω α => E α ω) :
    let x := shearedFieldElement S n b E none (some (.inr j))
    (∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') ∧ (∀ s : ℤ, norm2 (x s) ^ 2 = sumConeSelfPairings p n b) ∧
    (∀ r, (N.card : ℝ) ^ 2 * sumConeSelfPairings p n b - 2 * N.card * windowedProfileGap p n (b none) (b (some (.inr j))) ≤
      norm2 (fibreInterp p N (extendByZeroAtInfinity2 x) r) ^ 2) ∧
    ∀ s : ℤ, dist (fibreInterp p N (extendByZeroAtInfinity2 x) ((s : ZMod p) : OnePoint (ZMod p))) ((N.card : ℝ≥0) • x s) ≤
      2 * scale12 * T := by
  intro x
  have hNoneNeSome : (none : Option (σ₀ ⊕ σ₁)) ≠ some (.inr j) := by simp
  have hxs : ∀ s : ℤ, x s = Cone.coneSum2 S n b (fun ω => Function.update (fun α => E α ω) none
      (E none ω + (s : ZMod (p ^ n)) * E (some (.inr j)) ω)) := fun s => sheared_field_element_eq_update S b E _ _ s
  have hU : ∀ c : ZMod (p ^ n), Uniform2 fun ω =>
      Function.update (fun α => E α ω) none (E none ω + c * E (some (.inr j)) ω) := nondegenerate_update_add_mul2 hE hNoneNeSome
  have hper : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s' := by
    intro s s' h
    obtain ⟨t, ht⟩ := h.dvd
    have hs' : s' = s + p * t := by linarith
    rw [hxs, hxs, ← Cone.cone_update_eq2 S hb hNoneNeSome 1 (fun m μ _ => by simpa using (hint m μ).2) 1
      (t : ZMod (p ^ n)) (hU _)]
    congr 1
    funext ω
    simp only [Function.update_idem, Function.update_self, Function.update_of_ne hNoneNeSome.symm]
    rw [hs']
    simp only [Fin.isValue, Fin.val_one, pow_one]
    push_cast
    ring_nf
  have hCardPos : 0 < N.card := by omega
  have hne' : some (.inr j) ≠ (none : Option (σ₀ ⊕ σ₁)) := hNoneNeSome.symm
  have hac : ∀ i, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval p, b (some (.inr j)) i μ ≤ b none i μ ∧
      b none (i + 1) μ ≤ b (some (.inr j)) i μ := fun i μ _ => hint i μ
  have hd : ∀ m, ∀ μ ∈ AuxiliaryTheory.CoordinateModels.admissibleInterval p, b none m μ = b (some (.inr j)) m μ ∨
      (2 * μ / N.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ) := by
    intro m μ _
    by_cases h0 : (b none m μ : ℝ) - b (some (.inr j)) m μ = 0
    · exact Or.inl (NNReal.coe_injective (sub_eq_zero.1 h0))
    · exact Or.inr (hEval13 m μ h0).2
  have hNeInfty : ∀ v ∈ N, v ≠ OnePoint.infty := fun v hWitness h => hInftyNotMem (h ▸ hWitness)
  have hIndep : Indep (fun ω α => E α ω) (fun _ : SampleDomain => ()) := AuxiliaryTheory.PrimeCoordinates.FiniteProbability.indep_const_unit hE.1
  have hy : ∀ v ∈ N, Invariant2 (fun _ : SampleDomain => ()) ((fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) :=
    fun _ _ => AuxiliaryTheory.PrimeCoordinates.ImportedChain.fixed_by_stabilizer_zero _
  have hL : ∀ r, fibreInterp p N (extendByZeroAtInfinity2 x) r = fibreInterp p N (fun v => Cone.coneSum2 S n b (fun ω => Function.update
      (fun α => E α ω) none (projectiveForm (fun ω' => E none ω') (fun ω' => E (some (.inr j)) ω') v ω)) ⊞₂
        (fun _ : OnePoint (ZMod p) => (0 : W.M.F)) v) r := by
    intro r
    refine AuxiliaryTheory.PrimeCoordinates.ImportedGap.projective_op_congr N r fun v hWitness => ?_
    induction v using OnePoint.rec with
    | infty => exact absurd hWitness hInftyNotMem
    | coe w =>
      rw [AuxiliaryTheory.MetricCone.box_zero]
      show x (w.val : ℤ) = _
      rw [hxs]
      simp only [Int.cast_natCast]
      rfl
  set t := Cone.transferAmount N.card (b none) (b (some (.inr j))) with ht
  set A' := Function.update (Function.update b none (b none - t)) (some (.inr j)) (b (some (.inr j)) + t) with hA'
  have hConeEq : ∀ w : ZMod p, fibreInterp p N (extendByZeroAtInfinity2 x) w = (N.card : ℝ≥0) • Cone.coneSum2 S n A' (fun ω =>
      Function.update (fun α => E α ω) none (E none ω + ((w.val : ℤ) : ZMod (p ^ n)) * E (some (.inr j)) ω)) := by
    intro w
    rw [hL]
    refine (Cone.pencil_interp_rebalance S hW hb hNoneNeSome hac hk hd hNeInfty hE hIndep hy w).trans ?_
    rw [AuxiliaryTheory.PrimeCoordinates.ImportedGap.forty_sigma_le_two_hundred_sq, AuxiliaryTheory.MetricCone.box_zero]
    simp only [Int.cast_natCast]
    rfl
  have hCardPosReal : (0 : ℝ) < N.card := by exact_mod_cast hCardPos
  have hLogPNonneg : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  refine ⟨hper, fun s => ?_, fun r => ?_, fun s => ?_⟩
  · rw [hxs, ← AuxiliaryTheory.MetricCone.inner_self, Cone.gram_cone_sum_eq_block_sum S hb hb (hU _)]
    rfl
  · rw [AuxiliaryTheory.PrimeCoordinates.ImportedGap.norm_fibreInterp_independent N r ((0 : ZMod p) : OnePoint (ZMod p)), hL]
    refine le_of_le_of_eq ?_ (Cone.norm_pencil_interp_rebalance S hW hb hNoneNeSome hac hk hd hNeInfty hE hIndep hy 0).symm
    rw [AuxiliaryTheory.PrimeCoordinates.ImportedGap.forty_sigma_le_two_hundred_sq]
    have h0 : norm2 (0 : W.M.F) = 0 := by simp [norm2]
    have hs := sum_comp_two_updates b hNoneNeSome (b none - t) (b (some (.inr j)) + t) (fun a => Cone.blockMinGram p n a a)
    rw [h0, hs]
    have hg := blockMinGram_transfer_gain (p := p) (n := n) hW hCardPos hlo (hb none) (hb _) (fun m μ => hint m μ) hEval13
    have h2 : (N.card : ℝ) ^ 2 * (2 / N.card * windowedProfileGap p n (b none) (b (some (.inr j)))) =
        2 * N.card * windowedProfileGap p n (b none) (b (some (.inr j))) := by
      field_simp
    unfold sumConeSelfPairings
    nlinarith [mul_le_mul_of_nonneg_left hg (sq_nonneg (N.card : ℝ))]
  · have hModEq : s ≡ (((s : ZMod p).val : ℕ) : ℤ) [ZMOD p] := by
      rw [ZMod.val_intCast]
      exact (Int.mod_modEq s p).symm
    rw [hper s _ hModEq, hConeEq, hxs, AuxiliaryTheory.MetricCone.dist_smul_smul, NNReal.coe_natCast]
    have hst := decreasing_after_transfer hCardPos hlo hlh (hb none) (hb _) (fun m μ => hint m μ) hEval13
    have hA : ∀ β, IsDecreasingProfile n (A' β) := by
      intro β
      by_cases hβ : β = some (.inr j)
      · subst hβ
        simpa [A'] using hst.2
      · by_cases hβ' : β = none
        · subst hβ'
          simpa [A', Function.update_of_ne hNoneNeSome] using hst.1
        · simpa [A', Function.update_of_ne hβ, Function.update_of_ne hβ'] using hb β
    have hApproxBound : ∀ β m μ, |(A' β m μ : ℝ) - b β m μ| ≤ hi / N.card := by
      intro β m μ
      obtain ⟨h1, h2, -⟩ := transferAmount_props (a := b none) (c := b (some (.inr j))) hCardPos hlo hlh hEval13 m μ
      have hc0 := (b (some (.inr j)) m μ).coe_nonneg
      have hTCoeNonneg := (t m μ).coe_nonneg
      by_cases hβ : β = some (.inr j)
      · subst hβ
        simp only [A', Function.update_self, Pi.add_apply, NNReal.coe_add, add_sub_cancel_left]
        rw [abs_of_nonneg hTCoeNonneg]
        exact h2
      · by_cases hβ' : β = none
        · subst hβ'
          have hle : t m μ ≤ b none m μ := by
            rw [← NNReal.coe_le_coe]
            linarith
          simp only [A', Function.update_of_ne hNoneNeSome, Function.update_self, Pi.sub_apply,
            NNReal.coe_sub hle, sub_sub_cancel_left, abs_neg]
          rw [abs_of_nonneg hTCoeNonneg]
          exact h2
        · simp only [A', Function.update_of_ne hβ, Function.update_of_ne hβ', sub_self, abs_zero]
          exact div_nonneg (hlo.le.trans hlh) hCardPosReal.le
    have hsum : ∑ β, Cone.logDistanceSq2 p n (A' β) (b β) ≤
        Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * ((hi / N.card) ^ 2 * Real.log p)) := by
      calc ∑ β, Cone.logDistanceSq2 p n (A' β) (b β) ≤ ∑ _β : Option (σ₀ ⊕ σ₁), n * ((hi / N.card) ^ 2 * Real.log p) :=
            Finset.sum_le_sum fun β _ => subspaceDistSq_le_of_pointwise (hApproxBound β)
        _ = _ := by simp
    have key := (Cone.dist_sq_cone_sum_eq_block_sum S hA hb (hU ((((s : ZMod p).val : ℕ) : ℤ) : ZMod (p ^ n)))).le.trans hsum
    set X := dist (Cone.coneSum2 S n A' (fun ω => Function.update (fun α => E α ω) none
      (E none ω + ((((s : ZMod p).val : ℕ) : ℤ) : ZMod (p ^ n)) * E (some (.inr j)) ω)))
      (Cone.coneSum2 S n b (fun ω => Function.update (fun α => E α ω) none
      (E none ω + ((((s : ZMod p).val : ℕ) : ℤ) : ZMod (p ^ n)) * E (some (.inr j)) ω))) with hX
    have hDistNonneg : 0 ≤ X := dist_nonneg
    have hScaleNonneg : 0 ≤ scale12 := by linarith
    have e : (N.card : ℝ) ^ 2 * (Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * ((hi / N.card) ^ 2 * Real.log p))) =
        Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * Real.log p) * hi ^ 2 := by
      field_simp
    have hHiSqLe : hi ^ 2 ≤ scale12 ^ 2 := pow_le_pow_left₀ (by linarith) hhi 2
    have hsq : ((N.card : ℝ) * X) ^ 2 ≤ (T * scale12) ^ 2 := by
      calc ((N.card : ℝ) * X) ^ 2 = (N.card : ℝ) ^ 2 * X ^ 2 := by ring
        _ ≤ (N.card : ℝ) ^ 2 * (Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * ((hi / N.card) ^ 2 * Real.log p))) :=
          mul_le_mul_of_nonneg_left key (by positivity)
        _ = Fintype.card (Option (σ₀ ⊕ σ₁)) * (n * Real.log p) * hi ^ 2 := e
        _ ≤ T * T * scale12 ^ 2 :=
          mul_le_mul (mul_le_mul hcard hn (by positivity) (by linarith)) hHiSqLe (sq_nonneg _) (by positivity)
        _ = (T * scale12) ^ 2 := by ring
    have hle := (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
    nlinarith

end ZeroEstimates
