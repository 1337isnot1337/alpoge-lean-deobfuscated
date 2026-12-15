/- Reading edition
Extends lifted points by a final coordinate, bounds the entropy of shifted variables by
2T, and derives a lower bound on the gap between squared norms of generic fibres.
-/

module

public import P.AuxiliaryBounds.F.FibreInterpolationEnergyIncrement
public import P.AuxiliaryBounds.M.MaskedTransferEstimate

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
namespace ExtensionStepEnergy
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels FibreInterpolation

variable (w : Setup2) {ω : PrimeWeights2} {n : ℕ} {T scale12 lo hi supportUpper τ gatherBound ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → SampleDomain → ℤ) (c : Fin k → ℤ) (D : LocalModels.Data2 w.A.M k)

def liftPointsWithLast (P : Nat.Primes) {k : ℕ} (c : Fin k → ℤ) (v' : ℤ) : Fin (k + 1) → OnePoint (algClosureZMod P) :=
  fun v => Fin.lastCases ((v' : algClosureZMod P) : OnePoint (algClosureZMod P)) (intLiftPoints P c) v

theorem shift_loc_and_entropy_le {N : ℕ} [NeZero N] {Nodes Grid : Type} [Fintype Nodes] [Fintype Grid] {T : ℝ} (hT : 0 ≤ T)
    (X : SampleDomain → ZMod N) (T₀ : SampleDomain → Nodes) (T₁ : SampleDomain → Grid) (hNondegData : Uniform2 fun ω => (X ω, T₀ ω, T₁ ω))
    (U : SampleDomain → ℤ) (hU : Loc U) (hN : (N : ℝ) ≤ Real.exp T) (hCardLe35 : (Fintype.card Nodes : ℝ) ≤ Real.exp T) :
    Loc (fun ω => (shift2 X U ω, T₀ ω)) ∧ AuxiliaryTheory.PrimeCoordinates.H (fun ω => (shift2 X U ω, T₀ ω)) ≤ 2 * T := by
  have hL : Loc (fun ω => (shift2 X U ω, T₀ ω)) := by
    refine Loc.of_determined (hNondegData.1.pair2 hU) fun ω ω' h => ?_
    simp only [pair2, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2, -⟩, h3⟩ := h
    simp only [shift2, h1, h2, h3]
  refine ⟨hL, (entropy_le_log_card hL).trans ?_⟩
  rw [Fintype.card_prod, ZMod.card, Nat.cast_mul]
  rcases eq_or_ne (Fintype.card Nodes : ℝ) 0 with h0 | h0
  · rw [h0, mul_zero, Real.log_zero]; linarith
  · have hNRealPos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hc0 : (0 : ℝ) < Fintype.card Nodes := lt_of_le_of_ne (Nat.cast_nonneg _) h0.symm
    rw [Real.log_mul hNRealPos.ne' hc0.ne']
    have h1 := (Real.log_le_log hNRealPos hN).trans (by rw [Real.log_exp])
    have h2 := (Real.log_le_log hc0   hCardLe35).trans (by rw [Real.log_exp])
    linarith

open Classical in
theorem normSq_gap_lower_bound (P : Nat.Primes) (hPMem5 : P ∈ ω.S) (v' : ℤ) (hT : 100 ≤ T) (hn : n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, IsDecreasingProfile n (b α))
    (hScaleLarge : 100 ≤ scale12) (hLowerBound17 : ∀ α m μ, (b α m μ : ℝ) ≤ scale12) (he₁ : e₁ ≤ scale12)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < supportUpper)
    (hPrimeCondition3 : ∀ P ∈ ω.S, supportUpper ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (hEval13 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ scale12) (hV : ∀ α, Loc (V α))
    (hExistsApproximation : ∃ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V)
    (hτ : 0 ≤ τ) (hTauLeErr : τ ≤ gatherBound) (hCardErrLeHalf : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * gatherBound ≤ 1 / 2)
    (he₀ : 0 ≤ e₁) (hinj : Function.Injective fun v => (c v : ZMod P))
    (hv' : ∀ v, (c v : ZMod P) ≠ (v' : ZMod P))
    (hCover18 : ∀ v, ∀ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V →
      dist (w.A.restrictValue P (D.z v)) (w.coneSum2 P n b (rowShear2 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {N : ℕ} [NeZero N] {Nodes Grid : Type} [Fintype Nodes] [Fintype Grid] (X : SampleDomain → ZMod N) (T₀ : SampleDomain → Nodes) (T₁ : SampleDomain → Grid)
    (hNondegData : Uniform2 fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (hCardLe35 : (Fintype.card Nodes : ℝ) ≤ Real.exp T) (hCardSecondLe : (Fintype.card Grid : ℝ) ≤ Real.exp T) (hVNoneEq : V none = lift2 X)
    (hVLeft : ∀ a, determinedBy (V (some (.inl a))) T₀) (hV₁ : ∀ b', determinedBy (V (some (.inr b'))) T₁)
    (hNonzero25 : prob (fun ω => lift2 (shift2 X (fun ω => v' * V (some (.inr j)) ω)) ω ≠ lift2 X ω + v' * V (some (.inr j)) ω) ≤ gatherBound)
    (y : w.A.M.F) (hy : dist (w.A.restrictValue P y) (lo.toNNReal • partitionValue (w.A.res P)
      (fun ω => (shift2 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω))) ≤ 3)
    (liftData3 : LocalModels.Data2 w.A.M (k + 1)) (h2 : ∀ v : Fin k, liftData3.z v.castSucc = D.z v) (h5 : liftData3.z (Fin.last k) = y)
    (affine_height_le_projection_add_const : ∀ z : OnePoint (algClosureZMod P) → (w.A.res P).M.F, (∀ v, z (liftPointsWithLast P c v' v) = w.A.restrictValue P (liftData3.z v)) →
      norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image (liftPointsWithLast P c v')) z OnePoint.infty) ^ 2 ≤ norm2 (liftData3.supportFiltration.eval2 (0, 1)) ^ 2 + 1)
    (affine_height_linear_forms_le_add_const : ∀ z : OnePoint (algClosureZMod P) → (w.A.res P).M.F, (∀ v, z (intLiftPoints P c v) = w.A.restrictValue P (D.z v)) →
      norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2 ≤ norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P c)) z OnePoint.infty) ^ 2) :
    2 * k * lo * (totalWeight5 n (b none) + profileMassSum n (fun a : σ₀ => b (some (.inl a)))) -
        shearErrorBudget scale12 T gatherBound e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
      norm2 (liftData3.supportFiltration.eval2 (0, 1)) ^ 2 - norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 : 7 ≤ (P : ℕ) := ω.primeGe P hPMem5
  obtain ⟨E, hE⟩ := hExistsApproximation
  have hEVCond : Bounds5 gatherBound E V := ⟨hE.1, fun α => (hE.2 α).trans hTauLeErr⟩
  set S := w.sys P h7 with hS
  set x := shearedFieldElement S n b E none (some (.inr j)) with hx
  set nodeSet : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with hBoxDef4
  set extraPoint : OnePoint (ZMod P) := ((v' : ZMod P) : OnePoint (ZMod P)) with symplecticPoly
  have hNodeInjective : Function.Injective fun v => ((c v : ZMod P) : OnePoint (ZMod P)) :=
    fun a a' h => hinj (OnePoint.coe_injective h)
  have hNcard : nodeSet.card = k := by
    rw [hBoxDef4, Finset.card_image_of_injective _ hNodeInjective]; simp
  have hInftyNotMemNodes : (OnePoint.infty : OnePoint (ZMod P)) ∉ nodeSet := by simp [hBoxDef4]
  have hNodeNeExtraPoint : ∀ v, ((c v : ZMod P) : OnePoint (ZMod P)) ≠ extraPoint := fun v h => hv' v (OnePoint.coe_injective h)
  have hExtraPointNotMemNodes : extraPoint ∉ nodeSet := by
    rw [hBoxDef4, Finset.mem_image]
    rintro ⟨v, -, h⟩
    exact hNodeNeExtraPoint v h
  have hk' : 3 ≤ nodeSet.card := hNcard ▸ hk
  have hSupportOneLtMuLtP : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) := fun α m μ h =>
    ⟨(hsupp α m μ h).1, (hsupp α m μ h).2.trans_le (hPrimeCondition3 P hPMem5)⟩
  have hDiffSupportBounds : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / nodeSet.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ := by
    rw [hNcard]; exact hEval13
  have hOneLeT : (1 : ℝ) ≤ T := by linarith
  have hNodeEstimate := shear_estimate_of_windowed_gap S j b nodeSet w.uniform_zilber_pink_of_reduction hOneLeT hn hcard hb hLowerBound17 hSupportOneLtMuLtP hint hInftyNotMemNodes hk' hDiffSupportBounds (by linarith) hlh hhi
    E hE.1
  have wp := masked_transfer_estimate S j b nodeSet w.uniform_zilber_pink_of_reduction hOneLeT hn hcard hb hLowerBound17 hSupportOneLtMuLtP hint hInftyNotMemNodes hk' hDiffSupportBounds (by linarith) hlh hhi
    (le_trans hτ hTauLeErr) hCardErrLeHalf X T₀ T₁ hNondegData hN hCardLe35 hCardSecondLe V hVNoneEq (fun a => ⟨hV _, hVLeft a⟩) (fun b' => ⟨hV _, hV₁ b'⟩) E hEVCond
    v' hExtraPointNotMemNodes hNonzero25
  have hcong : ∀ v, x (((c v : ZMod P)).val : ℤ) = x (c v) := fun v =>
    hNodeEstimate.1 _ _ ((ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp))
  have hCoreAtNodes : ∀ v, (w.core P).shiftIncrement (x (c v)) =
      w.coneSum2 P n b (rowShear2 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) := fun v => by
    rw [w.conePoint_eq_core_shift P h7]; rfl
  have hx0 : ∀ s, norm2 (x s) ≤ scale12 * T := by
    intro s
    have h1 := hNodeEstimate.2.1 s
    have h2 := hNodeEstimate.2.1 0
    have hXZeroEq : x 0 = Cone.coneSum2 S n b fun o α => E α o := by
      simp [hx, shearedFieldElement, rowShear2]
    have h3 : norm2 (x 0) ≤ scale12.toNNReal * √(Fintype.card (Option (σ₀ ⊕ σ₁)) * n * Real.log (P : ℕ)) := by
      rw [hXZeroEq]
      refine Cone.norm_cone_sum_le S hb (fun α μ _ => ?_) hE.1
      exact (Real.le_toNNReal_iff_coe_le (by linarith)).mpr (hLowerBound17 α 0 μ)
    have hsq : √(Fintype.card (Option (σ₀ ⊕ σ₁)) * n * Real.log (P : ℕ)) ≤ T := by
      rw [Real.sqrt_le_left (by linarith)]
      have hl : 0 ≤ (n : ℝ) * Real.log (P : ℕ) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Fact.out : (P : ℕ).Prime).one_le))
      calc (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log (P : ℕ)
          = (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * (n * Real.log (P : ℕ)) := by ring
        _ ≤ T * T := mul_le_mul hcard hn hl (by linarith)
        _ = T ^ 2 := by ring
    have heq : norm2 (x s) = norm2 (x 0) := by
      have := normOf_nonneg (x s); have := normOf_nonneg (x 0)
      nlinarith [h1, h2]
    rw [heq]
    refine h3.trans ?_
    rw [Real.coe_toNNReal _ (by linarith)]
    exact mul_le_mul_of_nonneg_left hsq (by linarith)
  have hEmbeddingInfty : AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) (K := algClosureZMod P) (OnePoint.infty : OnePoint (ZMod P)) = OnePoint.infty := by
    simp [AuxiliaryTheory.PrimeCoordinates.embed2]
  have hNodeEqEmbedding : ∀ v, intLiftPoints P c v = AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) ((c v : ZMod P) : OnePoint (ZMod P)) := fun v =>
    (embedding_intCast P (c v)).symm
  have hEmbeddedNodesInjective : Function.Injective (intLiftPoints P c) := fun a a' h => by
    rw [hNodeEqEmbedding, hNodeEqEmbedding] at h
    exact hNodeInjective ((AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)).injective h)
  have hInvEmbeddingNode : ∀ v, Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) (K := algClosureZMod P)) (intLiftPoints P c v) =
      ((c v : ZMod P) : OnePoint (ZMod P)) := fun v => by
    rw [hNodeEqEmbedding]; exact Function.leftInverse_invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)).injective _
  have hEmbeddingExtraPoint : AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) (K := algClosureZMod P) extraPoint = ((v' : algClosureZMod P) : OnePoint (algClosureZMod P)) := embedding_intCast P v'
  have hInvEmbeddingExtraPoint : Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) (K := algClosureZMod P)) ((v' : algClosureZMod P) : OnePoint (algClosureZMod P)) = extraPoint := by
    rw [← hEmbeddingExtraPoint]; exact Function.leftInverse_invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)).injective _
  have hMapNodesEqImage : nodeSet.map (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)) = Finset.univ.image (intLiftPoints P c) := by
    rw [hBoxDef4, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (hNodeEqEmbedding v).symm
  have hMapInsertEqImage : (insert extraPoint nodeSet).map (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)) = Finset.univ.image (liftPointsWithLast P c v') := by
    rw [Finset.map_insert, hMapNodesEqImage]
    ext s
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ', liftPointsWithLast,
      Fin.lastCases_castSucc, Fin.lastCases_last, hEmbeddingExtraPoint]
    tauto
  set z : OnePoint (algClosureZMod P) → (w.A.res P).M.F := Function.extend (intLiftPoints P c) (fun v => w.A.restrictValue P (D.z v)) 0
    with hzDef
  have hz : ∀ v, z (intLiftPoints P c v) = w.A.restrictValue P (D.z v) := fun v => hEmbeddedNodesInjective.extend_apply _ _ v
  set updatedZ := Function.update z ((v' : algClosureZMod P) : OnePoint (algClosureZMod P)) (w.A.restrictValue P y) with castCase
  have hEmbeddedNodeNeExtra : ∀ v, intLiftPoints P c v ≠ ((v' : algClosureZMod P) : OnePoint (algClosureZMod P)) := fun v h => by
    rw [hNodeEqEmbedding, ← hEmbeddingExtraPoint] at h
    exact hNodeNeExtraPoint v ((AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)).injective h)
  have hzV : ∀ v, updatedZ (liftPointsWithLast P c v' v) = w.A.restrictValue P (liftData3.z v) := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [castCase, liftPointsWithLast, h5]
    | cast u => simp [castCase, liftPointsWithLast, Function.update_of_ne (hEmbeddedNodeNeExtra u), hz, h2]
  set Y : SampleDomain → ZMod N × Nodes := fun ω => (shift2 X (fun ω => v' * V (some (.inr j)) ω) ω, T₀ ω) with hYDef
  obtain ⟨shiftWitness, hShiftWitness⟩ := shift_loc_and_entropy_le (by linarith) X T₀ T₁ hNondegData (fun ω => v' * V (some (.inr j)) ω)
    ((hV _).comp fun t => v' * t) hN hCardLe35
  set F₁ := lo.toNNReal • partitionValue (w.core P).W' Y with hExpansion9
  set nodeValues3 : OnePoint (algClosureZMod P) → (w.A.res P).M.F := fun s =>
    (w.core P).shiftIncrement (extendByZeroAtInfinity2 x (Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)) s)) with hfw
  set nodeValues2 : OnePoint (algClosureZMod P) → (w.A.res P).M.F := fun s =>
    (w.core P).shiftIncrement (Function.update (extendByZeroAtInfinity2 x) extraPoint F₁ (Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)) s))
    with hExtended
  have hNodeValuesEq : ∀ v, nodeValues3 (intLiftPoints P c v) = w.coneSum2 P n b (rowShear2 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    simp only [hfw, hInvEmbeddingNode]
    rw [← hCoreAtNodes, ← hcong]
    rfl
  have hCastSuccValuesEq : ∀ v, nodeValues2 (liftPointsWithLast P c v' v.castSucc) = nodeValues3 (intLiftPoints P c v) := by
    intro v
    simp only [hExtended, hfw, liftPointsWithLast, Fin.lastCases_castSucc, hInvEmbeddingNode]
    rw [Function.update_of_ne (hNodeNeExtraPoint v)]
  have hExtendedNodesInjective : Function.Injective (liftPointsWithLast P c v') := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' => simp only [liftPointsWithLast, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h.symm (hEmbeddedNodeNeExtra u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last => simp only [liftPointsWithLast, Fin.lastCases_last, Fin.lastCases_castSucc] at h; exact absurd h (hEmbeddedNodeNeExtra u)
      | cast u' => simp only [liftPointsWithLast, Fin.lastCases_castSucc] at h; rw [hEmbeddedNodesInjective h]
  have hFiberLimitDist : dist (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P c)) z OnePoint.infty)
      (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P c)) nodeValues3 OnePoint.infty) ≤ k * e₁ := by
    refine (dist_supportFiberLimit_le _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => hEmbeddedNodesInjective h]
    calc ∑ v, dist (z (intLiftPoints P c v)) (nodeValues3 (intLiftPoints P c v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [hz, hNodeValuesEq]; exact hCover18 v E hE
      _ = k * e₁ := by simp
  have hF₁ : (w.core P).shiftIncrement F₁ = lo.toNNReal • partitionValue (w.A.res P) Y := by
    rw [hExpansion9, Core.shift_increment_smul, Core.pushforward_partition_element _ shiftWitness]
  have hExtendedFiberLimitDist : dist (supportFiberLimit (P : ℕ) (Finset.univ.image (liftPointsWithLast P c v')) updatedZ OnePoint.infty)
      (supportFiberLimit (P : ℕ) (Finset.univ.image (liftPointsWithLast P c v')) nodeValues2 OnePoint.infty) ≤ k * e₁ + 3 := by
    refine (dist_supportFiberLimit_le _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => hExtendedNodesInjective h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (updatedZ (liftPointsWithLast P c v' v.castSucc)) (nodeValues2 (liftPointsWithLast P c v' v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [hzV, hCastSuccValuesEq, h2, hNodeValuesEq]; exact hCover18 v E hE
        _ = k * e₁ := by simp
    · rw [hzV, h5]
      simp only [hExtended, liftPointsWithLast, Fin.lastCases_last, hInvEmbeddingExtraPoint, Function.update_self]
      rw [hF₁]; exact hy
  have hNodeNormBound : ∀ u, norm2 (extendByZeroAtInfinity2 x u) ≤ scale12 * T := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [extendByZeroAtInfinity2, OnePoint.elim_infty]; rw [norm2, dist_self]; positivity
    | coe a => exact hx0 _
  have hSqrtTwoTLeT : √(2 * T) ≤ T := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith only [hT]
  have hNormFOneLeLoMulT : norm2 F₁ ≤ lo * T := by
    rw [hExpansion9, normOf_smul, Real.coe_toNNReal _ (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    calc norm2 (partitionValue (w.core P).W' Y) = √(norm2 (partitionValue (w.core P).W' Y) ^ 2) := (Real.sqrt_sq (normOf_nonneg _)).symm
      _ = √(AuxiliaryTheory.PrimeCoordinates.H Y) := by rw [normFromZero_partitionElement_sq shiftWitness]
      _ ≤ √(2 * T) := Real.sqrt_le_sqrt hShiftWitness
      _ ≤ T := hSqrtTwoTLeT
  have hInterpNormBound : norm2 (fibreInterp (P : ℕ) nodeSet (extendByZeroAtInfinity2 x) OnePoint.infty) ≤ k * (scale12 * T) := by
    refine (norm_fibreInterp_le_sum _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => hNodeNormBound u).trans ?_
    rw [hNcard, nsmul_eq_mul]
  have hUpdatedInterpNorm2 : norm2 (fibreInterp (P : ℕ) (insert extraPoint nodeSet) (Function.update (extendByZeroAtInfinity2 x) extraPoint F₁)
      OnePoint.infty) ≤ k * (scale12 * T) + lo * T := by
    refine (norm_fibreInterp_le_sum _ _ _).trans ?_
    rw [Finset.sum_insert hExtraPointNotMemNodes, Function.update_self, add_comm]
    refine add_le_add ?_ hNormFOneLeLoMulT
    refine (Finset.sum_le_card_nsmul nodeSet _ (scale12 * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact hExtraPointNotMemNodes hu)]; exact hNodeNormBound u
    · rw [hNcard, nsmul_eq_mul]
  have hInterpNormEq : norm2 (fibreInterp (P : ℕ) nodeSet (extendByZeroAtInfinity2 x) OnePoint.infty) =
      norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P c)) nodeValues3 OnePoint.infty) := by
    rw [norm_fibreInterp_eq_support, hMapNodesEqImage, hEmbeddingInfty]
  have hUpdatedInterpNorm : norm2 (fibreInterp (P : ℕ) (insert extraPoint nodeSet) (Function.update (extendByZeroAtInfinity2 x) extraPoint F₁)
      OnePoint.infty) = norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image (liftPointsWithLast P c v')) nodeValues2 OnePoint.infty) := by
    rw [norm_fibreInterp_eq_support, hMapInsertEqImage, hEmbeddingInfty]
  have hLeftFamilyEstimate := (placeSums_eq_of_support w.uniform_zilber_pink_of_reduction (σ := σ₀) (fun a => b (some (.inl a))) (fun _ => hb _)
    (fun _ => hSupportOneLtMuLtP _)).2
  have hMassNoneEq : Cone.mass2 (P : ℕ) n (b none) = totalWeight5 n (b none) := by
    have := (placeSums_eq_of_support w.uniform_zilber_pink_of_reduction (σ := Unit) (fun _ => b none) (fun _ => hb _) (fun _ => hSupportOneLtMuLtP _)).2
    simpa [coneMassSum, profileMassSum] using this
  have hAtInfty := wp OnePoint.infty
  rw [hMassNoneEq, hLeftFamilyEstimate, hNcard, hInterpNormEq, hUpdatedInterpNorm] at hAtInfty
  rw [hInterpNormEq] at hInterpNormBound
  rw [hUpdatedInterpNorm] at hUpdatedInterpNorm2
  have hUpdatedZEstimate := affine_height_le_projection_add_const updatedZ hzV
  have hZEstimate := affine_height_linear_forms_le_add_const z hz
  set A := norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image (liftPointsWithLast P c v')) updatedZ OnePoint.infty) with hA
  set A' := norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image (liftPointsWithLast P c v')) nodeValues2 OnePoint.infty) with hA'
  set B₀ := norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P c)) z OnePoint.infty) with hB₀
  set B' := norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P c)) nodeValues3 OnePoint.infty) with hB'
  have hAPrimeSubErrorLeA : A' - (k * e₁ + 3) ≤ A := by
    have := dist_triangle (supportFiberLimit (P : ℕ) (Finset.univ.image (liftPointsWithLast P c v')) nodeValues2 OnePoint.infty)
      (supportFiberLimit (P : ℕ) (Finset.univ.image (liftPointsWithLast P c v')) updatedZ OnePoint.infty) 0
    rw [dist_comm] at hExtendedFiberLimitDist
    simp only [hA, hA', norm2] at this ⊢
    linarith
  have hBZeroLeBPrimeAddError : B₀ ≤ B' + k * e₁ := by
    have := dist_triangle (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P c)) z OnePoint.infty)
      (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P c)) nodeValues3 OnePoint.infty) 0
    simp only [hB₀, hB', norm2] at this ⊢
    linarith
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hQ : 0 ≤ scale12 * T := by positivity
  have hSumLeTwiceScaledK : (k : ℝ) * (scale12 * T) + lo * T ≤ 2 * k * (scale12 * T) := by
    have : lo * T ≤ scale12 * T := mul_le_mul_of_nonneg_right (hlh.trans hhi) (by linarith)
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have hNormComparison := sq_sub_le_sq_of_close (normOf_nonneg _) (normOf_nonneg _) (by positivity) hAPrimeSubErrorLeA hUpdatedInterpNorm2
  have hCombinedEstimate := supportFiberLimit_zero2 (normOf_nonneg _) hBZeroLeBPrimeAddError hInterpNormBound (by positivity)
  have h1 : 2 * ((k : ℝ) * (scale12 * T) + lo * T) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (scale12 * T) := by
    have := mul_le_mul hSumLeTwiceScaledK hδ (by positivity) (by positivity)
    nlinarith only [this]
  have h2' : ((k : ℝ) * e₁) ^ 2 ≤ k ^ 2 * (e₁ + 3) * (scale12 * T) := by
    have hFactorLeFactorMulT : scale12 ≤ scale12 * T := by nlinarith only [hT, hScaleLarge]
    have : e₁ * e₁ ≤ (e₁ + 3) * (scale12 * T) := mul_le_mul (by linarith) (he₁.trans hFactorLeFactorMulT) he₀ (by linarith)
    have hKSqNonneg : (0 : ℝ) ≤ k ^ 2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left this hKSqNonneg]
  have h3 : 2 * ((k : ℝ) * (scale12 * T)) * (k * e₁) ≤ 2 * k ^ 2 * (e₁ + 3) * (scale12 * T) := by
    have : (k : ℝ) ^ 2 * e₁ * (scale12 * T) ≤ k ^ 2 * (e₁ + 3) * (scale12 * T) := by
      have := mul_le_mul_of_nonneg_left (by linarith : e₁ ≤ e₁ + 3) (by positivity : (0 : ℝ) ≤ k ^ 2 * (scale12 * T))
      linarith only [this]
    linarith only [this]
  have hTenMulSqTNonneg : 0 ≤ 10 * scale12 ^ 2 * T := by positivity
  have hScaledErrorNonneg : 0 ≤ (k : ℝ) ^ 2 * (e₁ + 3) * (scale12 * T) := by positivity
  unfold shearErrorBudget
  have hScaledMassSumEq : 2 * (k : ℝ) * lo * (totalWeight5 n (b none) + profileMassSum n (fun a : σ₀ => b (some (.inl a)))) =
      2 * k * lo * totalWeight5 n (b none) + 2 * k * lo * profileMassSum n (fun a : σ₀ => b (some (.inl a))) := by ring
  linarith only [hUpdatedZEstimate, hZEstimate, hNormComparison, hCombinedEstimate, hAtInfty, h1, h2', h3, hTenMulSqTNonneg, hScaledErrorNonneg, hScaledMassSumEq]

end ExtensionStepEnergy
end ZeroEstimates
