/- Reading edition
Builds auxiliary weights and index chains to show shearing one box coordinate by a power
of the convolution factor leaves projected images unchanged, assuming interlacing weight
tails and forward chain hypotheses.
-/

module

public import P.Auxiliary.C.ChainMoveDistanceBounds
public import P.Auxiliary.S.ShearMatricesAndValuationCancellation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleChainCancellation
open GrowthScale HeightModel TransvectionCancel L2

variable {R : GrowthScale} {W : HeightModel R} {w : ℕ → Fin R.n → ℝ≥0}

theorem cancels_on_steps_chain_pow_and_neg (hw : ∀ i, InterlacingTails (w (i + 1)) (w i)) {σ : Type} [Fintype σ]
    [DecidableEq σ] {𝔭 : Place2} {s : σ → ℕ → ℝ} {a : σ × Fin R.n → ℝ≥0} {𝔖 r z}
    (hl : W.ForwardChain 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = w (r - k)) (k : ℕ) (hk : k < r) :
    CancelsOnSteps W 𝔭 s a (e 0) (e (k + 1)) (𝔭.convolveMatrix ^ (k + 1)) ∧
      CancelsOnSteps W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.convolveMatrix ^ (k + 1)) := by
  have step : ∀ j < r, CancelsOnSteps W 𝔭 s a (e j) (e (j + 1)) 𝔭.convolveMatrix ∧
      CancelsOnSteps W 𝔭 s a (e j) (e (j + 1)) (-𝔭.convolveMatrix) := fun j hj => by
    have hi := hw (r - (j + 1))
    rw [show r - (j + 1) + 1 = r - j by omega, ← ha j hj.le, ← ha _ hj] at hi
    exact cancels_on_steps_of_step_data hs (he j _ (by omega) hj) (by rw [hz j hj.le, hz _ hj]; exact (hl.2 j hj).1)
      (by rw [hz j hj.le, hz _ hj]; exact (hl.2 j hj).2) hi
  induction k with
  | zero => simpa using step 0 hk
  | succ k ih =>
    obtain ⟨hu, hu'⟩ := ih (by omega)
    obtain ⟨vNext, hv'⟩ := step (k + 1) hk
    have h0 := he 0 (k + 1) (by omega) (by omega)
    have h1 := he (k + 1) (k + 2) (by omega) hk
    have h2 := he 0 (k + 2) (by omega) hk
    exact ⟨by simpa [← pow_succ] using CancelsOnSteps.dual_cover_package h0 h1 h2 hu hu' vNext hv',
      by simpa [← pow_succ] using CancelsOnSteps.dual_cover_package h0 h1 h2 hu hu' hv' (by rwa [neg_neg])⟩

def pairWeights {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 :=
  w (![r, 0] p.1) p.2

private def chainIndex {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def chainWeights {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) {m : ℕ} (l : Fin m)
    (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then w (r - q.2) p.2 else 0

private def endpointWeights {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) :
    ℝ≥0 :=
  p.1.elim (fun α => pairWeights w r (α, p.2)) 0

private def chainScales (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem chainScales_mem {𝔭 : Place2} {𝔖 r z} (hl : W.ForwardChain 𝔭 𝔖 r z) (m : ℕ) :
    ∀ δ, chainScales z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 (Nat.zero_le _)).1, (hl.1 r le_rfl).1]
  · exact (hl.1 q.2 q.2.2.le).1

private theorem cancelsOnSteps_chain (hw : ∀ i, InterlacingTails (w (i + 1)) (w i)) {𝔭 : Place2} {𝔖 r z}
    (hr : 0 < r) (hl : W.ForwardChain 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    CancelsOnSteps W 𝔭 (chainScales z r m) (endpointWeights w r m + chainWeights w r l) (.inl 0) (.inl 1) (𝔭.convolveMatrix ^ r) := by
  have he : ∀ k k', k < k' → k' ≤ r → chainIndex r l k ≠ chainIndex r l k' := fun k k' _ _ => by
    unfold chainIndex; split_ifs <;> simp <;> omega
  have key := cancels_on_steps_chain_pow_and_neg (a := endpointWeights w r m + chainWeights w r l) hw hl (chainScales_mem hl m) (chainIndex r l)
    he
    (fun k hk => by unfold chainIndex; split_ifs <;> simp [chainScales, *]; congr; omega)
    (fun k hk => by
      funext j; unfold chainIndex
      by_cases hkReal : k = 0
      · simp [hkReal, endpointWeights, chainWeights, pairWeights]
      by_cases hLt6 : k < r
      · simp [hkReal, hLt6, endpointWeights, chainWeights]
      obtain rfl : k = r := by omega
      simp [endpointWeights, chainWeights, pairWeights, hr.ne'])
    (r - 1) (by omega)
  rw [Nat.sub_add_cancel hr] at key
  simpa [chainIndex, hr.ne'] using key.1

private theorem gram_chainWeights {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → IntegerProcess} (h : StructuralData R Z)
    (l l' : Fin m) : pairing2 (W.K Z (chainWeights w r l)) (W.K Z (chainWeights w r l')) = if l = l' then
      ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
        (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.gram_combination_eq_sum h, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [chainWeights, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, NNReal.coe_zero, zero_mul,
    Finset.sum_const_zero, zero_add]
  split_ifs with hll
  · subst hll
    rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero
      fun j _ => Finset.sum_eq_zero fun j' _ => ?_
    by_cases hb : b = l
    · subst hb; simp [hll]
    · simp [hb]

private theorem K_endpointWeights {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → IntegerProcess} (h : StructuralData R Z) :
    W.K Z (endpointWeights w r m) = W.K (Z ∘ .inl) (pairWeights w r) := by
  rw [W.combination_comp_embedding Z Function.Embedding.inl (endpointWeights w r m) h.1 h.2]
  · rfl
  · rintro ⟨α | q, j⟩ hp
    · exact absurd ⟨α, rfl⟩ hp
    · rfl

theorem jointBoxLaw_shear_invariant (hw : ∀ i, InterlacingTails (w (i + 1)) (w i)) {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) {𝔖}
    (hc : W.DefectFreeFamilies 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.ForwardChain 𝔭 𝔖 r z) {Z Y : IntegerProcess}
    (h : R.JointBoxLaw ![Z, Y] ![z 0, z r]) :
    R.JointBoxLaw ![Z + (𝔭.convolveMatrix ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (pairWeights w r)) = W.ν 𝔭 (W.K ![Z + (𝔭.convolveMatrix ^ r) • Y, Y] (pairWeights w r)) := by
  have hExistsV : ∀ m : ℕ, ∃ V : Fin m × Fin r → IntegerProcess,
      R.JointBoxLaw (Sum.elim ![Z, Y] V) (chainScales z r m) ∧
      (R.JointBoxLaw ![Z + (𝔭.convolveMatrix ^ r) • Y, Y] ![z 0, z r] →
        R.JointBoxLaw (Sum.elim ![Z + (𝔭.convolveMatrix ^ r) • Y, Y] V) (chainScales z r m)) := by
    intro m
    obtain ⟨V, -, -, hV⟩ := R.exists_independent_box_extension h.1 (w := fun q : Fin m × Fin r => z q.2)
      fun q => (hl.1 q.2 q.2.2.le).2
    refine ⟨V, hV (fun γ _ v => v γ) ![z 0, z r] h, fun h' => ?_⟩
    have hf : (fun (γ : Fin 2) i ω => ![Z i ω + 𝔭.convolveMatrix i ^ r * Y i ω, Y i ω] γ) =
        ![Z + (𝔭.convolveMatrix ^ r) • Y, Y] := by
      funext γ i ω; fin_cases γ <;> simp
    have := hV (fun γ i v => ![v 0 + 𝔭.convolveMatrix i ^ r * v 1, v 1] γ) ![z 0, z r] (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hf]; exact h')
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rwa [hf] at this
  have hProcProp : ∀ {m : ℕ} (V : Fin m × Fin r → IntegerProcess),
      shearMatrix (.inl 0) (.inl 1) (𝔭.convolveMatrix ^ r) (Sum.elim ![Z, Y] V) =
        Sum.elim ![Z + (𝔭.convolveMatrix ^ r) • Y, Y] V := by
    intro m V
    funext α
    rcases α with α | q
    · fin_cases α <;> simp [shearMatrix, Function.update]
    · simp [shearMatrix]
  have hRelShift : R.JointBoxLaw ![Z + (𝔭.convolveMatrix ^ r) • Y, Y] ![z 0, z r] := by
    obtain ⟨V, hV, -⟩ := hExistsV 1
    have := ((cancelsOnSteps_chain hw hr hl (m := 1) 0) _ hV).1
    rw [hProcProp] at this
    exact this.comp Function.Embedding.inl
  refine ⟨hRelShift, dist_le_zero.mp ?_⟩
  refine W.dist_map_le_of_orthogonal_shifts hWithinBounds3 _ _ 0 (√(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ))) fun m => ?_
  obtain ⟨V, hV, hV'⟩ := hExistsV m
  have hV' := hV' hRelShift
  have hF := StructuralData.of_joint_box_law hV
  have hF' := StructuralData.of_joint_box_law hV'
  refine ⟨Fin 2 ⊕ Fin m × Fin r, inferInstance, _, _, endpointWeights w r m, endpointWeights w r m,
    fun l => chainWeights w r l, fun l => chainWeights w r l, hF, hF', hc _ _ hV (chainScales_mem hl m),
    hc _ _ hV' (chainScales_mem hl m), by rw [K_endpointWeights hF]; rfl, by rw [K_endpointWeights hF']; rfl, fun l => ?_,
    fun l => ?_, fun l l' hll => ?_, fun l => ?_⟩
  · refine W.combination_congr_on_support hF hF' _ fun α hα => ?_
    rcases α with α | q
    · simp [chainWeights] at hα
    · rfl
  · beta_reduce
    calc norm2 (W.K _ (chainWeights w r l)) = √(norm2 (W.K _ (chainWeights w r l)) ^ 2) :=
          (Real.sqrt_sq dist_nonneg).symm
      _ ≤ _ := by rw [GramCone.norm_sq_eq_weighted_step_sum, gram_chainWeights hF]; simp
  · simp only [gram_chainWeights hF, hll, ite_false]
  · rw [← hProcProp, ((cancelsOnSteps_chain hw hr hl l) _ hV).2, dist_self]

theorem approxIndependent_of_tv {Z Y : IntegerProcess} (hDataZ : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.IsInverseScaleError fun i =>
      totalVariationDistance (pairConsistencyIndicator.map fun ω => (Z i ω, Y i ω)) ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map (Y i)))) :
    R.ApproxIndependent Z fun _ : Unit => Y := by
  have hCountable : ∀ {Γ : Type} [MeasurableSpace Γ] [Countable Γ] [MeasurableSingletonClass Γ]
      (f : SampleDomain → Γ), Loc f → Measurable f := fun f hf => measurable_to_countable' fun x =>
    AuxiliaryTheory.PrimeCoordinates.Locality.measurableSet_of_loc (hf.comp fun g => g = x)
  unfold GrowthScale.ApproxIndependent
  refine hi.mono (fun i => total_variation_nonneg _ _) fun i => ?_
  have hZ' := hCountable _ (hDataZ i)
  have hY' := hCountable _ (hY i)
  have hg : Measurable fun y : ℤ => fun _ : Unit => y :=
    measurable_pi_iff.mpr fun _ => measurable_id
  have e1 : pairConsistencyIndicator.map (fun ω => (Z i ω, fun _ : Unit => Y i ω)) =
      (pairConsistencyIndicator.map fun ω => (Z i ω, Y i ω)).map (Prod.map id fun y _ => y) := by
    rw [Measure.map_map (measurable_id.prodMap hg) (hZ'.prodMk hY')]; rfl
  have e2 : (pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map fun ω (_ : Unit) => Y i ω) =
      ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map (Y i))).map (Prod.map id fun y _ => y) := by
    rw [← Measure.map_prod_map _ _ measurable_id hg, Measure.map_id, Measure.map_map hg hY']; rfl
  beta_reduce
  rw [e1, e2]
  exact total_variation_map_le _ _ (Prod.map (id : ℤ → ℤ) fun (y : ℤ) (_ : Unit) => y)

theorem jointBoxLaw_pair_of_independent {X Y : IntegerProcess} {x y} (hX : R.BoxLaw X x) (hY : R.BoxLaw Y y)
    (h : R.ApproxIndependent Y fun _ : Unit => X) : R.JointBoxLaw ![X, Y] ![x, y] := by
  have hC := hX.option hY h
  let e : Fin 2 ↪ Option Unit := ⟨![some (), none], by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
  convert hC.comp e using 1 <;> funext i <;> fin_cases i <;> rfl

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.ScaleChainCancellation
