/- Reading edition
Uses weighted combinations of independent processes to show that adding a multiple of an
independent bounded process moves the rescaled point by at most a fixed multiple of
n√(nκ). The bound holds under chain and defect-free hypotheses.
-/

module

public import P.Auxiliary.H.HeightModelWeightsAndGramDistances
public import P.Auxiliary.H.HeightModelPairingDefect
import P.Auxiliary.S.ShearMatricesAndValuationCancellation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

namespace HeightModel
open GrowthScale TransvectionCancel L2
variable {R : GrowthScale} (W : HeightModel R)

private theorem exists_combination_realization {σ : Type} [Fintype σ] {Z : σ → IntegerProcess} (h : StructuralData R Z) {m : ℕ}
    (a : σ × Fin R.n → ℝ≥0)
    (b : Fin m → σ × Fin R.n → ℝ≥0) :
    ∃ (Γ : Option (Fin m) → Option (Fin m) → ℝ) (c : GramCombination W.X _ Γ),
      Set.range c.comb ⊆ Set.range (W.K Z) ∧
      c.comb (Pi.single none 1) = W.K Z a ∧ ∀ l, c.comb (Pi.single (some l) 1) = W.K Z (b l) := by
  classical
  obtain ⟨c, hc⟩ := W.exists_comb_eq_combination Z h.1 h.2
  obtain ⟨c', hc', hs⟩ := c.exists_combination_of_coefficients fun o : Option (Fin m) => o.elim a b
  refine ⟨_, c', ?_, (hs none).trans (congrFun hc a),
    fun l => (hs (some l)).trans (congrFun hc (b l))⟩
  rintro _ ⟨w, rfl⟩
  exact ⟨_, (congrFun hc _).symm.trans (hc' w).symm⟩
theorem dist_map_le_of_orthogonal_shifts {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (σ : Type) (_ : Fintype σ) (Z Z' : σ → IntegerProcess) (a a' : σ × Fin R.n → ℝ≥0)
      (b b' : Fin m → σ × Fin R.n → ℝ≥0), StructuralData R Z ∧ StructuralData R Z' ∧ W.DefectVanishesOn 𝔭 (Set.range (W.K Z)) ∧
      W.DefectVanishesOn 𝔭 (Set.range (W.K Z')) ∧ W.K Z a = x ∧ W.K Z' a' = x' ∧
      (∀ l, W.K Z (b l) = W.K Z' (b' l)) ∧
      (∀ l, norm2 (W.K Z (b l)) ≤ N) ∧ Pairwise (fun l l' => pairing2 (W.K Z (b l)) (W.K Z (b l')) = 0) ∧
      ∀ l, dist (W.ν 𝔭 (W.K Z (a + b l))) (W.ν 𝔭 (W.K Z' (a' + b' l))) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  refine W.dist_proj_le_of_flat_approx hWithinBounds3 x x' e N fun m => ?_
  obtain ⟨σ, _, Z, Z', a, a', b, b', hDataZ, hZ', hc, hc', rfl, rfl, hb, hN, ho, hd⟩ := h m
  obtain ⟨Γ, c, hGamma, hca, hcb⟩ := W.exists_combination_realization hDataZ a b
  obtain ⟨Γ', c', hGammaAux, hCAuxA, hCAuxB⟩ := W.exists_combination_realization hZ' a' b'
  refine ⟨fun l => W.K Z (b l), _, _, hc, hc', hN, ho, ⟨Γ, Γ', c, c', hGamma, hGammaAux, hca, hCAuxA,
    fun l => ⟨hcb l, (hCAuxB l).trans (hb l).symm⟩⟩, fun l => ?_⟩
  simpa only [W.combination_add hDataZ, W.combination_add hZ', hb l] using hd l
private def pairWeights (n r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := wt n (![r, 0] p.1) p.2

private theorem dist_pairWeights_zeta_le {X Y : IntegerProcess} {x y} (h : R.JointBoxLaw ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (pairWeights R.n r)) (W.ζ r X) ≤ R.n * √W.topGram := by
  have hF := StructuralData.of_joint_box_law h
  have := W.growth
  have t₀ := mul_le_mul_of_nonneg_right (wt_sub_top_quadratic_le R.n r) W.growth.le
  have t₁ := mul_le_mul_of_nonneg_right (wt_sub_top_quadratic_le R.n 0) W.growth.le
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [show W.ζ r X = _ from (W.combination_single_block hF 0 (top R.n r)).symm, W.dist_combination_sq_eq_sum hF, Fin.sum_univ_two,
    mul_pow, Real.sq_sqrt (by unfold topGram; positivity), topGram]
  simp [pairWeights, top, Finset.sum_mul, mul_assoc] at t₀ t₁ ⊢
  nlinarith [mul_nonneg (pow_nonneg (Nat.cast_nonneg R.n : (0 : ℝ) ≤ R.n) 3) W.growth.le]
private def chainIndex {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def branchWeights (n r : ℕ) {m : ℕ} (l : Fin m) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then wt n (r - q.2) p.2 else 0

private def endpointWeights (n r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => pairWeights n r (α, p.2)) 0

private def chainScales2 (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem chain_scales_mem {𝔭 : Place2} {𝔖 r z} (hl : W.ForwardChain 𝔭 𝔖 r z) (m : ℕ) :
    ∀ δ, chainScales2 z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 (Nat.zero_le r)).1, (hl.1 r le_rfl).1]
  · exact (hl.1 q.2 q.2.2.le).1
private theorem cancels_on_branch_chain {𝔭 : Place2} {𝔖 r z} (hr : 0 < r) (hl : W.ForwardChain 𝔭 𝔖 r z) {m : ℕ}
    (l : Fin m) :
    CancelsOnSteps W 𝔭 (chainScales2 z r m) (endpointWeights R.n r m + branchWeights R.n r l) (.inl 0) (.inl 1) (𝔭.convolveMatrix ^ r) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have key := TransvectionCancel.cancels_on_steps_chain_pow_and_neg (a := endpointWeights R.n (k + 1) m + branchWeights R.n (k + 1) l) hl
    (W.chain_scales_mem hl m) (chainIndex (k + 1) l) (fun _ _ _ _ e => by
      simp only [chainIndex] at e; split_ifs at e <;> (try simp_all [Fin.ext_iff]) <;> omega)
    (fun k' _ => by unfold chainIndex; split_ifs <;> simp_all [chainScales2] <;> congr 1 <;> omega)
    (fun k' _ => by
      funext j; unfold chainIndex; split_ifs <;> simp_all [endpointWeights, branchWeights, pairWeights] <;> congr 1 <;> omega)
    k k.lt_succ_self
  simpa [chainIndex] using key.1
private theorem gram_branchWeights {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → IntegerProcess} (h : StructuralData R Z) (l l' : Fin m) :
    pairing2 (W.K Z (branchWeights R.n r l)) (W.K Z (branchWeights R.n r l')) =
      if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.gram_combination_eq_sum h, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [branchWeights, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, NNReal.coe_zero, zero_mul,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single l (fun x _ hx => by simp [hx]) (by simp)]
  by_cases hll : l = l'
  · subst hll
    simp
  · simp [hll]
private theorem comb_endpointWeights {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → IntegerProcess} (h : StructuralData R Z) :
    W.K Z (endpointWeights R.n r m) = W.K (Z ∘ .inl) (pairWeights R.n r) := by
  refine (W.combination_comp_embedding Z Function.Embedding.inl _ h.1 h.2 ?_).trans rfl
  rintro ⟨α | q, j⟩ hp
  · exact absurd ⟨α, rfl⟩ hp
  · rfl
private theorem map_pairWeights_shift_eq {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) {𝔖} (hc : W.DefectFreeFamilies 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.ForwardChain 𝔭 𝔖 r z) {Z Y : IntegerProcess} (h : R.JointBoxLaw ![Z, Y] ![z 0, z r]) :
    R.JointBoxLaw ![Z + (𝔭.convolveMatrix ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (pairWeights R.n r)) = W.ν 𝔭 (W.K ![Z + (𝔭.convolveMatrix ^ r) • Y, Y] (pairWeights R.n r)) := by
  have hSumElimEq {m} (V : Fin m × Fin r → IntegerProcess) :
      TransvectionCancel.shearMatrix (.inl 0) (.inl 1) (𝔭.convolveMatrix ^ r) (Sum.elim ![Z, Y] V) =
        Sum.elim ![Z + (𝔭.convolveMatrix ^ r) • Y, Y] V := by
    ext (α | q) : 1
    · fin_cases α <;> simp [TransvectionCancel.shearMatrix]
    · simp [TransvectionCancel.shearMatrix]
  have build m : ∃ V : Fin (m + 1) × Fin r → IntegerProcess, R.JointBoxLaw (Sum.elim ![Z, Y] V) (chainScales2 z r _) ∧
      R.JointBoxLaw (Sum.elim ![Z + (𝔭.convolveMatrix ^ r) • Y, Y] V) (chainScales2 z r (m + 1)) := by
    obtain ⟨V, -, -, hV⟩ := exists_independent_box_extension h.1 (w := fun q : Fin (m + 1) × Fin r => z q.2)
      fun q => (hl.1 q.2 q.2.2.le).2
    have hV := hV (fun γ _ x => x γ) ![z 0, z r] h
    exact ⟨V, hV, hSumElimEq V ▸ (W.cancels_on_branch_chain hr hl (Fin.last m) _ hV).1⟩
  refine ⟨(build 0).choose_spec.2.comp Function.Embedding.inl, dist_le_zero.1 (W.dist_map_le_of_orthogonal_shifts hWithinBounds3 _ _ 0
    √(∑ k : Fin r, ∑ j, ∑ j', (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' *
      ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)⟩
  obtain ⟨V, hV, hV'⟩ := build m
  have hF := StructuralData.of_joint_box_law hV
  have hF' := StructuralData.of_joint_box_law hV'
  refine ⟨_, inferInstance, _, _, _, _, fun l => branchWeights R.n r l.castSucc, _, hF, hF',
    hc _ _ hV (W.chain_scales_mem hl _), hc _ _ hV' (W.chain_scales_mem hl _), W.comb_endpointWeights hF, W.comb_endpointWeights hF',
    fun l => W.combination_congr_on_support hF hF' _ fun α ⟨_, hj⟩ => by cases α; exacts [(hj rfl).elim, rfl],
    fun l => Real.le_sqrt_of_sq_le ((GramCone.norm_sq_eq_weighted_step_sum _).trans ((W.gram_branchWeights hF _ _).trans
      (if_pos rfl))).le,
    fun l l' hll => (W.gram_branchWeights hF _ _).trans (if_neg ((Fin.castSucc_injective _).ne hll)),
    fun l => ?_⟩
  rw [← hSumElimEq V, (W.cancels_on_branch_chain hr hl l.castSucc _ hV).2, dist_self]
theorem dist_map_zeta_shift_le {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) {𝔖} (hc : W.DefectFreeFamilies 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.ForwardChain 𝔭 𝔖 r z) {Z Y : IntegerProcess} (h : R.JointBoxLaw ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.convolveMatrix ^ r) • Y))) ≤ 2 * R.n * √W.topGram := by
  obtain ⟨h', he⟩ := W.map_pairWeights_shift_eq hWithinBounds3 hc hr hl h
  have := add_le_add ((W.dist_le3 𝔭 _ _ hWithinBounds3).trans ((dist_comm _ _).trans_le (W.dist_pairWeights_zeta_le h r)))
    ((W.dist_le3 𝔭 _ _ hWithinBounds3).trans (W.dist_pairWeights_zeta_le h' r))
  rw [← he] at this
  exact (dist_triangle _ _ _).trans (this.trans_eq (by ring))
private theorem indep_of_tv_bound {Z Y : IntegerProcess} (hDataZ : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.IsInverseScaleError fun i =>
      totalVariationDistance (pairConsistencyIndicator.map fun ω => (Z i ω, Y i ω)) ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map (Y i)))) :
    R.ApproxIndependent Z fun _ : Unit => Y := by
  refine IsInverseScaleError.mono hi (fun _ => total_variation_nonneg _ _) fun i => ?_
  have := total_variation_map_le (pairConsistencyIndicator.map fun ω => (Z i ω, Y i ω)) ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete
      ((measurable_of_local (hDataZ i)).prodMk (measurable_of_local (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (measurable_of_local (hY i))] at this
private theorem joint_law_of_indep {X Y : IntegerProcess} {x y} (hX : R.BoxLaw X x) (hY : R.BoxLaw Y y)
    (h : R.ApproxIndependent Y fun _ : Unit => X) : R.JointBoxLaw ![X, Y] ![x, y] := by
  have c := JointBoxLaw.option (V := fun _ : Unit => X) hX hY h
  let e : Fin 2 ↪ Option Unit :=
    ⟨![some (), none], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all⟩
  convert c.comp e using 1 <;> funext α <;> fin_cases α <;> rfl
theorem dist_map_zeta_indep_perturbation_le {𝔭 : Place2} (hWithinBounds3 : 𝔭.withinBounds R) {𝔖} (hc : W.DefectFreeFamilies 𝔭 𝔖) {r z} (hl : W.ForwardChain 𝔭 𝔖 r z)
    {Z Y : IntegerProcess} (hDataZ : R.BoxLaw Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.IsInverseScaleError fun i => totalVariationDistance (pairConsistencyIndicator.map fun ω => (Z i ω, Y i ω)) ((pairConsistencyIndicator.map (Z i)).prod (pairConsistencyIndicator.map (Y i))))
    (hb : R.ImportedBelow Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.convolveMatrix ^ r) • Y))) ≤ 4 * R.n * √W.topGram := by
  have hZLoc i : Loc (Z i) := hDataZ.1 () i
  have hEventuallyExpLe : ∀ᶠ i in (R.U : Filter ℕ),
      |((𝔭.convolveMatrix ^ r) i : ℝ)| * (Real.exp (z r i) / R.J i) ≤ 1 * Real.exp (z 0 i) / R.J i := by
    filter_upwards [TransvectionCancel.eventually_pow_mul_exp_le hl r le_rfl, tendsto_scale_atTop.eventually_ge_atTop 0]
      with i h₁ hIndexJ
    rw [Pi.pow_apply, Int.cast_pow, abs_pow,
      abs_of_nonneg (by exact_mod_cast TransvectionCancel.rank_multiplier_nonneg 𝔭 i), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h₁ hIndexJ
  have hZ' : R.BoxLaw (Z + (𝔭.convolveMatrix ^ r) • Y) (z 0) :=
    (box_indep_add_small_shift hDataZ (V := fun _ : Unit => Y) (fun _ => hY) (indep_of_tv_bound hZLoc hY hi)
      (fun i v => (𝔭.convolveMatrix ^ r) i * v ()) ⟨1, TransvectionCancel.imported_below_smul hb _ hEventuallyExpLe⟩).1
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [Nat.cast_zero, W.zeta_eq_smul_one hDataZ 0, W.zeta_eq_smul_one hZ' 0, GramCone.zero_smul', dist_self]
    positivity
  have hPairLoc : ∀ α i, Loc (![Z, Y] α i) := Fin.forall_fin_two.2 ⟨hZLoc, hY⟩
  obtain ⟨X, hX, hXRelation⟩ := remove_basic_tensor hPairLoc (hl.1 r le_rfl).2
  have hXPair : R.ApproxIndependent X ![Z, Y] := approx_indep_of_indepFun (hX.1 ()) hPairLoc hXRelation
  obtain ⟨hXY, hSumPair⟩ : R.BoxLaw (X + Y) (z r) ∧ R.ApproxIndependent (X + Y) ![Z, Y] :=
    box_indep_add_small_shift hX hPairLoc hXPair (fun _ v => v 1) ⟨1, by simpa using hb⟩
  have d₁ := W.dist_map_zeta_shift_le hWithinBounds3 hc hr hl
    (joint_law_of_indep hZ' hX (hXPair.comp (hX.1 ()) hPairLoc fun _ i v => v 0 + (𝔭.convolveMatrix ^ r) i * v 1))
  have d₂ := W.dist_map_zeta_shift_le hWithinBounds3 hc hr hl
    (joint_law_of_indep hDataZ hXY (hSumPair.comp (hXY.1 ()) hPairLoc fun _ _ v => v 0))
  rw [smul_add, ← add_assoc, add_right_comm] at d₂
  exact ((dist_triangle_right _ _ _).trans (add_le_add d₂ d₁)).trans_eq (by ring)
end HeightModel

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
