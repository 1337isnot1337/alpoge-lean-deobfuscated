/- Reading edition
Gives coordinate bounds from determinant bounds and shows, under boundedness hypotheses,
that generator derivatives and determinant ratios lie in the base field, yielding a
nontrivial derivation killing the generator system.
-/

import P.MixedShimura.G.GaussianFiltrationDerivationData
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.ResidueBox
open Matrix Complex Siegel2 Filter Topology
open Real (posLog)
open MvPolynomial (aeval)

theorem entry_bound_of_det_bound {k : Type} [Field k] (v : AbsoluteValue k ℝ) {ρ : ℕ} {P : ℝ} {A : (Fin ρ → k) → ℝ → Prop}
    (H : ∀ (r : Fin ρ → Fin ρ → k) (b : Fin ρ → ℝ), (∀ j, A (r j) (b j)) → v (Matrix.of r).det ≤ P * ∏ j, b j) (h1 : ∀ j, A (fun i => if j = i then 1 else 0) 1)
    (z : Fin ρ) {r : Fin ρ → k} {b : ℝ} (h : A r b) : v (r z) ≤ P * b := by
  have := H (Function.update (fun j i => if j = i then 1 else 0) z r) (Function.update (fun _ => 1) z b) fun j => by
    by_cases e : j = z
    · rw [e, Function.update_self, Function.update_self]; exact h
    · rw [Function.update_of_ne e, Function.update_of_ne e]; exact h1 j
  rw [Finset.prod_update_of_mem (Finset.mem_univ z), Finset.prod_const_one, mul_one] at this
  have e : ((1 : Matrix (Fin ρ) (Fin ρ) k).updateRow z r).det = r z := by
    rw [← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one]
    rfl
  exact e ▸ this
theorem bounds_by_pow_mul_cube {E P a b f : ℝ} {n n' : ℕ} (hE : 1 ≤ E) (hP : 1 ≤ P * 1) (hf : f ≤ P * 1) (ha : a ≤ P * max 1 f ^ 2)
    (hb : b ≤ E ^ n) (hn : n ≤ n') : a ≤ E ^ n' * P ^ 3 ∧ b ≤ E ^ n' * P ^ 3 ∧ 1 ≤ E ^ (n' + 1) * P ^ 3 := by
  rw [mul_one] at hP hf
  have hOneLePCube : 1 ≤ P ^ 3 := one_le_pow₀ hP
  refine ⟨ha.trans (le_trans ?_ (le_mul_of_one_le_left (by linarith) (one_le_pow₀ hE))),
    (hb.trans (pow_le_pow_right₀ hE hn)).trans (le_mul_of_one_le_right (by positivity) hOneLePCube),
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hE) hOneLePCube⟩
  rw [pow_succ' P 2]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (max_le hP hf) 2) (by linarith)

namespace GaussianFiltrationData
variable {S : UltraHeightData} {O C X : Type} [Fintype O] [Fintype C] [Fintype X] {D : GaussianFiltrationData S O C X}
theorem withinBounds.corrected_derivative_eq_of_nonzero (hD : D.withinBounds) (δ : D.BaseDerivation) (h : ∀ o b, δ (D.SampleDomain δ o b) = 0) (χ : X) {c : O → C}
    (hc : ∀ o, D.x o (c o) 0 ≠ 0) : D.correctedLogDerivative δ χ = δ (D.germ_log_derivative δ (D.weighted_monomial χ c)) - ∑ o, D.e χ o * D.evalCorrectionPolynomial δ o (c o) := by
  rw [hD.log_derivative_padded_tensor δ χ hc, map_add, map_sum, correctedLogDerivative]
  simp only [interpolationSum, hD.hSum8 δ h _ _ (hc _), mul_sub, Finset.sum_sub_distrib]
  ring

theorem withinBounds.corrected_derivative_mem_base_field (hD : D.withinBounds) [Nonempty C] (h0 : GlobalSections2) (hGlobal3 : DerivationHeightStatement) {ρ : ℕ} (hTrdeg3 : Algebra.trdeg D.k₀ D.K = ρ)
    (δ : Fin ρ → D.BaseDerivation) (hK : ∀ i, ∀ a ∈ D.K, δ i a ∈ D.K) (J : Fin ρ → O × C) (z : Fin ρ)
    (hIndexJ : ∀ i j, D.SampleDomain (δ i) (J j).1 (J j).2 = if j = i then 1 else 0) (hOmegaEq11 : ∀ o b, D.SampleDomain (δ z) o b ∈ D.k₀) (χ : X) :
    D.correctedLogDerivative (δ z) χ ∈ D.k₀ := by
  classical
  have lm : ∀ c, weightGapBound S (D.weighted_monomial χ c) ∈ D.K := fun c => extended_generator_mem_field (φ := Empty.elim) (fun f => f.elim) (.inr (.inl (χ, c)))
  have hPencilMemK : ∀ c, D.germ_log_derivative (δ z) (D.weighted_monomial χ c) ∈ D.K := fun c => mul_mem (inv_mem (lm c)) (hK _ _ (lm c))
  choose φ hφ using fun c => hD.rep (hPencilMemK c)
  have hφ' : ∀ c, weightGapBound S (φ c) ∈ D.K := fun c => (hφ c).symm ▸ hPencilMemK c
  obtain ⟨d, ω, hd, hω⟩ := hD.exists_derivative_representatives δ hK hφ'
  obtain ⟨P, hP⟩ : ∃ P : (O → C) → MvPolynomial (O × Option (Fin 4 × C)) ℚ, ∀ c,
    P c = -∑ o, D.e χ o * MvPolynomial.rename (Prod.mk o) (D.W (c o)) := ⟨_, fun _ => rfl⟩
  choose n Q hn using fun c => aeval_le_pow_bound (P c)
  let offsetSum : (O → C) → IsRealValued S := fun c => d z (.inr (.inr c)) +
    aeval (fun p : O × _ => thetaPolynomialInputs D.ζ D.u (ω z p.1) (fun c' => D.x p.1 c' / D.x p.1 (c p.1)) p.2) (P c)
  have hy : ∀ c, (∀ o, D.x o (c o) 0 ≠ 0) → weightGapBound S (offsetSum c) = D.correctedLogDerivative (δ z) χ := fun c hc => by
    rw [hD.corrected_derivative_eq_of_nonzero _ (fun o b => derivation_eq_zero_of_mem_base_field _ (hOmegaEq11 o b)) χ hc, map_add, hd, map_aeval_rat2, hP, map_neg, map_sum, ← hφ, sub_eq_add_neg]
    refine congrArg (fun y => _ + -y) (Finset.sum_congr rfl fun o _ => ?_)
    rw [map_mul, map_intCast, MvPolynomial.aeval_rename, evalCorrectionPolynomial, ← funext (hω z o), ← map_embedding_eq (weightGapBound S) toGerm_inv]
    rfl
  have c0 : ∀ o, D.x o (D.c₀ o) 0 ≠ 0 := fun o => by rw [hD.one]; exact one_ne_zero
  have key := hD.use h0 hGlobal3 hTrdeg3 δ hφ' hd hω
    (Sum.elim (fun p : O × _ => thetaPolynomialInputs D.ζ D.u (ω z p.1) D.u p.2) fun q : Finset.univ.biUnion Q => algebraMap ℚ _ q.1) (by
      rintro (⟨o, i⟩ | q)
      · exact embedding_forall_of_components (fun z => weightGapBound S z ∈ D.k₀) hD.constantLift.1 (fun c => ⟨hD.constantLift.2 c, inv_mem (hD.constantLift.2 c)⟩)
          (fun b => (hω z o b).symm ▸ hOmegaEq11 o b) hD.constantLift.2 i
      · exact ((weightGapBound S).map_rat_algebraMap q.1).symm ▸ rat_algebra_map_mem_base_field q.1) 3 (Finset.univ.sup n + 1) (by norm_num) (offsetSum D.c₀) 1 ?_
  · rwa [map_one, div_one, hy _ c0] at key
  have e1 : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ c, (∀ o, D.x o (c o) 0 ≠ 0) → offsetSum D.c₀ m = offsetSum c m :=
    eventually_all.2 fun c => eventually_imp_distrib_left.2 fun hc => toGerm_eq_iff.1 ((hy _ c0).trans (hy c hc).symm)
  have e2 : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ c, φ c m = ((D.weighted_monomial χ c)⁻¹ * d z (.inr (.inl (χ, c)))) m :=
    eventually_all.2 fun c => toGerm_eq_iff.1 (by rw [hφ, map_mul, toGerm_inv, hd]; rfl)
  have hEventuallyDelta : ∀ᶠ m in (S.𝒰 : Filter ℕ), ∀ j i, ω i (J j).1 (J j).2 m = (if j = i then 1 else 0 : IsRealValued S) m :=
    eventually_all.2 fun j => eventually_all.2 fun i => toGerm_eq_iff.1 (by rw [hω, hIndexJ, apply_ite (weightGapBound S), map_one, map_zero])
  filter_upwards [e1, e2, hEventuallyDelta] with m e1 e2 hEventuallyDelta
  refine ⟨one_ne_zero, fun v c E R hc hE ht H => ?_⟩
  have h1 : ∀ j, IsAdmissibleDerivativeRow v (fun i o e => ω i o e m) (D.weightedColumnBlocks φ · m) (fun i j => d i j m) c (fun i => if j = i then 1 else 0) 1 :=
    fun j => ⟨le_rfl, .inl ⟨(J j).1, (J j).2, funext fun i => ((hEventuallyDelta j i).trans (ite_apply _ _ _ _)).symm⟩⟩
  have a1 := entry_bound_of_det_bound v H h1 z (h1 z)
  have a2 := entry_bound_of_det_bound v H h1 z ⟨le_rfl, .inr (.inl ⟨χ, rfl⟩)⟩
  have a3 := entry_bound_of_det_bound v H h1 z ⟨one_le_pow₀ (le_max_left _ _), .inr (.inr ⟨c, rfl, le_rfl⟩)⟩
  have hEvalAtM := hn c (S.k m) v E
    (fun p : O × _ => thetaPolynomialInputs D.ζ D.u (ω z p.1) (fun c' => D.x p.1 c' / D.x p.1 (c p.1)) p.2 m) hE
    (fun p => embedding_forall_of_components (fun z : IsRealValued S => v (z m) ≤ E) (ht (.inl (p.1, none)))
      (fun e => ⟨ht (.inl (p.1, some (0, e))), ht (.inl (p.1, some (1, e)))⟩) (fun e => ht (.inl (p.1, some (2, e))))
      (fun c' => ((hc p.1).2 c').trans hE.1) p.2)
    fun q hq => ht (.inr ⟨q, Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, hq⟩⟩)
  obtain ⟨entryIndex, hEntryMem, hEntryBound⟩ := bounds_by_pow_mul_cube hE.1 ((map_one v).ge.trans ((congrArg v (if_pos rfl)).ge.trans a1))
    ((congrArg v (e2 c)).le.trans a2) a3 hEvalAtM (Finset.le_sup (Finset.mem_univ c))
  refine ⟨?_, (map_one v).le.trans hEntryBound⟩
  rw [e1 c fun o => hD.nz _ _ _ _ (hc o).1, pow_succ', mul_assoc]
  exact hE.add entryIndex ((congrArg v (map_aeval_rat2 (Pi.evalRingHom (fun m => S.k m) m) _ _)).le.trans hEntryMem)

theorem withinBounds.det_ratio_mem_base_field (hD : D.withinBounds) [Nonempty C] (h0 : GlobalSections2) (hGlobal3 : DerivationHeightStatement) {ρ : ℕ} (hTrdeg3 : Algebra.trdeg D.k₀ D.K = ρ)
    (δ : Fin ρ → D.BaseDerivation) (hK : ∀ i, ∀ a ∈ D.K, δ i a ∈ D.K) {Ω : O × C → Fin ρ → S.G} {L : X → Fin ρ → S.G}
    (hOmegaEq11 : ∀ p i, Ω p i = D.SampleDomain (δ i) p.1 p.2) (hL : ∀ χ i, L χ i = D.germ_log_derivative (δ i) (D.l χ)) (I I' : Fin ρ → (O × C) ⊕ X)
    (h : ∀ j, ((I j).isLeft = true ↔ (j : ℕ) < (Matrix.of Ω).rank) ∧ ((I' j).isLeft = true ↔ (j : ℕ) < (Matrix.of Ω).rank)) :
    (Matrix.of fun j => Sum.elim Ω L (I j)).det / (Matrix.of fun j => Sum.elim Ω L (I' j)).det ∈ D.k₀ := by
  classical
  obtain ⟨d, ω, hd, hω⟩ := hD.exists_derivative_representatives δ hK (φ := Empty.elim) fun f => f.elim
  obtain ⟨𝒟, -, hFirstCond⟩ := hD.hFirstCond
  let rr : (O → C) → (O × C) ⊕ X → Fin ρ → IsRealValued S := fun c =>
    Sum.elim (fun p i => ω i p.1 p.2) fun χ i => (D.weighted_monomial χ c)⁻¹ * d i (.inr (.inl (χ, c)))
  have key : ∀ I : Fin ρ → (O × C) ⊕ X, (∀ j : Fin ρ, (j : ℕ) < (Matrix.of Ω).rank → (I j).isLeft = true) →
      (Matrix.of fun j => Sum.elim Ω L (I j)).det ≠ 0 → ∀ c, (∀ o, D.x o (c o) 0 ≠ 0) →
      weightGapBound S (Matrix.of fun j => rr c (I j)).det = (Matrix.of fun j => Sum.elim Ω L (I j)).det := fun I hI hIndexExtra c hc => by
    have r1 : ∀ p, (fun i => weightGapBound S (rr c (.inl p) i)) = Ω p := fun p => funext fun i => (hω i _ _).trans (hOmegaEq11 p i).symm
    refine ((weightGapBound S).map_det _).trans (det_eq_of_rows_mod_subspace ((Matrix.rank_le_card_width (Matrix.of Ω)).trans (Fintype.card_fin ρ).le) (Submodule.span _ (Set.range Ω))
      (Matrix.rank_eq_finrank_span_row (Matrix.of Ω)).symm _ (fun j i => weightGapBound S (rr c (I j) i)) (fun j hj => ?_)
      (fun j => ?_) hIndexExtra)
    · obtain ⟨p, e⟩ := Sum.isLeft_iff.1 (hI j hj)
      rw [e]
      exact ⟨Submodule.subset_span ⟨p, rfl⟩, r1 p⟩
    · rcases I j with p | χ
      · exact (sub_eq_zero.2 (r1 p)).symm ▸ zero_mem _
      · have : (fun i => weightGapBound S (rr c (.inr χ) i)) - L χ =
            ∑ o, ∑ b, (D.e χ o * ((weightGapBound S (D.x o (c o)))⁻¹ * 𝒟 o (c o) b)) • Ω (o, b) := funext fun i => by
          have e : weightGapBound S (rr c (.inr χ) i) = D.germ_log_derivative (δ i) (D.weighted_monomial χ c) := (map_mul _ _ _).trans (by rw [toGerm_inv, hd]; rfl)
          rw [Pi.sub_apply, e, hD.log_derivative_padded_tensor _ χ hc, hL, add_sub_cancel_left]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hOmegaEq11, germ_log_derivative, hFirstCond, Finset.mul_sum, mul_assoc]
        exact this.symm ▸ sum_mem fun o _ => sum_mem fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  by_cases n1 : (Matrix.of fun j => Sum.elim Ω L (I j)).det = 0
  · rw [n1, zero_div]; exact zero_mem _
  by_cases hSecondPos2 : (Matrix.of fun j => Sum.elim Ω L (I' j)).det = 0
  · rw [hSecondPos2, div_zero]; exact zero_mem _
  have c0 : ∀ o, D.x o (D.c₀ o) 0 ≠ 0 := fun o => by rw [hD.one]; exact one_ne_zero
  have hDetEqI := key I (fun j => (h j).1.2) n1
  have hDetEqIAlt := key I' (fun j => (h j).2.2) hSecondPos2
  rw [← hDetEqI _ c0, ← hDetEqIAlt _ c0]
  refine hD.use h0 hGlobal3 hTrdeg3 δ (fun f => f.elim) hd hω Empty.elim (fun f => f.elim) 1 0 one_pos _ _ ?_
  filter_upwards [toGerm_ne_zero_iff.1 ((hDetEqIAlt _ c0).trans_ne hSecondPos2),
    eventually_all.2 fun c => eventually_imp_distrib_left.2 fun hc => toGerm_eq_iff.1 ((hDetEqI _ c0).trans (hDetEqI c hc).symm),
    eventually_all.2 fun c => eventually_imp_distrib_left.2 fun hc => toGerm_eq_iff.1 ((hDetEqIAlt _ c0).trans (hDetEqIAlt c hc).symm)]
    with m e0 e1 e2
  refine ⟨e0, fun v c E P hc _ _ H => ?_⟩
  have fin : ∀ I : Fin ρ → (O × C) ⊕ X, v ((Matrix.of fun j => rr c (I j)).det m) ≤ E ^ 0 * P ^ 1 := fun I => by
    refine (congrArg v ((Pi.evalRingHom (fun m => S.k m) m).map_det _)).le.trans
      ((H (fun j i => rr c (I j) i m) (fun _ => 1) fun j => ⟨le_rfl, ?_⟩).trans (by simp))
    rcases I j with p | χ
    · exact .inl ⟨p.1, p.2, rfl⟩
    · exact .inr (.inl ⟨χ, rfl⟩)
  rw [e1 c fun o => hD.nz _ _ _ _ (hc o).1, e2 c fun o => hD.nz _ _ _ _ (hc o).1]
  exact ⟨fin I, fin I'⟩

theorem withinBounds.exists_nonzero_compatible_derivation (hD : D.withinBounds) [Nonempty C] (h0 : GlobalSections2) (hGlobal3 : DerivationHeightStatement) (hTransfer43 : DeterminantRatioDichotomy) :
    ∃ δ : D.BaseDerivation, (∃ j, δ (D.gen j) ≠ 0) ∧ (∀ o b, δ (D.SampleDomain δ o b) = 0) ∧ ∀ χ, δ (D.correctedLogDerivative δ χ) = 0 := by
  classical
  obtain ⟨ρ, I, δ, tr, hI, hK, hz⟩ := right_independent_of_basis_change (F := D.k₀) D.gen
  have hρ : 0 < ρ := Nat.pos_of_ne_zero fun e => by
    obtain ⟨p | χ, h⟩ := hD.pos
    · exact h (hD.alg _ (hz e (.inl p)))
    · exact h (hD.alg _ (hz e (.inr χ)))
  obtain ⟨𝒟, hDataCond, hFirstCond⟩ := hD.hFirstCond
  obtain ⟨Ω, hOmegaEq11⟩ : ∃ Ω : O × C → Fin ρ → S.G, ∀ p i, Ω p i = D.SampleDomain (δ i) p.1 p.2 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : X → Fin ρ → S.G, ∀ χ i, L χ i = D.germ_log_derivative (δ i) (D.l χ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨linearCombination, hcb⟩ : ∃ linearCombination : (Fin ρ → S.G) → D.BaseDerivation, ∀ x a, linearCombination x a = (fun i => δ i a) ⬝ᵥ x := ⟨_, fun x => sum_smul_derivation_apply_eq_dot_product x δ⟩
  have hPointDot : ∀ x o b, D.SampleDomain (linearCombination x) o b = Ω (o, b) ⬝ᵥ x := fun x o b => by
    simp only [SampleDomain, hcb, dotProduct, hOmegaEq11, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hPencilDot : ∀ x χ, D.germ_log_derivative (linearCombination x) (D.l χ) = L χ ⬝ᵥ x := fun x χ => by
    simp only [germ_log_derivative, hcb, dotProduct, hL, Finset.mul_sum, mul_assoc]
  have inj : ∀ x, (∀ j, linearCombination x (D.gen j) = 0) → x = 0 := fun x h => funext fun j => by
    have := h (I j)
    rw [hcb] at this
    simpa [dotProduct, hI] using this
  have hPointZeroImpEvalZero : ∀ δ : D.BaseDerivation, (∀ o b, D.SampleDomain δ o b = 0) → ∀ o c, δ (weightGapBound S (D.x o c)) = 0 := fun δ h o c => by
    simp only [hFirstCond, h, mul_zero, Finset.sum_const_zero]
  have hEvalZeroImpPointZero : ∀ δ : D.BaseDerivation, (∀ o c, δ (weightGapBound S (D.x o c)) = 0) → ∀ o b, D.SampleDomain δ o b = 0 := fun δ h o b => by
    simp only [SampleDomain, h, mul_zero, Finset.sum_const_zero]
  have rk : (Matrix.of (Sum.elim Ω L)).rank = ρ := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x hx => inj x ?_),
      Module.finrank_fin_fun]
    rintro (p | χ)
    · exact hPointZeroImpEvalZero _ (fun o b => (hPointDot x o b).trans (congrFun hx (.inl (o, b)))) _ _
    · exact (mul_eq_zero.1 ((hPencilDot x χ).trans (congrFun hx (.inr χ)))).resolve_left
        (inv_ne_zero (toGerm_ne_zero_iff.2 (.of_forall (hD.lNe χ))))
  obtain ⟨x, x0, x1, hXConclusion⟩ | ⟨Y, J, hYProp7, y2⟩ := hTransfer43 S.G D.k₀ ρ _ _ _ Ω L rfl rk hρ (hD.det_ratio_mem_base_field h0 hGlobal3 tr δ hK hOmegaEq11 hL)
  · have a1 : ∀ o b, D.SampleDomain (linearCombination x) o b = 0 := fun o b => (hPointDot x o b).trans (x1 _)
    refine ⟨linearCombination x, not_forall.1 fun h => x0 (inj x h), fun o b => by rw [a1, map_zero], fun χ => ?_⟩
    rw [correctedLogDerivative, hPencilDot, derivation_eq_zero_of_mem_base_field _ (hXConclusion χ), zero_sub, map_neg, map_sum, neg_eq_zero]
    refine Finset.sum_eq_zero fun o _ => ?_
    rw [interpolationSum, evalCorrectionPolynomial, derivation_aeval_eq_zero _ _ (embedding_forall_of_components (fun z => linearCombination x z = 0) (derivation_eq_zero_of_mem_base_field _ hD.constantLift.1)
      (fun c => ⟨derivation_eq_zero_of_mem_base_field _ (hD.constantLift.2 c), derivation_eq_zero_of_mem_base_field _ (inv_mem (hD.constantLift.2 c))⟩) (fun b => by rw [a1, map_zero]) fun c => by
        rw [toGerm_div, Derivation.leibniz_div, hPointZeroImpEvalZero _ a1, hPointZeroImpEvalZero _ a1, smul_zero, smul_zero, sub_zero, smul_zero])
      fun q => derivation_eq_zero_of_mem_base_field _ (rat_algebra_map_mem_base_field q), mul_zero]
  · have a1 : ∀ i o b, D.SampleDomain (linearCombination fun j => Y j i) o b ∈ D.k₀ := fun i o b => (hPointDot _ o b).symm ▸ y2 (o, b) i
    have a2 : ∀ i j, D.SampleDomain (linearCombination fun j => Y j i) (J j).1 (J j).2 = if j = i then 1 else 0 := fun i j =>
      (hPointDot _ _ _).trans (congrFun (congrFun hYProp7 j) i)
    have a3 : ∀ i j, Y j i ∈ D.K := fun i => mem_of_dot_products_mem_of_trivial_kernel D.K (fun (p : O × C) i => δ i (weightGapBound S (D.x p.1 p.2)))
      (fun p i => hK i _ (gen_mem_field (.inl p))) (fun x hx => by
        have : (Matrix.of fun j => Ω (J j)) *ᵥ x = 0 := funext fun j =>
          (hPointDot x _ _).symm.trans (hEvalZeroImpPointZero _ (fun o c => (hcb x _).trans (hx (o, c))) _ _)
        rw [← Matrix.one_mulVec x, ← mul_eq_one_comm.1 hYProp7, ← Matrix.mulVec_mulVec, this, Matrix.mulVec_zero])
      (fun j => Y j i) fun p => by
        rw [← hcb, hFirstCond]
        exact sum_mem fun b _ => mul_mem (hDataCond _ _ _) (D.K.algebraMap_mem ⟨_, a1 i _ b⟩)
    refine ⟨linearCombination fun j => Y j ⟨0, hρ⟩, not_forall.1 fun h => ?_, fun o b => derivation_eq_zero_of_mem_base_field _ (a1 _ o b), fun χ => derivation_eq_zero_of_mem_base_field _
      (hD.corrected_derivative_mem_base_field h0 hGlobal3 tr (fun i => linearCombination fun j => Y j i) (fun i a ha => ?_) J ⟨0, hρ⟩ a2 (a1 _) χ)⟩
    · have := a2 ⟨0, hρ⟩ ⟨0, hρ⟩
      rw [hEvalZeroImpPointZero _ fun o c => h (.inl (o, c)), if_pos rfl] at this
      exact zero_ne_one this
    · rw [hcb]
      exact sum_mem fun j _ => mul_mem (hK j a ha) (a3 i j)
end GaussianFiltrationData

end MixedShimura2.Special2.ResidueBox
