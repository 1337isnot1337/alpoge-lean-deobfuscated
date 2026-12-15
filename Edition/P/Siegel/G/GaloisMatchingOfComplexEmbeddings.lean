/- Reading edition
Shows algebraically independent elements give good extensions, twists complex embeddings
by Galois automorphisms, matches embeddings agreeing on a transcendence basis, and bounds
roots of monic polynomials by coefficients.
-/

import P.Siegel.I.IntegralClosureOfTranscendenceBasis

set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace.pairedRowProduct
open Siegel2.FrobeniusProjectiveFiltration MvPolynomial Filter Topology
open Siegel2.uniformHeightOrSubspace.encodedChartWitness

variable {σ L : Type} [Field L] [CharZero L] {T : σ → L}

theorem good_extension_of_algIndep (h : AlgebraicIndependent ℚ T) : FrobeniusProjectiveFiltration.IsSpanQuotient (baseKernel T) (polyEval2 T) :=
  has_small_quotient_of_closure h (polyEval_mem_of_gens_mem _ (var_mem_adjoin T) fun q => SubfieldClass.ratCast_mem _ q)
    fun i => Subfield.subset_closure ⟨X i, polyEval_X i⟩
theorem val_ratCast4 {F : Type} [Field F] [CharZero F] (φ : integralClosureSubring T →+* F) (q : ℚ) : val φ (q : L) = q := by
  have := val_polyEval_eq φ (C q)
  rwa [polyEval_C, polyEval_C] at this
def slotDegree {F : Type} [Field F] (φ : integralClosureSubring T →+* F) (g : L ≃ₐ[baseKernel T] L) : integralClosureSubring T →+* F :=
  φ.comp ((g : L →+* L).restrict (integralClosureSubring T) (integralClosureSubring T) fun _ hx => rational_hull_map _ (alg_equiv_fixes_var g) hx)
theorem twistedEmbedding_apply {F : Type} [Field F] (φ : integralClosureSubring T →+* F) (g : L ≃ₐ[baseKernel T] L) {a : L} (h : a ∈ integralClosureSubring T) :
    val (slotDegree φ g) a = val φ (g a) := by
  rw [val_of_cleared_denominator _ h, val_of_cleared_denominator _ (show g a ∈ integralClosureSubring T from rational_hull_map (g : L →+* L) (alg_equiv_fixes_var g) h)]; rfl

theorem exists_galois_lift (h0 : FrobeniusProjectiveFiltration.GlobalSections2) [Fintype σ] [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) {κ : Type} [Fintype κ]
    {ξ : κ → L} (hξ : ∀ k, ξ k ∈ integralClosureSubring T) (φ₀ φ₁ : integralClosureSubring T →+* ℂ) (h : ∀ i, val φ₁ (T i) = val φ₀ (T i)) :
    ∃ g : L ≃ₐ[baseKernel T] L, ∀ k, val φ₁ (g (ξ k)) = val φ₀ (ξ k) := by
  classical
  have := hT.isAlgebraic_field
  have := normal_of_alg_closure (K := baseKernel T) (L := L)
  let E := IntermediateField.adjoin (baseKernel T) (Set.range ξ)
  have : FiniteDimensional (baseKernel T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let x : κ → E := fun k => ⟨ξ k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩
  let p : (E →ₐ[baseKernel T] L) → Subspace ℚ (κ → ℚ) := fun ι =>
    LinearMap.ker (Fintype.linearCombination ℚ fun k => val φ₁ (ι (x k)) - val φ₀ (ξ k))
  have hValHom : ∀ (φ : integralClosureSubring T →+* ℂ) (c : κ → ℚ) (y : κ → L), (∀ k, y k ∈ integralClosureSubring T) →
      val φ (∑ k, (c k : L) * y k) = ∑ k, c k • val φ (y k) := fun φ c y hy => by
    rw [val_sum12 φ _ fun k _ => mul_mem (rat_mem_rational_hull T _) (hy k)]
    exact Finset.sum_congr rfl fun k _ => by rw [val_mul52 φ (rat_mem_rational_hull T _) (hy k), val_ratCast4, Rat.smul_def]
  obtain ⟨ι, hι⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := p) (Set.eq_univ_of_forall fun c => by
    set u := ∑ k, (c k : L) * ξ k with hu
    have huMem : u ∈ integralClosureSubring T := sum_mem fun k _ => mul_mem (rat_mem_rational_hull T _) (hξ k)
    let P := (minpoly (baseKernel T) u).map (algebraMap (baseKernel T) L)
    have hCoeffMem : ∀ i, P.coeff i ∈ integralClosureSubring T := fun i => by
      rw [Polynomial.coeff_map]; exact minpoly_coeff_mem2 (integralClosureSubring T) (fun g => rational_hull_map (g : L →+* L) (alg_equiv_fixes_var g) huMem) i
    have hValCoeffEq : ∀ i, val φ₁ (P.coeff i) = val φ₀ (P.coeff i) := fun i => by
      have := hCoeffMem i
      rw [Polynomial.coeff_map] at this ⊢
      obtain ⟨f, hf⟩ := (good_extension_of_algIndep hT.1).exists_preimage_of_isIntegral (mem_closure_iff_isIntegralElem.1 this)
      rw [← hf, val_polyEval_eq, val_polyEval_eq, funext h]
    obtain ⟨a, -, haRoot, va⟩ := (h0 σ L T hT ℂ).2 φ₁ P (val φ₀ u)
      ((minpoly.monic (Algebra.IsIntegral.isIntegral u)).map _) hCoeffMem (by
        have e : P.eval u = 0 := by rw [Polynomial.eval_map_algebraMap, minpoly.aeval]
        have := congrArg (val φ₀) e
        rw [Polynomial.eval_eq_sum_range, val_sum12 φ₀ _ fun i _ => mul_mem (hCoeffMem i) (pow_mem huMem i), val_zero2] at this
        rw [← this]
        exact Finset.sum_congr rfl fun i _ => by rw [hValCoeffEq, val_mul52 φ₀ (hCoeffMem i) (pow_mem huMem i), valuation_pow2 φ₀ huMem])
    obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic (R := baseKernel T) u)
      (x := a) (by rwa [Polynomial.eval_map_algebraMap] at haRoot)
    refine Set.mem_iUnion.2 ⟨FrobeniusProjectiveFiltration.project2 E g, ?_⟩
    have e : g u = ∑ k, (c k : L) * g (ξ k) := by simp [hu]
    rw [e, hValHom φ₁ c (fun k => g (ξ k)) fun k => rational_hull_map (g : L →+* L) (alg_equiv_fixes_var g) (hξ k), hu, hValHom φ₀ c _ hξ, ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at va
    simp only [← smul_sub] at va
    exact va)
  obtain ⟨g, hg⟩ := exists_algEquiv_extending E ι
  refine ⟨g, fun k => ?_⟩
  have : (Pi.single k 1 : κ → ℚ) ∈ p ι := hι ▸ Submodule.mem_top
  rw [LinearMap.mem_ker, Fintype.linearCombination_apply_single, one_smul, sub_eq_zero, ← hg] at this
  exact this

theorem continuous_ratEval (f : MvPolynomial σ ℚ) : Continuous fun w : σ → ℂ => polyEval2 w f := by
  induction f using MvPolynomial.induction_on with
  | C q => simpa using continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, polyEval_X]; exact hp.mul (continuous_apply i)
theorem norm_root_le_coeff_sum2 {p : Polynomial ℂ} (hp : p.Monic) {x : ℂ} (h : p.IsRoot x) :
    ‖x‖ ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ + 1 := by
  have := (h.norm_lt_cauchyBound hp.ne_zero).le
  rw [Polynomial.cauchyBound, hp.leadingCoeff, nnnorm_one, div_one] at this
  have b : (Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖₊ :=
    Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i => ‖p.coeff i‖₊) (fun _ _ => zero_le) hi
  simpa using NNReal.coe_le_coe.2 (this.trans (add_le_add_left b 1))

theorem exists_finite_valuation_conditions (h0 : FrobeniusProjectiveFiltration.GlobalSections2) : boundedRationalInteriorBall := by
  intro σ κ _ _ L _ _ _ T hT ξ φ₀ hξ W hW
  choose φ hφ using (h0 σ L T hT ℂ).1
  refine Filter.mem_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_
  have hLimExists : ∀ a : integralClosureSubring T, ∃ x, Tendsto (fun w => φ w a) 𝒰 (𝓝 x) := fun a => by
    obtain ⟨p, hp, e⟩ := mem_closure_iff_isIntegralElem.1 a.2
    have c : Continuous fun w : σ → ℂ => ∑ i ∈ Finset.range p.natDegree, ‖polyEval2 w (p.coeff i)‖ + 1 :=
      (continuous_finsetSum _ fun i _ => (continuous_ratEval _).norm).add continuous_const
    obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) (∑ i ∈ Finset.range p.natDegree,
      ‖polyEval2 (fun i => val φ₀ (T i)) (p.coeff i)‖ + 1 + 1)).ultrafilter_le_nhds (𝒰.map fun w => φ w a)
      (le_principal_iff.2 ((((c.tendsto _).eventually_lt_const (lt_add_one _)).filter_mono h𝒰).mono fun w hw => by
        have r := eval_specialization_eq_zero (φ w) a.2 e
        rw [funext (hφ w), val_coe, ← Polynomial.eval_map] at r
        have := norm_root_le_coeff_sum2 (hp.map _) r
        simp only [hp.natDegree_map, Polynomial.coeff_map] at this
        exact mem_closedBall_zero_iff.2 (this.trans hw.le)))
    exact ⟨x, hx⟩
  choose f hf using hLimExists
  let φ₁ : integralClosureSubring T →+* ℂ :=
    { toFun := f
      map_one' := tendsto_nhds_unique (hf 1) (by simpa using tendsto_const_nhds)
      map_zero' := tendsto_nhds_unique (hf 0) (by simpa using tendsto_const_nhds)
      map_mul' := fun a b => tendsto_nhds_unique (hf (a * b)) (by simpa using (hf a).mul (hf b))
      map_add' := fun a b => tendsto_nhds_unique (hf (a + b)) (by simpa using (hf a).add (hf b)) }
  have lim : ∀ a ∈ integralClosureSubring T, Tendsto (fun w => val (φ w) a) 𝒰 (𝓝 (val φ₁ a)) := fun a ha => by
    simp only [val_of_cleared_denominator _ ha]; exact hf _
  obtain ⟨g, hg⟩ := exists_galois_lift h0 hT hξ φ₀ φ₁ fun i => tendsto_nhds_unique (lim _ (var_mem_rational_hull T i)) (by
    simp only [hφ]; exact ((continuous_apply i).tendsto _).mono_left h𝒰)
  have : Tendsto (fun w k => val (slotDegree (φ w) g) (ξ k)) 𝒰 (𝓝 fun k => val φ₀ (ξ k)) := tendsto_pi_nhds.2 fun k => by
    simp only [twistedEmbedding_apply _ g (hξ k), ← hg]
    exact lim _ (rational_hull_map (g : L →+* L) (alg_equiv_fixes_var g) (hξ k))
  exact mem_of_superset (this hW) fun w hw => ⟨_, fun i => by rw [twistedEmbedding_apply _ g (var_mem_rational_hull T i), alg_equiv_fixes_var, hφ], hw⟩

end Siegel2.uniformHeightOrSubspace.pairedRowProduct
