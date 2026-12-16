/- Reading edition
Derives polynomial growth bounds for Hodge projections, logarithmic heights and matrix
blocks from bounds on adjoint matrices, then assembles level twenty-five estimates for
Frobenius and secondary congruence quantities.
-/

import P.SpecialPoints.S.ScheduledMatrixGrowthBounds
import P.PureShimura.B.BracketBlockDecomposition

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FinitenessEstimates.Ab
open PureShimuraBounds2.H PureShimuraBounds2.H.G
open PureShimuraBounds2.K (Sc levelPowerOperator le_affineLineGrading_of_le)
variable {s : Sc} {D : Datum2} {c c₁ c₂ i j : ℕ}
open Matrix Complex PureShimura2.L PureShimura2.Datum2 Filter
open PureShimura2.N.ComplexStructureProjections (BoundedEntries HasPolynomialCoordinates cartan_form_lie_y ResidueVector minusProj_idempotent ratEmbed_mul padic_cast_mul mul_projections_of_mul_eq_neg_I mul_plusProj_of_mul_eq_I minusProj_intertwine)
open PureShimura2.N.HolomorphicSliceChart (logHeight2 mul_adjoint_eq_one)
open Siegel2.uniformHeightOrSubspace (Control IsShortProduct)
open Siegel2.uniformHeightOrSubspace.G (bound_mono8 coeff_degree_bound_mul entryBound_intCast_iff entryBound_ofReal_iff exists_pow_bound_const_mul)
section
variable {X : Type} {w : X → ℝ → Prop} {m : X → ℝ} (z : Z s D)
include z
theorem e2_logHeight_bound_of_ad {ξ : X → Vec2 D.n ℂ} (h : matrixGrowthAtLevel s w 1 3 fun x => ad D.L ℂ (ξ x)) :
    (matrixGrowthAtLevel s w 1 6 fun x => D.e2 (ξ x)) ∧ matrixGrowthAtLevel s w 1 8 fun x => logHeight2 (D.e2 (ξ x)) :=
  have := z.levelPowerOperator_dim
  have : matrixGrowthAtLevel s w 1 6 fun x => D.e2 (ξ x) := by
    simp only [Datum2.e2, pow_two]
    exact (matrixGrowthAtLevel.one2.add h).add ((h.mul19 h).smul (2 : ℂ)⁻¹)
  ⟨this, ((matrixGrowthAtLevel.const z.hcAux7.2).mul19 this.translateWitt).mul19 (.const z.hcAux7.1)⟩
theorem projection_bounds_of_norm_le {y : X → Vec2 D.n ℝ} (h : ∀ x B, w x B → ‖y x‖ ≤ s.R ∨ ‖y x‖ ≤ B) :
    (matrixGrowthAtLevel s w 1 6 fun x => D.pm (y x)) ∧ matrixGrowthAtLevel s w 1 6 fun x => D.bracket2 (y x) := by
  have := z.levelPowerOperator_dim
  have e : ∀ y : Vec2 D.n ℝ, ‖permutationTags y‖ ≤ ‖y‖ := fun y => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i =>
    (norm_real _).trans_le (norm_le_pi_norm _ i)
  have h : matrixGrowthAtLevel s w 1 3 fun x => D.complexAdjoint (y x) := .adjoin_eq_ev z fun x B _ p => (h x B p).imp (e _).trans (e _).trans
  have a := ((h.smul I).sub2 (h.mul19 h)).smul (2 : ℂ)⁻¹
  have c := (((h.smul I).add (h.mul19 h)).smul (2 : ℂ)⁻¹).neg2
  simp only [← pow_two] at a c
  exact ⟨a, c⟩
theorem matrixBlock_bound_add_nine {y : X → Vec2 D.n ℝ} (h : ∀ x B, w x B → ‖y x‖ ≤ s.R ∨ ‖y x‖ ≤ B) {v : X → SquareMatrix D.n ℂ} (k : matrixGrowthAtLevel s w m i v) (b : Bool) :
    matrixGrowthAtLevel s w m (i + 9) fun x => matrixBlock (y x) (v x) b := by
  have := z.levelPowerOperator_dim
  obtain ⟨a, c⟩ := projection_bounds_of_norm_le z h
  cases b
  exacts [((a.mul19 k).r (matrixGrowthAtLevel.one2.sub2 a)).up _, (((matrixGrowthAtLevel.one2.sub2 c).mul19 k).r c).up _]
end
theorem frobenius_bound_at_level25 (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (traceOrthogonalCenter : Z s D) : orbitConst2 D (s.affineLineGrading 25) := by
  have := traceOrthogonalCenter.levelPowerOperator_dim
  have hyPos : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  obtain ⟨a1, a2⟩ := e2_logHeight_bound_of_ad traceOrthogonalCenter (matrixGrowthAtLevel.adjoin_eq_ev traceOrthogonalCenter (w := fun (p : Vec2 D.n ℝ × SquareMatrix D.n ℝ × ℝ) _ => p.1 ∈ D.X ∧ Control p.2.2 p.2.1)
    fun p B b h => .inl (traceOrthogonalCenter.co _ h.1))
  obtain ⟨b1, b2⟩ := e2_logHeight_bound_of_ad traceOrthogonalCenter (matrixGrowthAtLevel.adjoin_eq_ev traceOrthogonalCenter (w := fun (p : Vec2 D.n ℝ × (Bool → SquareMatrix D.n ℂ) × ℝ) B => p.1 ∈ D.X ∧ ‖p.1‖ ≤ B ∧
    ∀ b, Control p.2.2 (p.2.1 b)) fun p B b h => .inl (traceOrthogonalCenter.co _ h.1))
  have hFstBound := matrixBlock_bound_add_nine traceOrthogonalCenter (y := Prod.fst) (fun p B h => .inr h.2.1) ((b1.mul19 ((matrixGrowthAtLevel.wt fun _ _ h => h.2.2 false).add
    ((matrixGrowthAtLevel.one2.sub2 (projection_bounds_of_norm_le traceOrthogonalCenter (y := fun _ => D.y₀) fun _ _ _ => .inl traceOrthogonalCenter.hyPos).1).mul19 (.wt fun _ _ h => h.2.2 true)))).r b2)
  have hBasePointBound := fun b => (matrixBlock_bound_add_nine traceOrthogonalCenter (y := fun _ => D.y₀) (fun _ _ _ => .inl traceOrthogonalCenter.hyPos)
    ((a2.mul19 (.wt fun _ _ h => entryBound_ofReal_iff.2 h.2)).r a1) b).up 25
  have hScaledSumBound := (((hFstBound false).add (hFstBound true)).smul 2).up 25
  unfold matrixGrowthAtLevel PureShimuraBounds2.H.MainReduction3 at hBasePointBound hScaledSumBound
  beta_reduce at hBasePointBound hScaledSumBound
  intro z
  have g : BoundedEntries (N.HeightCounting.polynomialFunctions2 _) fun ξ => D.e2 ξ := HasPolynomialCoordinates.e2 fun i => ⟨.X i, fun _ => MvPolynomial.eval_X _⟩
  have v := ((((BoundedEntries.const (killingMatrix2 D.L ℂ)⁻¹).mul g.translateWitt).mul (BoundedEntries.const (killingMatrix2 D.L ℂ))).mul (BoundedEntries.const (z.map ofReal))).mul g
  have p : ∀ b, BoundedEntries (N.HeightCounting.polynomialFunctions2 _) fun ξ => matrixBlock D.y₀ (logHeight2 (D.e2 ξ) * z.map ofReal * D.e2 ξ) b :=
    Bool.rec (((BoundedEntries.const _).mul v).mul (BoundedEntries.const _)) (((BoundedEntries.const _).mul v).mul (BoundedEntries.const _))
  choose Q hQ using p
  refine ⟨Q, fun y h => ?_⟩
  intro f
  obtain ⟨t1, t2, -⟩ := ((ch D).1 _ hyPos).2 y h
  have u := (idealUnit D).1 _ (((idealUnit D).2.2 _ hyPos).2.1 _ t1)
  have hAuxEstimate := (((idealUnit D).2.2 _ hyPos).2.2.2 _ _ u t2).2.2
  rw [inv_eq_right_inv (mul_adjoint_eq_one u)] at hAuxEstimate
  rw [show f = _ from funext fun b => Matrix.ext fun i j => hQ b i j _]
  refine ⟨fun e => funext (Bool.rec ((hAuxEstimate _).1 (cancels_of_bracket_zero h e)).1 ((hAuxEstimate _).1 (cancels_of_bracket_zero h e)).2),
    fun B μ b => ⟨fun q l => exists_fourth_roots q (hBasePointBound l (y, z, μ) B b ⟨h, q⟩), fun q r => bound_bracket_of_blocks ?_⟩⟩
  have := exists_fourth_roots (r false) (hScaledSumBound (y, _, μ) B b ⟨h, q, r⟩)
  rwa [← block_eq ((hAuxEstimate (z.map ofReal - _)).2 ?_)] at this
  rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, mul_assoc _ (logHeight2 _), mul_eq_one_comm.1 (mul_adjoint_eq_one u), one_mul, mul_one]
  exact decompose_mod_cancels hyPos _
open Pointwise in
theorem secondary_bound_at_level25 (lv : F.CanonicalHeights2) [levelPowerOperator s D.n 0] [levelPowerOperator s c₁ 9] [levelPowerOperator s c₂ 9] (hs : chartConst2 D c₁) (hg : heightOrSubspaceConst D.n c₂) : ExponentVector s 25 (chartBoundConst D) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, e = c₁ * (c₁ + 1) + 1 := ⟨_, rfl⟩
  have : levelPowerOperator s e 12 := ⟨he ▸ le_affineLineGrading_of_le s _ _⟩
  obtain ⟨c₃, _, h₃⟩ := dominanceTransferBound s (2 * (c₁ + 1) * Fintype.card (Fin D.n) ^ 2) (2 * (c₁ + 1) * Fintype.card (Fin D.n) ^ 2) (e * 2 + e * c₂)
  refine ⟨c₃ + c₁, ⟨le_affineLineGrading_of_le s _ _⟩, fun G _ ρ 𝒯 A B F hA hB η v sh hV τ hτ _ h0 hη hw => ?_⟩
  have hInverseActionBound : TaggedSlotIndex (ρ false) A⁻¹ B := fun a ha => by
    have h := sh a⁻¹ ha
    rw [map_inv, inv_inv] at h
    exact h.symm
  obtain ⟨indexType, n, w, hn, hWordWitness, li, sp⟩ := hs G (ρ false) (ρ false) A⁻¹ v B hB hV hInverseActionBound hInverseActionBound
  have st : IsInvariant3 (ρ false) (ρ false) (twoSidedOrbit (ρ false) (ρ false) A⁻¹ v) := fun γ => conj_mem_twoSidedOrbit (by
    rw [Submonoid.closure_inv, hA, Submonoid.mem_inv]
    exact Submonoid.mem_top _)
  obtain ⟨sub, hW⟩ := right_independent_of_basis_change hWordWitness sp
  have s0 : Stab (DomainSizeBound (τ false) (τ false)) (twoSidedOrbit (ρ false) (ρ false) A⁻¹ v) := realSpan_map_mem_of_generators _ _ (by
    rintro _ ⟨γ, -, rfl⟩
    exact pairing_mem_span_conj lv F st hτ mem_twoSidedOrbit_self (by rw [h0]; exact zero_mem _) γ)
  have hOneLeB : 1 ≤ B := by linarith
  have hBe : (B ^ c₁) ^ (c₁ + 1) ≤ B ^ e := by
    rw [← pow_mul, he]; exact pow_le_pow_right₀ hOneLeB (Nat.le_succ _)
  have hK := (hg _ (hB.trans (he ▸ scale_le_level_bound hB _) : 2 ≤ B ^ e)).1 n
    (fun i a => ((ρ false (w i)).1.1 * v * (ρ false (w i))⁻¹.1.1) a.1 a.2)
    (fun i a => (Int.norm_eq_abs _).symm.trans_le (bound_mono8 (indexType _ _ (hWordWitness i)).1 hBe a.1 a.2))
    (li.map' (toEntries2 _) (LinearMap.ker_eq_bot'.2 fun z hz => Matrix.ext fun p q => congrFun hz (p, q)))
  have hAdFalseContinuous : Continuous fun t : Bool → Vec2 D.n ℝ => ad D.L ℝ (t false) :=
    (adLinear D.L ℝ).continuous_of_finiteDimensional.comp (continuous_apply false)
  have K0 : 0 < 2 * (c₁ + 1) * (B ^ e) ^ c₂ := by positivity
  have all := eq_zero_of_small_on_preconnected F.conn (u := fun t (p : Fin n × Fin D.n × Fin D.n) => DomainSizeBound (t false) (t false)
      (toReal2 ((ρ false (w p.1)).1.1 * v * (ρ false (w p.1))⁻¹.1.1)) p.2.1 p.2.2) (continuous_pi fun p =>
    ((hAdFalseContinuous.matrix_mul continuous_const).sub (continuous_const.matrix_mul hAdFalseContinuous)).matrix_elem _ _) (one_div_pos.2 K0)
    (fun t ht b => by
      choose s hs using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).1 ((hW.symm.trans (realSpan_range_eq _)).le
        (add_mem (F.key false false _ st t ht τ hτ _ (intCast_mem_realSpan (sub ⟨i, rfl⟩))) (s0 _ (intCast_mem_realSpan (sub ⟨i, rfl⟩)))))
      simp only [pairAd_sub] at hs
      refine funext fun p => congrFun₂ (small li (bracket_quintic_relation ((F.mem t ht).1 _)) hs (fun i => hK (s i) _ fun a => le_trans
        (le_of_eq (congrArg abs ?_)) ((norm_le_pi_norm _ (i, a)).trans b)) ?_ p.1) _ _
      · exact (Matrix.sum_apply a.1 a.2 _ _).symm.trans (congrFun₂ (hs i) a.1 a.2)
      · have : (n : ℝ) ≤ c₁ := Nat.cast_le.2 hn
        rw [mul_one_div, ← mul_div_assoc, div_le_iff₀ K0]
        nlinarith [pow_pos (pow_pos (zero_lt_one.trans_le hOneLeB) e) c₂]) hτ
    ((pi_norm_le_iff_of_nonneg (one_div_pos.2 K0).le).2 fun ⟨i, p, q⟩ => by
      obtain ⟨L, l1, hListLengthBound, hListProdEq⟩ := hWordWitness i
      have h1 := hw (w i)⁻¹ ⟨(L.map fun a => a⁻¹).reverse, by
        rw [List.length_reverse, List.length_map]; exact l1.trans (Nat.le_add_left _ _), fun a ha => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
          exact hListLengthBound b hb, by rw [← hListProdEq, List.prod_inv_reverse]⟩
      rw [map_inv] at h1
      obtain ⟨b1, b2⟩ := (indexType _ _ (hWordWitness i)).2 _ rfl
      have := coeff_degree_bound_mul (coeff_degree_bound_mul (entryBound_intCast_iff.2 (bound_mono8 b1 hBe)) h1) (entryBound_intCast_iff.2 (bound_mono8 b2 hBe)) p q
      refine ((congrArg (fun A : SquareMatrix D.n ℝ => ‖A p q‖) (pairAd_conj_equivariant lv _ _ _ _ v)).symm.trans_le this).trans ((le_div_iff₀ K0).2
        (le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left ((h₃ B hB).trans (pow_le_pow_right₀ hOneLeB (Nat.le_add_right c₃ c₁)))
          ((norm_nonneg _).trans (h1 p q))).trans hη)))
      rw [pow_add, pow_mul, pow_mul]
      ring)
  exact fun t ht => realSpan_map_mem_of_generators _ ⊥ (by
    rintro _ ⟨i, rfl⟩
    exact Matrix.ext fun p q => congrFun (all t ht) (i, p, q)) _ (hW.ge (intCast_mem_realSpan mem_twoSidedOrbit_self))
end PureShimura2.FinitenessEstimates.Ab
