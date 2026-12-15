/- Reading edition
Proves continuity of the adjoint and lift maps, boundedness of chart coordinates, rebasing
identities, and that the Gram factor is below one away from the base point.
-/

import P.PureShimura.P.ProjectorLiftDeterminantCocycle
import P.PureShimura.L.LieLatticeHodgeSpecifications
import P.PureShimura.S.StructureConstantAdjointAlgebra
import P.SpecialSubvarieties.M.MeanDeterminantOfPositiveForms

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EntrywiseAnalyticAt.P
open Matrix Complex Filter Topology HermitianTransfer.B HermitianTransfer.FrameCompactness
open PureShimura2.N (isAutomorphismMatrix movesTo BoundedFrobeniusPrime domainAutomorphismProperties)
open PureShimura2.Lie (Comparison2 PeriodDomainCompatibility AnalyticFrameCoordinates GaloisEquivThetaRatios)
variable {D : Datum2} {x y : Vec2 D.n ℝ}

theorem continuous_ad3 : Continuous (ad D.L ℂ) := (adLinear D.L ℂ).continuous_of_finiteDimensional
theorem e2_mulVec_basepoint : Continuous D.e2 := (continuous_const.add continuous_ad3).add ((continuous_ad3.pow 2).const_smul (2 : ℂ)⁻¹)
theorem complexify_eq_linear {n : ℕ} : Continuous (permutationTags (n := n)) := continuous_pi fun i => continuous_ofReal.comp (continuous_apply i)
theorem projectors_on_I_eigen : Continuous D.bracket2 :=
  ((((continuous_ad3.comp complexify_eq_linear).const_smul I).add ((continuous_ad3.comp complexify_eq_linear).pow 2)).const_smul (2 : ℂ)⁻¹).neg
theorem continuous_degree2 : Continuous (degree4 D) :=
  continuous_const.matrix_mul (continuous_id.matrix_conjTranspose.matrix_mul continuous_const)
theorem continuous_liftToGenericFiber (P : SquareMatrix D.n ℂ) : Continuous (liftToGenericFiber P) :=
  ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add continuous_const

theorem size {ι : Type} {g : ι → SquareMatrix D.n ℂ} {y : ι → Vec2 D.n ℝ} (c : tailComplementSum g) (m : ∀ i, SingleStepContraction (D.bracket2 x) (D.bracket2 (y i)) (g i)) :
    ∃ C, ∀ i, ‖y i‖ * ‖(liftToGenericFiber (D.bracket2 x) (degree4 D (g i) * g i)).det‖ ≤ C := by
  have hContPath := c.map (continuous_id'.matrix_mul (((continuous_liftToGenericFiber (D.bracket2 x)).comp' (continuous_degree2.matrix_mul
    continuous_id')).matrix_adjugate.matrix_mul (continuous_const.matrix_mul continuous_degree2))) fun i => (m i).adjoin_eq_ev (m i).degree4
  have c1 := tailComplementSum.of_injective_linear (adLinear D.L ℝ) ((injective_iff_map_eq_zero _).2 fun _ => eq_zero_of_ad_eq_zero D.mem)
    (f := fun i => ‖(liftToGenericFiber (D.bracket2 x) (degree4 D (g i) * g i)).det‖ • y i) (tailComplementSum.stack fun p => tailComplementSum.stack fun q => by
      obtain ⟨C, e⟩ := (hContPath.map (φ := fun M => 2 * ‖M p q‖)
        (continuous_const.mul (continuous_id.matrix_elem p q).norm) fun _ => rfl).le
      refine tailComplementSum.of_bounded2 fun i => le_trans ?_ (e i)
      rw [map_smul, Matrix.smul_apply, Matrix.smul_apply, norm_smul, norm_smul, norm_norm, mul_left_comm, digitCombo_eq_baseChange (y i), ad_ofReal_eq_map]
      exact mul_le_mul_of_nonneg_left (norm_entry_le_two_mul_projector _ p q) (norm_nonneg _))
  exact (c1.map continuous_norm fun i => by rw [norm_smul, norm_norm, mul_comm]).le

theorem bounded_chart_coordinates (hc : Comparison2) (co : PeriodDomainCompatibility) : tailComplementSum fun y : D.X => D.co D.y₀ y := by
  obtain ⟨b, -, o, -⟩ := hc _ D.L _ D.mem
  refine ⟨_, o.isCompact_closure.image (f := Lie.residue_partition_sum_mem D.L D.y₀) (complexify_eq_linear.add ((complexify_eq_linear.comp
    (continuous_const.matrix_mulVec continuous_id)).const_smul I)), fun y => ?_⟩
  obtain ⟨v, h, e⟩ := b.surjOn y.2
  exact ⟨v, subset_closure h, ((co D _ base_point_mem_domain).2.2 v h).1.symm.trans (congrArg _ e)⟩

theorem eventual_base_mem : ∃ B, IsAdaptedFrame2 D.L D.y₀ D.y₀ B := by
  have p := D.mem
  have t := trace_eq_rank_of_idempotent3 (e := -(ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀)) (by
    rw [neg_mul_neg, ← mul_assoc, ← pow_three', p.1, neg_mul])
  have r : (-(ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀)).rank = (ad D.L ℝ D.y₀).rank := le_antisymm
    (by rw [← mul_neg]; exact rank_mul_le_left _ _) (le_of_eq_of_le (by rw [mul_neg, ← pow_three, p.1, neg_neg])
      (rank_mul_le_right (ad D.L ℝ D.y₀) _))
  have u := congrArg re (trace_eq_rank_of_idempotent3 (digitCombo_idempotent (base_point_mem_domain (D := D))))
  have hTraceRe : (D.bracket2 D.y₀).trace.re = 2⁻¹ * (-(ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀)).trace := by
    rw [digitCombo_eq_baseChange, ad_ofReal_eq_map, prob, ← map_mul, ← map_neg]
    simp [trace, Finset.mul_sum]
  rw [hTraceRe, t, r, natCast_re] at u
  have v : (ad D.L ℝ D.y₀).rank = 2 * (D.bracket2 D.y₀).rank := by
    have : ((ad D.L ℝ D.y₀).rank : ℝ) = 2 * (D.bracket2 D.y₀).rank := by linarith
    exact_mod_cast this
  let b := Module.finBasisOfFinrankEq ℂ (D.bracket2 D.y₀).mulVecLin.range (n := complexDimension2 D.L D.y₀)
    (show (D.bracket2 D.y₀).rank = (ad D.L ℝ D.y₀).rank / 2 by omega)
  refine ⟨fun i j => (b j).1 i, base_point_mem_domain, Matrix.ext fun i j => ?_, ?_⟩
  · obtain ⟨w, e⟩ := (b j).2
    refine congrFun (?_ : hMem8 (ad D.L ℝ D.y₀) *ᵥ (b j).1 = I • (b j).1) i
    rw [← e, mulVecLin_apply, mulVec_mulVec, ← ad_ofReal_eq_map, complexAdjoint_mul_projector base_point_mem_domain, smul_mulVec]
  · rw [← rank_transpose]
    exact (LinearIndependent.rank_matrix (b.linearIndependent.map' _ (Submodule.ker_subtype _))).trans (Fintype.card_fin _)

theorem det_lift_mul_gram {B : Frame2 D.L D.y₀} (h : IsAdaptedFrame2 D.L D.y₀ D.y₀ B) (M : SquareMatrix D.n ℂ) :
    (liftToGenericFiber (D.bracket2 D.y₀) M).det * ((of B)ᴴ * killingMatrix2 D.L ℂ * of B).det = ((of B)ᴴ * killingMatrix2 D.L ℂ * (M * of B)).det := by
  have s := projector_eq_frame_formula h
  have a := mul_eq_self2 (D := hMem8 _) h.2.1
  rw [← ad_ofReal_eq_map, ← digitCombo_eq_baseChange] at s a
  have e : liftToGenericFiber (D.bracket2 D.y₀) M = 1 + of B * (((of B)ᴴ * killingMatrix2 D.L ℂ * of B)⁻¹ * ((of B)ᴴ * killingMatrix2 D.L ℂ) * ((M - 1) * D.bracket2 D.y₀)) := by
    rw [← Matrix.mul_assoc (of B), ← s, liftToGenericFiber, sub_mul, mul_sub, one_mul, digitCombo_idempotent base_point_mem_domain, mul_assoc]
    abel
  rw [e, det_one_add_mul_comm, mul_comm, ← det_mul, Matrix.mul_assoc (_ * _)⁻¹, Matrix.mul_assoc (_ * _)⁻¹,
    Matrix.mul_add, mul_nonsing_inv_cancel_left _ _ (HermitianTransfer.FrameCompactness.blockMinGram h).isUnit, Matrix.mul_one,
    Matrix.mul_assoc _ (_ * D.bracket2 _), Matrix.mul_assoc (M - 1), a,
    Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, add_sub_cancel]

theorem blockMinGram_lt_one (hc : Comparison2) (co : PeriodDomainCompatibility) (fr : AnalyticFrameCoordinates) (hProd5 : GaloisEquivThetaRatios) (hy : y ∈ D.X) (ne : y ≠ D.y₀) : blockMinGram D y < 1 := by
  obtain ⟨b, h, rfl⟩ := (hc _ D.L _ D.mem).1.surjOn hy
  obtain ⟨s, t, c, f, ht, -⟩ := fr _ D.L _ D.mem b h.1
  obtain ⟨B, hB⟩ := eventual_base_mem (D := D)
  have e := hProd5 _ D.L _ D.mem b h s t c f B hB
  have a := det_lift_mul_gram hB (degree4 D (Lie.truncatedExp D.L (Lie.residue_partition_sum_mem D.L D.y₀ b)) * Lie.truncatedExp D.L (Lie.residue_partition_sum_mem D.L D.y₀ b))
  rw [Matrix.mul_assoc (degree4 _ _), ← Matrix.mul_assoc _ (degree4 _ _), Matrix.mul_assoc _ _ (degree4 _ _),
    show ∀ M, killingMatrix2 D.L ℂ * degree4 D M = Mᴴ * killingMatrix2 D.L ℂ from fun M => mul_nonsing_inv_cancel_left _ _ isUnit_killingMatrix_det,
    ← Matrix.mul_assoc (of B)ᴴ, ← conjTranspose_mul, e] at a
  have q : ∀ i, 0 < 1 - t i ^ 2 := fun i => sub_pos.2 (pow_lt_one₀ (f.pos i).1.le (ht.1 h i) two_ne_zero)
  rw [blockMinGram_eq, E, ((co D _ base_point_mem_domain).2.2 b h).1]
  refine (congrArg norm (mul_right_cancel₀ (HermitianTransfer.FrameCompactness.blockMinGram hB) a)).trans_lt ?_
  rw [norm_real, Real.norm_of_nonneg (Finset.prod_nonneg fun i _ => (Real.rpow_pos_of_pos (q i) _).le)]
  refine (Finset.prod_lt_prod_of_nonempty₀ (g := fun _ => 1) (fun i _ => Real.rpow_pos_of_pos (q i) _) (fun i _ =>
    Real.rpow_lt_one (q i).le (sub_lt_self _ (pow_pos (f.pos i).1 2)) ?_)
    (Finset.nonempty_iff_ne_empty.2 fun z => ne ?_)).trans_eq Finset.prod_const_one
  · have p := D.mem.2.dotProduct_mulVec_pos (f.pos i).2.1
    have k : (1 + ad D.L ℝ D.y₀ ^ 2) *ᵥ c i = 0 := (f.pos i).2.2.1
    rwa [star_trivial, neg_mulVec, ← mulVec_mulVec, two_smul, ← add_assoc, add_mulVec, k, zero_add,
      eq_neg_of_add_eq_zero_right ((add_mulVec _ _ _).symm.trans k), one_mulVec, mulVec_neg, neg_neg] at p
  · rw [f.sum, z, Finset.sum_empty, Lie.constrainedValue, ad_eq_ad_linear, map_zero]
    simp

abbrev channelSide (hx : x ∈ D.X) : Datum2 := ⟨D.n, D.L, x, point2 hx⟩
theorem rebased_domain_eq (hx : x ∈ D.X) : (channelSide hx).X = D.X := (connectedComponentIn_eq hx).symm
theorem nsmul_eq_zero_of_mem_kernel (ch : BoundedFrobeniusPrime) (idealUnit : domainAutomorphismProperties) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    blockMinGram (channelSide hx) y * ‖D.idx5 (tensor2 D x) y‖ ^ 2 = blockMinGram D x * blockMinGram D y := by
  obtain ⟨a, t, p⟩ := chart2 (D := channelSide hx) ch idealUnit ((rebased_domain_eq hx).ge hy)
  have m : ∀ M, ‖D.idx5 (degree4 D (E D x) * M) x‖ = blockMinGram D x * ‖(liftToGenericFiber (D.bracket2 x) M).det‖ := fun M => by
    rw [matrixPointMap_eq_det_lift, (chart_single_step_contraction ch idealUnit hx).det (chart_single_step_contraction ch idealUnit hx).degree4, norm_mul, blockMinGram_eq]
  have e1 := m (E (channelSide hx) y)
  have e2 := m (degree4 D (E (channelSide hx) y) * E (channelSide hx) y)
  rw [automorphyFactor_mul2 ch idealUnit hx a ⟨hy, t.2⟩, liftToGenericFiber_eq_one ((congrArg (· * D.bracket2 x) (show D.bracket2 x * _ = D.bracket2 x from p)).trans (digitCombo_idempotent hx)), det_one, norm_one, mul_one, norm_mul,
    degree_e2] at e1
  rw [← mul_assoc, norm_matrixPointMap_degree_mul ch idealUnit hx a ⟨hy, t.2⟩] at e2
  refine mul_left_cancel₀ (blockMinGram_pos2 ch idealUnit hx).ne' ?_
  rw [← mul_assoc, (congrArg _ (blockMinGram_eq (D := channelSide hx) y)).trans e2.symm, ← e1, tensor2]
  ring

theorem bounded_normalized_point : tailComplementSum fun y : Vec2 D.n ℝ => ((1 + ‖y‖)⁻¹, (1 + ‖y‖)⁻¹ • y) :=
  have p : ∀ y : Vec2 D.n ℝ, 0 < 1 + ‖y‖ := fun y => by positivity
  (tailComplementSum.of_bounded2 fun y => (Real.norm_of_nonneg (inv_pos.2 (p y)).le).trans_le
    (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg y)))).abelianProd (tailComplementSum.of_bounded2 (C := 1) fun y => by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 (p y)).le]
      exact (inv_mul_le_one₀ (p y)).2 (le_add_of_nonneg_left zero_le_one))

theorem low (P : SquareMatrix D.n ℂ) : ∃ C, ∀ y : Vec2 D.n ℝ, ‖(liftToGenericFiber P (D.bracket2 y)).det‖ ≤ C * (1 + ‖y‖) ^ (2 * D.n) := by
  have hCont := (continuous_ad3 (D := D)).comp (complexify_eq_linear.comp (continuous_snd (X := ℝ)))
  have cr := continuous_ofReal.comp (continuous_fst (Y := Vec2 D.n ℝ))
  obtain ⟨C, h⟩ := (bounded_normalized_point.map (φ := fun p => ‖(P * -((2 : ℂ)⁻¹ • (((p.1 : ℂ) * I) • D.complexAdjoint p.2 + D.complexAdjoint p.2 ^ 2)) * P +
      (p.1 : ℂ) ^ 2 • (1 - P)).det‖) (((continuous_const.matrix_mul ((((cr.mul continuous_const).smul hCont).add
        (hCont.pow 2)).const_smul (2 : ℂ)⁻¹).neg).matrix_mul continuous_const).add
          ((cr.pow 2).smul continuous_const)).matrix_det.norm
    (f' := fun y => (1 + ‖y‖)⁻¹ ^ (2 * D.n) * ‖(liftToGenericFiber P (D.bracket2 y)).det‖) fun y => by
      dsimp only
      generalize (1 + ‖y‖)⁻¹ = s
      rw [show D.complexAdjoint (s • y) = (s : ℂ) • D.complexAdjoint y from (congrArg (ad D.L ℂ) (funext fun _ => ofReal_mul _ _)).trans
        (L.ad_smul (s : ℂ) (permutationTags y)), pow_mul, ← sq_abs, ← Real.norm_eq_abs, ← norm_real, ← norm_pow, ← norm_pow, ← norm_mul]
      refine congrArg _ (((det_smul _ _).trans (by rw [Fintype.card_fin])).symm.trans (congrArg _ ?_))
      simp only [liftToGenericFiber, Datum2.bracket2, smul_pow, mul_neg, neg_mul, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul]
      module).le
  exact ⟨C, fun y => by rw [mul_comm, ← inv_mul_le_iff₀ (by positivity), ← inv_pow]; exact h y⟩

theorem partitionEntropy {ι κ : Type} [Fintype κ] {A : ι → Matrix κ κ ℝ} (h : tailComplementSum A) : ∃ C, ∀ i p q, |A i p q| ≤ C :=
  let ⟨C, e⟩ := (h.map (continuous_norm (E := κ → κ → ℝ)) fun _ => rfl).le
  ⟨C, fun i p q => ((norm_le_pi_norm (A i p) q).trans (norm_le_pi_norm (G := fun _ => κ → ℝ) (A i) p)).trans (e i)⟩

theorem twisted_killing_transpose_conj {g : SquareMatrix D.n ℝ} (a : isAutomorphismMatrix D g) (y : Vec2 D.n ℝ) : D.twistedKillingForm (g *ᵥ y) = g⁻¹ᵀ * (D.twistedKillingForm y * g⁻¹) := by
  have e := mul_nonsing_inv g a.1
  have k := (L.harm.inv2 a.2 e).killingMatrix2 (nonsing_inv_mul g a.1)
  refine (congrArg (fun M => -(killingMatrix2 D.L ℝ * M)) (L.harm.twistMatrix (y := y) a.2 e)).trans ?_
  rw [Datum2.twistedKillingForm, neg_mul, mul_neg, ← L.twistMatrix]
  nth_rw 1 [← k]
  simp only [mul_assoc, nonsing_inv_mul_cancel_left _ _ a.1]

theorem exists_entry_bound_by_orbit : ∃ C, ∀ g, isAutomorphismMatrix D g → ∀ i j, |g i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ C * (1 + ‖g *ᵥ D.y₀‖) := by
  obtain ⟨C, h⟩ := partitionEntropy (bounded_normalized_point.map (φ := fun p => -(killingMatrix2 D.L ℝ * (p.1 ^ 2 • 1 + (2 : ℝ) • ad D.L ℝ p.2 ^ 2)))
    (continuous_const.matrix_mul (((continuous_fst.pow 2).smul continuous_const).add
      ((((adLinear D.L ℝ).continuous_of_finiteDimensional.comp continuous_snd).pow 2).const_smul (2 : ℝ)))).neg
    (f' := fun y => (1 + ‖y‖)⁻¹ ^ 2 • D.twistedKillingForm y) fun y => by
      simp only [Datum2.twistedKillingForm, L.ad_smul, smul_pow, mul_add, Matrix.mul_smul]
      module)
  have c1 : tailComplementSum fun g : {g : SquareMatrix D.n ℝ // isAutomorphismMatrix D g} => (1 + ‖g.1 *ᵥ D.y₀‖)⁻¹ • g.1⁻¹ :=
    tailComplementSum.stack fun p => tailComplementSum.stack fun q => tailComplementSum.of_bounded2 fun g => by
      have := h (g.1 *ᵥ D.y₀) q q
      rw [twisted_killing_transpose_conj g.2, sq, ← smul_mul_smul_comm, ← Matrix.mul_smul, ← transpose_smul] at this
      exact (Siegel4.HasPermutationExpansion.abs_le_inv_diag_add D.mem.2 (fun k => ((1 + ‖g.1 *ᵥ D.y₀‖)⁻¹ • g.1⁻¹) k q) p).trans
        (add_le_add le_rfl (le_of_abs_le this))
  obtain ⟨C₁, h₁⟩ := partitionEntropy c1
  obtain ⟨C₂, h₂⟩ := partitionEntropy (c1.map (φ := fun M => (killingMatrix2 D.L ℝ)⁻¹ * (Mᵀ * killingMatrix2 D.L ℝ)) (continuous_const.matrix_mul
    (continuous_id.matrix_transpose.matrix_mul continuous_const)) (f' := fun g => (1 + ‖g.1 *ᵥ D.y₀‖)⁻¹ • g.1) fun g => by
      have k := congrArg (· * g.1) ((L.harm.inv2 g.2.2 (mul_nonsing_inv _ g.2.1)).killingMatrix2 (nonsing_inv_mul _ g.2.1))
      simp only [nonsing_inv_mul_cancel_right _ _ g.2.1] at k
      simp only [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, k,
        nonsing_inv_mul_cancel_left _ _ (killing_det_ne_zero (R := ℝ) D.mem).isUnit])
  have u : ∀ s a : ℝ, 0 < s → |s⁻¹ * a| ≤ max C₂ C₁ → |a| ≤ max C₂ C₁ * s := fun s a p e => by
    rwa [abs_mul, abs_of_pos (inv_pos.2 p), inv_mul_le_iff₀' p] at e
  exact ⟨_, fun g a i j => ⟨u _ _ (by positivity) (le_max_of_le_left (h₂ ⟨g, a⟩ i j)),
    u _ _ (by positivity) (le_max_of_le_right (h₁ ⟨g, a⟩ i j))⟩⟩

theorem inv_of_admissible {g : SquareMatrix D.n ℝ} (a : hasFamilySizeWithAdvice D g) : hasFamilySizeWithAdvice D g⁻¹ := by
  have i := L.harm.inv2 a.1.2 (mul_nonsing_inv g a.1.1)
  refine ⟨⟨isUnit_nonsing_inv_det _ a.1.1, i⟩, fun y hy => ?_⟩
  exact (isPreconnected_connectedComponentIn.image (g⁻¹ *ᵥ ·)
    (continuous_const.matrix_mulVec continuous_id).continuousOn).subset_connectedComponentIn
      ⟨_, a.2 _ base_point_mem_domain, by simp only [mulVec_mulVec, nonsing_inv_mul _ a.1.1, one_mulVec]⟩
      (by rintro _ ⟨w, h, rfl⟩; exact i.periodPoints2 (nonsing_inv_mul g a.1.1) (point2 h)) ⟨y, hy, rfl⟩

theorem projective_theta_invariance_holds (ch : BoundedFrobeniusPrime) (idealUnit : domainAutomorphismProperties) (hc : Comparison2) (co : PeriodDomainCompatibility) (fr : AnalyticFrameCoordinates) (hProd5 : GaloisEquivThetaRatios) : ProjectiveThetaImageInvariance := fun D => by
  refine ⟨fun g a x hx y t => ⟨fun z => ?_, automorphyFactor_mul2 ch idealUnit hx a t, ?_⟩,
    fun g a => ⟨inv_of_admissible a, fun y hy => ⟨a.2 y hy, by rw [L.complexify_mulVec2, sub_self, mulVec_zero]⟩⟩,
    fun γ h => ⟨⟨isUnit_det_of_right_inverse (cast_integral_matrix_inv_products γ).1, cast_matrix_intertwines_ad h⟩, fun y hy => h.2.subset ⟨y, hy, rfl⟩⟩,
    fun x hx y hy ne => ?_, ?_⟩
  · have := automorphyFactor_mul2 ch idealUnit hx a t g⁻¹
    rw [z, mul_zero, nonsing_inv_mul _ a.1, matrixPointMap_eq_det_lift, one_mul, liftToGenericFiber_eq_one (by rw [(chart2 ch idealUnit hx).2.2, digitCombo_idempotent base_point_mem_domain]), det_one] at this
    exact one_ne_zero this
  · have k := congrArg conjTranspose (congrArg transpose (congrArg transpose
      (L.harm.killingMatrix2 a.2 (mul_nonsing_inv g a.1))))
    rw [transpose_transpose, transpose_transpose, conjTranspose_mul, conjTranspose_mul, killingMatrix_conjTranspose_self] at k
    rw [← norm_matrixPointMap_degree_mul ch idealUnit hx a t, degree_e2, tensor2, inv_eq_left_inv (B := degree4 D g) (by
      rw [degree4, mul_assoc, mul_assoc]
      exact (congrArg _ k).trans (nonsing_inv_mul _ isUnit_killingMatrix_det))]
  · have k := nsmul_eq_zero_of_mem_kernel ch idealUnit hx hy
    have p := mul_pos (blockMinGram_pos2 ch idealUnit hx) (blockMinGram_pos2 ch idealUnit hy)
    rw [← k] at p ⊢
    exact mul_lt_of_lt_one_left (pos_of_mul_pos_right p (norm_nonneg _))
      (blockMinGram_lt_one (D := channelSide hx) hc co fr hProd5 ((rebased_domain_eq hx).ge hy) ne.symm)
  obtain ⟨C₁, h₁⟩ := size ((bounded_chart_coordinates (D := D) hc co).map e2_mulVec_basepoint fun _ => rfl) fun y => chart_single_step_contraction ch idealUnit y.2
  obtain ⟨C₂, h₂⟩ := low (D.bracket2 D.y₀)
  obtain ⟨C₃, h₃⟩ := ((bounded_chart_coordinates (D := D) hc co).map continuous_norm fun _ => rfl).le
  obtain ⟨C₄, h₄⟩ := exists_entry_bound_by_orbit (D := D)
  obtain ⟨C, b₁, b₂, b₃, b₄⟩ : ∃ C, C₁ ≤ C ∧ C₂ ≤ C ∧ C₃ ≤ C ∧ C₄ ≤ C := ⟨max (max C₁ C₂) (max C₃ C₄), by simp⟩
  refine ⟨C, 2 * D.n, fun y hy => ⟨blockMinGram_pos2 ch idealUnit hy, ?_, (blockMinGram_eq y ▸ h₁ ⟨y, hy⟩ :).trans b₁, ?_, (h₃ ⟨y, hy⟩).trans b₃⟩,
    fun g a i j => (h₄ g a.1 i j).imp (·.trans (by gcongr)) (·.trans (by gcongr))⟩
  · rcases eq_or_ne y D.y₀ with rfl | ne
    · have := blockMinGram_mul_det_lift_eq_one (D := D) ch idealUnit base_point_mem_domain
      rw [liftToGenericFiber_eq_one (by rw [digitCombo_idempotent base_point_mem_domain, digitCombo_idempotent base_point_mem_domain]), det_one, norm_one, mul_one] at this
      exact this.le
    · exact (blockMinGram_lt_one hc co fr hProd5 hy ne).le
  · refine ((blockMinGram_mul_det_lift_eq_one ch idealUnit hy).symm.trans (mul_comm _ _)).trans_le
      (mul_le_mul_of_nonneg_right ((h₂ y).trans (by gcongr)) (norm_nonneg _))

end PureShimura2.EntrywiseAnalyticAt.P
