/- Reading edition
Indexes the five possible eigenvalues of ad h by an injective node map and combines
adapted basis and cusp approach hypotheses into a counting statement.
-/

import P.PureShimura.S.SplitGadgetEigenspaceDecomposition
import P.PureShimura.U.UltrafilterCompactnessAndSeriesLemmas
import P.PureShimura.A.AutomorphicFormGrowthInputs
import P.PureShimura.R.RationalSubspaceRealSpans
import P.PureShimura.F.FiniteSiegelCellCover
set_option autoImplicit false
noncomputable section
namespace PureShimura2.EntrywiseAnalyticAt.G
open Matrix Filter Topology PureShimura2.L NormedSpace
variable {n : ℕ} {L : LieLattice2 n} {x h v X : Fin n → ℝ} {a : ℝ}
def auxNode (i : Fin 5) : ℚ := (i.val - 2) / 2
theorem auxNode_injective : Function.Injective auxNode := fun i j e => Fin.ext (Nat.cast_injective (R := ℚ) (by
  unfold auxNode at e
  linarith))
theorem IsSplitGadget.exists_eq_weight_of_mem_eigenspace (t : IsSplitGadget L x h) (hWitness : v ∈ LaurentPoly L h a) (h0 : v ≠ 0) : ∃ i, a = auxNode i := by
  unfold auxNode
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rcases t.up (involution_mem_eigenspace_neg t.mem t.p hWitness) (neg_pos.2 ha) with e | e | e
    · exact absurd (by rw [← involution_mulVec_involution t.mem v, e, mulVec_zero]) h0
    · exact ⟨⟨0, by omega⟩, by push_cast; linarith⟩
    · exact ⟨⟨1, by omega⟩, by push_cast; linarith⟩
  · exact ⟨⟨2, by omega⟩, by norm_num⟩
  · rcases t.up hWitness ha with e | rfl | rfl
    exacts [absurd e h0, ⟨⟨4, by omega⟩, by norm_num⟩, ⟨⟨3, by omega⟩, by norm_num⟩]
theorem IsSplitGadget.exists_conjugate_eq (t : IsSplitGadget L x h) (hX : X ∈ traceOrthogonalCenter L h) (e : ∀ u ∈ LaurentPoly L h 1, ad L ℝ X *ᵥ u = u) :
    ∃ g g', harm L g ∧ g * g' = 1 ∧ X = g *ᵥ h := by
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint t.mem.2 (ad_transpose_twisted_killing t.mem t.p)
  have h0 : h ∈ traceOrthogonalCenter L h := by
    obtain ⟨p, hp, m, -, -, e1⟩ := t.taggedConsistencyRows
    exact Submodule.subset_span ⟨p, hp, _, e1.trans (mulVec_smul _ _ _).symm⟩
  have h1 : traceOrthogonalCenter L h ≤ (LaurentPoly L h 0 ⊓ (traceOrthogonalCenter L h).comap (twistMatrix L x).mulVecLin) ⊔ (LaurentPoly L h 1 ⊔ LaurentPoly L h 2⁻¹) := Submodule.span_le.2 (by
    rintro _ ⟨u, hu, z, rfl⟩
    rw [SetLike.mem_coe, ← c.sum_proj_mulVec z, mulVec_sum]
    refine sum_mem fun s _ => ?_
    have h2 := mem_eigenspace_iff3.2 (c.mulVec_proj_eigen s z)
    have h3 := involution_mem_eigenspace_neg t.mem t.p h2
    rcases lt_trichotomy s (-1) with hs | rfl | hs
    · rw [← involution_mulVec_involution t.mem (c.E s *ᵥ z), t.hundred_le_lam h3 (by linarith), mulVec_zero, mulVec_zero]
      exact zero_mem _
    · refine Submodule.mem_sup_left ⟨add_neg_cancel (1 : ℝ) ▸ ad_mem_eigenspace_add hu h2, ?_⟩
      show twistMatrix L x *ᵥ _ ∈ traceOrthogonalCenter L h
      rw [neg_neg] at h3
      rw [(isAut_involution t.mem.1).monoElt, ad_mul_vec_antisymm]
      exact neg_mem (Submodule.subset_span ⟨_, h3, _, rfl⟩)
    · exact Submodule.mem_sup_right (t.huPos2 (ad_mem_eigenspace_add hu h2) (by linarith)))
  obtain ⟨d, ⟨d0, d1⟩, _, hw, e0⟩ := Submodule.mem_sup.1 (h1 (sub_mem h0 hX))
  obtain ⟨b, hb, a, ha, rfl⟩ := Submodule.mem_sup.1 hw
  have h2 : ∀ w ∈ traceOrthogonalCenter L h, w ⬝ᵥ killingMatrix2 L ℝ *ᵥ (h - X) = 0 := fun w hw => by
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, hu, z, rfl⟩ := hw
      rw [killing_ad_mulVec_left, ad_mul_vec_antisymm u, ad_sub, sub_mulVec, mem_eigenspace_iff3.1 hu, e u hu]
      simp
    | zero => exact zero_dotProduct _
    | add _ _ _ _ h1 h2 => rw [add_dotProduct, h1, h2, add_zero]
    | smul _ _ _ h1 => rw [smul_dotProduct, h1, smul_zero]
  have h3 : d = 0 := eq_zero_of_twisted_killing_zero t.mem (by
    have h4 := h2 (twistMatrix L x *ᵥ d) d1
    have h5 := involution_mem_eigenspace_neg t.mem t.p (a := 0) d0
    rwa [← e0, mulVec_add, mulVec_add, dotProduct_add, dotProduct_add, killing_eigenspace_orthogonal h5 hb (by norm_num),
      killing_eigenspace_orthogonal h5 ha (by norm_num), add_zero, add_zero, killing_symm] at h4)
  have e1 : ad L ℝ ((2 : ℝ) • a) *ᵥ h = -a := by rw [ad_mul_vec_antisymm, mulVec_smul, mem_eigenspace_iff3.1 ha]; module
  have e2 : ad L ℝ b *ᵥ (h + -a) = -b := by
    rw [mulVec_add, mulVec_neg, t.hundred_le_lam (ad_mem_eigenspace_add hb ha) (by norm_num), ad_mul_vec_antisymm, mem_eigenspace_iff3.1 hb]; module
  refine ⟨_, exp (-ad L ℝ ((2 : ℝ) • a)) * exp (-ad L ℝ b), (exp_ad_intertwines_ad b).mul (exp_ad_intertwines_ad ((2 : ℝ) • a)), by
    rw [mul_assoc, ← mul_assoc (exp (ad L ℝ ((2 : ℝ) • a))), exp_mul_exp_neg, one_mul, exp_mul_exp_neg], ?_⟩
  rw [← mulVec_mulVec, exp_mulVec_of_sq_nilpotent (v := h) (by rw [e1, mulVec_neg, ad_smul, smul_mulVec, ad_mulVec_self]; simp), e1,
    exp_mulVec_of_sq_nilpotent (by rw [e2, mulVec_neg, ad_mulVec_self, neg_zero]), e2]
  linear_combination (norm := module) e0 - h3

theorem intervalGrading {D : Datum2} {b : D.NilpotentConeData} {x h : Vec2 D.n ℝ} (hP : CuspDirectionData b x h) (a : D.NilpotentConeData)
    (ha : ∀ j, ad D.L ℝ h *ᵥ countable_algebraicClosure_rat (matrixCentralizer (a.N j)) = countable_algebraicClosure_rat (matrixCentralizer (a.N j))) : H.HasGradingProjectors a := by
  have hx : x ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hP.mem.1
  have t : IsSplitGadget D.L x h := ⟨hx, by
    obtain ⟨v, rfl⟩ := hP.mem.2
    rw [mulVecLin_apply, mulVec_mulVec, involution_mul_ad hx.1, neg_mulVec], hP.degree_blockSum_ge, hP.binaryValuation⟩
  obtain ⟨φ, e⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
  have h1 : ∀ u, ad D.L ℝ h *ᵥ u = u → ad D.L ℝ (countable_algebraicClosure_rat (φ ∘ h)) *ᵥ u = u ∧ ∀ z, countable_algebraicClosure_rat (φ ∘ (ad D.L ℝ u *ᵥ z)) ∈ traceOrthogonalCenter D.L h :=
    fun u hu => by
      induction (hP.top u).1 hu using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨j, rfl⟩ := hw
        refine ⟨?_, fun z => Submodule.subset_span ⟨_, mem_eigenspace_iff3.2 (hu.trans (one_smul _ _).symm), countable_algebraicClosure_rat (φ ∘ z), by
          rw [ad_cast_mulVec_cast, ad_rat_cast_real, functional_comp_realMatrix_mulVec]⟩⟩
        rw [ad_cast_mulVec_cast, ← functional_comp_ad_mulVec, hu]
        exact congrArg countable_algebraicClosure_rat (funext fun i => LinearMap.congr_fun e _)
      | zero => exact ⟨mulVec_zero _, fun z => by
          rw [show countable_algebraicClosure_rat (φ ∘ _) = 0 from funext fun i => by simp [countable_algebraicClosure_rat, ad_zero]]
          exact zero_mem _⟩
      | add u v m m' h1 h2 =>
        obtain ⟨⟨a1, a2⟩, hSecondLeft, hSecondRight⟩ := And.intro (h1 ((hP.top _).2 m)) (h2 ((hP.top _).2 m'))
        refine ⟨by rw [mulVec_add, a1, hSecondLeft], fun z => ?_⟩
        convert add_mem (a2 z) (hSecondRight z) using 1
        funext i
        simp [countable_algebraicClosure_rat, ad_add, add_mulVec]
      | smul s u m h1 =>
        obtain ⟨a1, a2⟩ := h1 ((hP.top _).2 m)
        exact ⟨by rw [mulVec_smul, a1], fun z => by rw [ad_smul, smul_mulVec, ← mulVec_smul]; exact a2 _⟩
  obtain ⟨g, g', hg, eg, hTransform⟩ := t.exists_conjugate_eq (X := countable_algebraicClosure_rat (φ ∘ h)) (by
    obtain ⟨p, hp, m, -, -, e1⟩ := t.taggedConsistencyRows
    have := (h1 p ((mem_eigenspace_iff3.1 hp).trans (one_smul _ _))).2 ((2 : ℝ) • m)
    rwa [mulVec_smul, ← e1] at this) fun u hu => (h1 u ((mem_eigenspace_iff3.1 hu).trans (one_smul _ _))).1
  replace ha := fun j => (h1 _ (ha j)).1
  generalize φ ∘ h = X at hTransform ha
  have hReverseMulOne := mul_eq_one_comm.1 eg
  obtain ⟨c⟩ := nonempty_of_posDef_selfAdjoint (hg.periodPoints2 eg hx).2 (ad_transpose_twisted_killing (h := countable_algebraicClosure_rat X) (hg.periodPoints2 eg hx) (by
    rw [hTransform, hg.twistMatrix eg, mulVec_mulVec, mul_assoc, hReverseMulOne, mul_one, ← mulVec_mulVec, t.p, mulVec_neg]))
  have hs : ∀ s ∈ c.s, ∃ i, s = auxNode i := fun s m => by
    obtain ⟨v, v0, hWitness⟩ := c.norm_charpoly_root_le s m
    have h2 := (hg.inv2 eg).monoElt (countable_algebraicClosure_rat X) v
    rw [hWitness, mulVec_smul, hTransform, mulVec_mulVec h, hReverseMulOne, one_mulVec] at h2
    exact t.exists_eq_weight_of_mem_eigenspace (mem_eigenspace_iff3.2 h2.symm) fun e => v0 (by rw [← one_mulVec v, ← eg, ← mulVec_mulVec, e, mulVec_zero])
  have hF : ∀ f, c.F f = ∑ i, f (auxNode i) • c.E (auxNode i) := fun f =>
    (c.ext f (∑ i, f (auxNode i) • fun x : ℝ => if x = auxNode i then (1 : ℝ) else 0) fun s m => by
      obtain ⟨i, rfl⟩ := hs s m
      simp [auxNode_injective.eq_iff]).trans (by simp only [map_sum, map_smul, RestIndex.E])
  let ι : SquareMatrix D.n ℚ →+* SquareMatrix D.n ℝ := (Rat.castHom ℝ).mapMatrix
  have inj : Function.Injective ι := Matrix.map_injective Rat.cast_injective
  have hMapRatSmul : ∀ (q : ℚ) M, ι (q • M) = (q : ℝ) • ι M := fun q M => Matrix.ext fun _ _ => Rat.cast_mul _ _
  have h2 : ∀ i, ∃ π, ι π = c.E (auxNode i) := fun i => by
    have := prod_mem (S := ι.range.comap c.F.toRingHom) (t := Finset.univ.erase i)
      (f := fun j => (((auxNode i - auxNode j)⁻¹ : ℚ) : ℝ) • (id - (auxNode j : ℝ) • 1)) fun j _ =>
        ⟨(auxNode i - auxNode j)⁻¹ • (ad D.L ℚ X - auxNode j • 1), by
          show _ = c.F _
          rw [hMapRatSmul, map_sub, hMapRatSmul, map_one, map_smul, map_sub, map_smul, map_one, c.id, ad_rat_cast_real]
          rfl⟩
    refine this.imp fun π e => e.trans (c.ext _ _ fun s m => ?_)
    obtain ⟨k, rfl⟩ := hs s m
    rw [Finset.prod_apply]
    by_cases e : k = i
    · rw [e, if_pos rfl]
      refine Finset.prod_eq_one fun j m => ?_
      have : (auxNode i : ℝ) - auxNode j ≠ 0 := sub_ne_zero.2 (Rat.cast_injective.ne (auxNode_injective.ne (Finset.ne_of_mem_erase m).symm))
      simp [this]
    · rw [if_neg (Rat.cast_injective.ne (auxNode_injective.ne e))]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨e, Finset.mem_univ k⟩) (by simp)
  choose π hπ using h2
  refine ⟨π, fun j => ?_, inj ?_, fun i j => inj ?_, fun s s0 => ?_⟩
  · have := c.proj_mulVec_of_eigen (a := auxNode 4) ((ha j).trans (by rw [show auxNode 4 = 1 by norm_num [auxNode], Rat.cast_one, one_smul]))
    rw [← hπ, show ι (π 4) *ᵥ _ = _ from realMatrix_mulVec_cast _ _] at this
    exact funext fun i => Rat.cast_injective (congrFun this i)
  · rw [map_sum, map_one, ← map_one c.F, hF]
    simp [hπ]
  · rw [map_mul, apply_ite ι, map_zero, hπ, hπ, RestIndex.E, RestIndex.E, ← map_mul, ← map_zero c.F, ← apply_ite c.F]
    refine c.ext _ _ fun s m => ?_
    obtain ⟨k, rfl⟩ := hs s m
    by_cases e : i = j
    · simp [e]
    · simpa [e, auxNode_injective.eq_iff] using fun (a : k = j) (b : k = i) => e (b.symm.trans a)
  have h3 := exp_ad_preserves_domain D ((-2 * Real.log s) • countable_algebraicClosure_rat X)
  rw [ad_smul, show (-2 * Real.log s) • ad D.L ℝ (countable_algebraicClosure_rat X) = c.F ((-2 * Real.log s) • id) by rw [map_smul, c.id], c.exp,
    show c.F _ = ι (∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a) by
      rw [hF, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hMapRatSmul, hπ, Rat.cast_zpow, ← Real.exp_log (zpow_pos (Rat.cast_pos.2 s0) _), Real.log_zpow]
      refine congrArg (Real.exp · • _) ?_
      simp only [auxNode, Pi.smul_apply, id, smul_eq_mul]
      push_cast
      ring] at h3
  generalize ∑ a : Fin 5, s ^ (2 - (a.val : ℤ)) • π a = α at h3
  refine ⟨(rank_of_isUnit α ((isUnit_iff_isUnit_det _).2 (Ne.isUnit fun e => h3.1.1.ne_zero ?_))).trans (Fintype.card_fin _),
    rfl, fun z => inj ?_, h3.2⟩
  · rw [← RingHom.map_det, e, map_zero]
  · have := h3.1.2 (countable_algebraicClosure_rat z)
    rw [show ι α *ᵥ _ = _ from realMatrix_mulVec_cast _ _, ad_rat_cast_real, ad_rat_cast_real] at this
    rw [map_mul, map_mul]
    exact this

theorem bound_of_adapted_basis_and_cusp (red : AdaptedPolynomialBasis) (sq : ultrafilterCuspApproach) : H.FiniteSiegelCellCover := fun D => by
  obtain ⟨c, PP, c0, h⟩ := red D
  obtain ⟨𝒞, h1, h2, h3⟩ := B.exists_level {y | ∃ P ∈ (PP : Set (IntGL D.n)), D.IntegralChangeOfBasis P c y} {a | H.HasGradingProjectors a} Datum2.NilpotentConeData.set fun 𝒰 hS => by
    obtain ⟨P, -, hP⟩ := (Ultrafilter.eventually_exists_mem_iff PP.finite_toSet).1 hS
    obtain ⟨a, b, x₀, h, p, q, -, -, -, ev⟩ := sq D P c ⊤ D.y₀ 𝒰 c0
      ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, fun _ _ => mem_realSpan_top⟩ (hP.mono fun y h => ⟨⟨h.1, mem_realSpan_top⟩, h⟩)
    exact ⟨a, intervalGrading p a fun j => (q j).2, mem_of_superset (ev 0 _ univ_mem) fun y ⟨x, m, t, ht, tr⟩ => ⟨t, ht, x, m.2, tr⟩⟩
  exact ⟨𝒞, h2, h1, fun y hy => (h y hy).imp fun γ k => ⟨k.1, h3 _ k.2⟩⟩

end PureShimura2.EntrywiseAnalyticAt.G
