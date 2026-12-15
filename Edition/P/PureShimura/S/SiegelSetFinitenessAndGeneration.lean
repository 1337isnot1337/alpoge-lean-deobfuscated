/- Reading edition
Shows finitely many integral automorphisms connect two Siegel-type regions, that the
region condition persists with halved constant near a point, and deduces finite generation
of congruence subgroups.
-/

import P.PureShimura.G.GaloisConjugationAxiomsForThetaModels
import P.PureShimura.T.TracePairingAlongGeodesics
import P.PureShimura.S.SiegelFinitenessReductionLemmas
import P.PureShimura.L.LatticeActionImages

set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.SiegelSetFinitenessAndGeneration
open Matrix Filter Topology PureShimura2.L
variable {D : Datum2}

theorem uniform_genus_bound_of_auxiliaries (s1 : Siegel2.WeightedSlTwoNormEstimate) (hMinorNorm : Siegel2.ReducedBoundProperties) (hSubst4 : Siegel2.TraceBoundedConjugatesInSet) (P P' : IntGL D.n) {c : ℝ} (c0 : 0 < c) :
    {γ | IsAut2 D.L D.y₀ γ ∧ ∃ y, D.IntegralChangeOfBasis P c y ∧ D.IntegralChangeOfBasis P' c (act2 γ y)}.Finite := by
  obtain ⟨C, hC⟩ := hSubst4 (Fin D.n ⊕ Fin D.n) c c0
  obtain ⟨c', -, pd⟩ := s1 (Fin D.n ⊕ Fin D.n) c c0
  refine ((PrimeFiltrationFamily.finite_bounded_int_matrices (C * (D.n + D.n + 1 : ℕ))).preimage (f := fun γ : IntGL D.n => (P'⁻¹ * γ * P).1)
    (Units.val_injective.comp ((mul_left_injective P).comp (mul_right_injective P'⁻¹))).injOn).subset ?_
  rintro γ ⟨a, y, ⟨-, χ, w⟩, -, χ', w'⟩ i j
  have e : (hgZero2 ℝ (P'⁻¹ * γ * P))ᵀ * ((hgZero2 ℝ P')ᵀ * D.twistedKillingForm (act2 γ y) * hgZero2 ℝ P') * hgZero2 ℝ (P'⁻¹ * γ * P) =
      (hgZero2 ℝ P)ᵀ * D.twistedKillingForm y * hgZero2 ℝ P := by
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, ← cast_integral_matrix_mul, mul_assoc P'⁻¹, mul_inv_cancel_left, cast_integral_matrix_mul, transpose_mul,
      show D.twistedKillingForm (act2 γ y) = -(killingMatrix2 D.L ℝ * twistMatrix D.L (hgZero2 ℝ γ *ᵥ y)) from rfl, harm.twistMatrix (cast_matrix_intertwines_ad a) (cast_integral_matrix_inv_products γ).1,
      show D.twistedKillingForm y = -(killingMatrix2 D.L ℝ * twistMatrix D.L y) from rfl]
    linear_combination (norm := noncomm_ring) -((hgZero2 ℝ P)ᵀ * cast_matrix_preserves_killing (R := ℝ) a * twistMatrix D.L y * hgZero2 ℝ P) -
      (hgZero2 ℝ P)ᵀ * (hgZero2 ℝ γ)ᵀ * killingMatrix2 D.L ℝ * hgZero2 ℝ γ * twistMatrix D.L y * (cast_integral_matrix_inv_products (R := ℝ) γ).2 * hgZero2 ℝ P
  have W := ((hMinorNorm _ _ c _ _ c0 w).2 _ _ w').2
  have u := (pd _ _ W).1.det_pos.ne'.isUnit
  change |((P'⁻¹ * γ * P).1 i j : ℝ)| ≤ _
  generalize P'⁻¹ * γ * P = δ at e ⊢
  generalize (hgZero2 ℝ P)ᵀ * D.twistedKillingForm y * hgZero2 ℝ P = Q at e W u
  generalize (hgZero2 ℝ P')ᵀ * D.twistedKillingForm (act2 γ y) * hgZero2 ℝ P' = Q' at e W u
  have hDeltaSpec := (cast_integral_matrix_inv_products (R := ℝ) δ).1
  have z : Siegel2.intMatrixToReal2 (fromBlocks 0 δ⁻¹.1 δ.1 0) = fromBlocks 0 (hgZero2 ℝ δ⁻¹) (hgZero2 ℝ δ) 0 := by
    rw [Siegel2.intMatrixToReal2, fromBlocks_map, Matrix.map_zero _ Int.cast_zero]
  have k : (Siegel2.intMatrixToReal2 (fromBlocks 0 δ⁻¹.1 δ.1 0))ᵀ * fromBlocks Q 0 0 Q' = fromBlocks Q 0 0 Q' * Siegel2.intMatrixToReal2 (fromBlocks 0 δ⁻¹.1 δ.1 0) := by
    rw [z, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply,
      show (hgZero2 ℝ δ)ᵀ * Q' = Q * hgZero2 ℝ δ⁻¹ by rw [← e, mul_assoc, hDeltaSpec, mul_one], show (hgZero2 ℝ δ⁻¹)ᵀ * Q = Q' * hgZero2 ℝ δ by
        rw [← e, ← mul_assoc, ← mul_assoc, ← transpose_mul, hDeltaSpec, transpose_one, one_mul]]
    simp
  refine hC _ _ _ {fromBlocks 0 δ⁻¹.1 δ.1 0} W (by positivity) ?_ _ rfl ?_ (.inr i) (.inl j)
  · rintro _ rfl
    rw [k, mul_assoc (fromBlocks Q 0 0 Q'), z, fromBlocks_multiply 0, hDeltaSpec, (cast_integral_matrix_inv_products δ).2]
    simp only [mul_zero, zero_mul, add_zero, zero_add, fromBlocks_one, mul_one, mul_nonsing_inv _ u, trace_one]
    simp
  · rw [mul_assoc, k, nonsing_inv_mul_cancel_left _ _ u]
    exact Submodule.subset_span ⟨_, rfl, rfl⟩

theorem siegel_condition_eventually_half {P : IntGL D.n} {c : ℝ} (c0 : 0 < c) {y : Vec2 D.n ℝ} (h : D.IntegralChangeOfBasis P c y) : ∀ᶠ x in 𝓝 y, x ∈ D.X → D.IntegralChangeOfBasis P (c / 2) x := by
  obtain ⟨-, χ, -, hChiSpec, hChiAux, hTernaryWeights⟩ := h
  have cm : Continuous fun x => (hgZero2 ℝ P)ᵀ * D.twistedKillingForm x * hgZero2 ℝ P := (continuous_const.mul (continuous_const.mul
    (continuous_const.add ((continuous_ad2.pow 2).const_smul (2 : ℝ)))).neg).mul continuous_const
  filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => (((cm.matrix_elem i j).abs.const_mul (c / 2)).tendsto y).eventually_le_const
    (u := χ i) (by linarith [hChiSpec i, hChiAux i j]), (isCompact_sphere (0 : Vec2 D.n ℝ) 1).eventually_forall_of_forall_eventually
    (x₀ := y) (P := fun x m => c / 2 * ∑ i, χ i * m i ^ 2 < m ⬝ᵥ ((hgZero2 ℝ P)ᵀ * D.twistedKillingForm x * hgZero2 ℝ P) *ᵥ m) fun m s =>
      (isOpen_lt (by fun_prop) (continuous_snd.dotProduct ((cm.comp continuous_fst).matrix_mulVec continuous_snd))).mem_nhds
        (lt_of_lt_of_le (mul_lt_mul_of_pos_right (half_lt_self c0) ((Function.ne_iff.1 (Metric.ne_of_mem_sphere s one_ne_zero)).elim
          fun i z => Finset.sum_pos' (fun i _ => mul_nonneg (hChiSpec i).le (sq_nonneg _))
            ⟨i, Finset.mem_univ i, mul_pos (hChiSpec i) (sq_pos_of_ne_zero z)⟩)) (hTernaryWeights m))] with x a b m
  refine ⟨m, χ, isHermitian_conjTranspose_mul_mul _ (hodgeMetric_posDef2 (mem_periods_of_mem_domain m)).1, hChiSpec, a, fun v => ?_⟩
  by_cases d : v = 0
  · simp [d]
  have := b _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) d))
  have k : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 d)
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul] at this
  refine le_of_mul_le_mul_left (le_of_mul_le_mul_left (le_trans (le_of_eq ?_) this.le) k) k
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul, RCLike.ofReal_real_eq_id, id]; ring

theorem finitely_generated_of_assembly (s1 : Siegel2.WeightedSlTwoNormEstimate) (hMinorNorm : Siegel2.ReducedBoundProperties) (hSubst4 : Siegel2.TraceBoundedConjugatesInSet) (red : AdaptedPolynomialBasis) : FinitelyGeneratedOfDegree2 := fun D M m0 => by
  obtain ⟨c, PP, c0, r⟩ := red D
  have l1 : ∀ γ, γ ∈ D.level2 1 ↔ IsAut2 D.L D.y₀ γ := fun γ => ((canonical_heights_holds3 D 1).1 γ).trans (and_iff_left fun _ _ => one_dvd _)
  have hFiniteUnion := PP.finite_toSet.biUnion fun P _ => PP.finite_toSet.biUnion fun P' _ => uniform_genus_bound_of_auxiliaries s1 hMinorNorm hSubst4 P P' (half_pos c0)
  have : Group.FG (D.level2 1) := (Group.fg_iff_subgroup_fg _).2 ((Subgroup.fg_iff _).2 ⟨_, le_antisymm ((Subgroup.closure_le _).2
      (Set.iUnion₂_subset fun _ _ => Set.iUnion₂_subset fun _ _ γ a => (l1 γ).2 a.1)) fun γ a => by_contra fun z => by
    generalize hH : Subgroup.closure (G := IntGL D.n) _ = H at z
    let V := interior {x | x ∈ D.X → ∃ P ∈ PP, D.IntegralChangeOfBasis P (c / 2) x}
    have o : ∀ p : IntGL D.n → Prop, IsOpen (⋃ δ ∈ {δ | δ ∈ D.level2 1 ∧ p δ}, act2 δ ⁻¹' V) := fun p => isOpen_biUnion fun δ _ =>
      isOpen_interior.preimage (continuous_const.matrix_mulVec continuous_id)
    have q : ∀ y ∈ D.X, ∃ δ ∈ D.level2 1, act2 δ y ∈ V := fun y hy => (r y hy).imp fun δ ⟨b, P, p, k⟩ =>
      ⟨(l1 δ).2 (((canonical_heights_holds3 D 3).1 δ).1 b).1, mem_interior_iff_mem_nhds.2 ((siegel_condition_eventually_half c0 k).mono fun x u v => ⟨P, p, u v⟩)⟩
    obtain ⟨β, b, k⟩ := q _ (mem_connectedComponentIn D.mem)
    have x := PrimeFiltrationFamily.arithmetic_action_mem_domain ((l1 β).1 b) (mem_connectedComponentIn D.mem)
    obtain ⟨y, hy, u, v⟩ := (isPreconnected_connectedComponentIn : IsPreconnected D.X) _ _ (o (· ∈ H)) (o (· ∉ H))
      (fun y hy => (q y hy).elim fun δ k => (em (δ ∈ H)).imp (fun e => Set.mem_biUnion ⟨k.1, e⟩ k.2)
        fun e => Set.mem_biUnion ⟨k.1, e⟩ k.2)
      ⟨_, x, Set.mem_biUnion (x := 1) ⟨one_mem _, one_mem _⟩ (by rwa [Set.mem_preimage, PrimeFiltrationFamily.arithmeticAction_one_apply])⟩
      ⟨_, PrimeFiltrationFamily.arithmetic_action_mem_domain ((l1 _).1 (inv_mem a)) x, Set.mem_biUnion (x := γ) ⟨a, z⟩ (by
        rwa [Set.mem_preimage, ← PrimeFiltrationFamily.arithmeticAction_mul_apply, mul_inv_cancel, PrimeFiltrationFamily.arithmeticAction_one_apply])⟩
    obtain ⟨δ, ⟨d1, d2⟩, d3⟩ := Set.mem_iUnion₂.1 u
    obtain ⟨ε, ⟨e1, e2⟩, hMemEps⟩ := Set.mem_iUnion₂.1 v
    obtain ⟨P, p, p'⟩ := interior_subset d3 (PrimeFiltrationFamily.arithmetic_action_mem_domain ((l1 δ).1 d1) hy)
    obtain ⟨P', s, s'⟩ := interior_subset hMemEps (PrimeFiltrationFamily.arithmetic_action_mem_domain ((l1 ε).1 e1) hy)
    refine e2 ((H.mul_mem_cancel_right (inv_mem d2)).1 (hH.le (Subgroup.subset_closure (Set.mem_biUnion p (Set.mem_biUnion s
      ⟨(l1 _).1 (mul_mem e1 (inv_mem d1)), _, p', ?_⟩)))))
    rwa [← PrimeFiltrationFamily.arithmeticAction_mul_apply, inv_mul_cancel_right], hFiniteUnion⟩)
  have : NeZero M := ⟨m0.ne'⟩
  have : ((D.level2 M).subgroupOf (D.level2 1)).FiniteIndex := Subgroup.finiteIndex_of_le
    (H := ((GeneralLinearGroup.map (Int.castRingHom (ZMod M))).comp (D.level2 1).subtype).ker) fun γ k =>
      ((canonical_heights_holds3 D M).1 γ).2 ⟨(l1 γ).1 γ.2, fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (by
        rw [show ((γ.1.1 i j : ℤ) : ZMod M) = (1 : SquareMatrix D.n (ZMod M)) i j from congrArg (fun g : GL _ _ => g.1 i j) k]
        simp [one_apply])⟩
  exact (Group.fg_iff_subgroup_fg _).1 (Group.fg_of_surjective (f := (Subgroup.subgroupOfEquivOfLe
    fun γ k => (l1 γ).2 (((canonical_heights_holds3 D M).1 γ).1 k).1).toMonoidHom) (MulEquiv.surjective _))

end PureShimura2.scaleFactor5.SiegelSetFinitenessAndGeneration
