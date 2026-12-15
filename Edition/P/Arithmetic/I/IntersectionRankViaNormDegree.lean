/- Reading edition
Computes the dimension of a two-polynomial quotient from a norm degree and uses valuations
at infinity to identify it with the monic polynomial’s degree.
-/

module
public import P.Arithmetic.R.RationalPolynomialBijectionReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.RationalValues2
namespace IntersectionRankAtInfinity
open Polynomial Module

theorem injective_of_det_ne_zero2 {R M ι : Type*} [CommRing R] [IsDomain R] [AddCommGroup M]
    [Module R M] [Finite ι] (b : Basis ι R M) {f : M →ₗ[R] M} (hf : LinearMap.det f ≠ 0) :
    Function.Injective f := by
  classical
  cases nonempty_fintype ι
  rw [← LinearMap.det_toMatrix b] at hf
  intro u v huv
  apply b.repr.injective
  apply DFunLike.coe_injective
  apply Matrix.mulVec_injective_of_det_ne_zero hf
  rw [LinearMap.toMatrix_mulVec_repr, LinearMap.toMatrix_mulVec_repr, huv]

theorem finrank_coker_eq_nat_degree_det {K M ι : Type*} [Field K] [AddCommGroup M]
    [Module K[X] M] [Module K M] [IsScalarTower K K[X] M] [Finite ι] (b : Basis ι K[X] M)
    (f : M →ₗ[K[X]] M) (hf : LinearMap.det f ≠ 0) :
    finrank K (M ⧸ LinearMap.range f) = (LinearMap.det f).natDegree := by
  classical
  cases nonempty_fintype ι
  let N := LinearMap.range f
  let e : M ≃ₗ[K[X]] N := LinearEquiv.ofInjective f (injective_of_det_ne_zero2 b hf)
  have h : finrank K[X] N = finrank K[X] M := e.finrank_eq.symm
  let a := Submodule.smithNormalFormCoeffs b h
  let b' := Submodule.smithNormalFormTopBasis b h
  let exists_fourth_roots := Submodule.smithNormalFormBotBasis b h
  let e' : M ≃ₗ[K[X]] N := b'.equiv exists_fourth_roots (Equiv.refl _)
  have hfe : f = N.subtype ∘ₗ (e : M →ₗ[K[X]] N) := by ext; rfl
  have hdiag : LinearMap.det (N.subtype ∘ₗ (e' : M →ₗ[K[X]] N)) = ∏ i, a i := by
    rw [← LinearMap.det_toMatrix b', ← Matrix.det_diagonal]
    congr 1
    refine Matrix.ext fun i j => ?_
    rw [LinearMap.toMatrix_apply]
    rcases eq_or_ne i j with rfl | hij
    · simp [e', exists_fourth_roots, b', a, Submodule.smithNormalFormBotBasis_def]
    · simp [e', exists_fourth_roots, b', a, Submodule.smithNormalFormBotBasis_def, hij]
  have hRes2 : Associated (LinearMap.det f) (∏ i, a i) := by
    rw [hfe, ← hdiag]
    exact LinearMap.associated_det_comp_equiv _ _ _
  have ha : ∀ i, a i ≠ 0 := Submodule.smithNormalFormCoeffs_ne_zero b h
  have : ∀ i, Module.Finite K (K[X] ⧸ Ideal.span ({a i} : Set K[X])) := fun i =>
    (AdjoinRoot.powerBasis (ha i)).finite
  rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hRes2),
    natDegree_prod _ _ fun i _ => ha i, Submodule.finrank_quotient_eq_sum K b h]
  congr with i
  exact (AdjoinRoot.powerBasis (ha i)).finrank

theorem finrank_quotient_eq_nat_degree_norm {K : Type*} [Field K] (F Φ : K[X][X])
    (b : Basis (Fin F.natDegree) K[X] (K[X][X] ⧸ Ideal.span {F}))
    (hN : Algebra.norm K[X] (Ideal.Quotient.mk (Ideal.span {F}) Φ) ≠ 0) :
    finrank K (K[X][X] ⧸ Ideal.span {F, Φ}) =
      (Algebra.norm K[X] (Ideal.Quotient.mk (Ideal.span {F}) Φ)).natDegree := by
  classical
  set s := Ideal.Quotient.mk (Ideal.span {F}) Φ
  have h1 : Ideal.span {F, Φ} = Ideal.span {F} ⊔ Ideal.span {Φ} := by
    rw [Set.insert_eq, Ideal.span_union]
  have h2 : (Ideal.span {Φ}).map (Ideal.Quotient.mkₐ K (Ideal.span {F})) = Ideal.span {s} := by
    rw [Ideal.map_span, Set.image_singleton]; rfl
  let e1 : (K[X][X] ⧸ Ideal.span {F, Φ}) ≃ₐ[K] (K[X][X] ⧸ Ideal.span {F}) ⧸ Ideal.span {s} :=
    ((Ideal.quotientEquivAlgOfEq K h1).trans
      (DoubleQuot.quotQuotEquivQuotSupₐ K (Ideal.span {F}) (Ideal.span {Φ})).symm).trans
      (Ideal.quotientEquivAlgOfEq K h2)
  have hr : (Ideal.span {s}).restrictScalars K =
      (LinearMap.range (LinearMap.mulLeft K[X] s)).restrictScalars K := by
    ext y
    simp [Ideal.mem_span_singleton', mul_comm]
  rw [e1.toLinearEquiv.finrank_eq,
    ← (Submodule.Quotient.restrictScalarsEquiv K (Ideal.span {s})).finrank_eq,
    (Submodule.quotEquivOfEq _ _ hr).finrank_eq,
    (Submodule.Quotient.restrictScalarsEquiv K _).finrank_eq,
    finrank_coker_eq_nat_degree_det b]
  · rfl
  · exact hN

theorem map_norm_adjoin_root_mk {R S : Type*} [CommRing R] [CommRing S] [Nontrivial S] (φ : R →+* S) {F : R[X]}
    (hF : F.Monic) (g : R[X]) :
    φ (Algebra.norm R (AdjoinRoot.mk F g)) =
      Algebra.norm S (AdjoinRoot.mk (F.map φ) (g.map φ)) := by
  classical
  have hF' : (F.map φ).Monic := hF.map φ
  have hd : (F.map φ).natDegree = F.natDegree := hF.natDegree_map φ
  let b := AdjoinRoot.powerBasisAux' hF
  let b' := (AdjoinRoot.powerBasisAux' hF').reindex (finCongr hd)
  have hb : ∀ j, b j = AdjoinRoot.mk F (X ^ (j : ℕ)) := fun j => by
    rw [map_pow, AdjoinRoot.mk_X]; exact (AdjoinRoot.powerBasis' hF).basis_eq_pow j
  have hb' : ∀ j, b' j = AdjoinRoot.mk (F.map φ) (X ^ (j : ℕ)) := fun j => by
    rw [map_pow, AdjoinRoot.mk_X, Basis.reindex_apply]
    exact (AdjoinRoot.powerBasis' hF').basis_eq_pow _
  rw [Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det b', RingHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
    Algebra.leftMulMatrix_eq_repr_mul, hb, hb', ← map_mul, ← map_mul, Basis.repr_reindex_apply,
    AdjoinRoot.powerBasisAux'_repr_apply_to_fun, AdjoinRoot.powerBasisAux'_repr_apply_to_fun,
    AdjoinRoot.modByMonicHom_mk, AdjoinRoot.modByMonicHom_mk, ← coeff_map, map_modByMonic φ hF,
    Polynomial.map_mul, Polynomial.map_pow, map_X]
  rfl

theorem norm_x_sub_c_eq_prod_root_sub {L : Type*} [Field L] {G : L[X]} (hG : G.Monic)
    (hs : G.roots.card = G.natDegree) (σ : L) :
    Algebra.norm L (AdjoinRoot.mk G (X - C σ)) = (G.roots.map fun ρ => ρ - σ).prod := by
  classical
  let pb := AdjoinRoot.powerBasis hG.ne_zero
  have hMin2 : minpoly L pb.gen = G := by
    rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.minpoly_root hG.ne_zero, hG.leadingCoeff, inv_one,
      C_1, mul_one]
  have hsplit : G = (G.roots.map fun ρ => X - C ρ).prod := by
    conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hs]
    rw [hG.leadingCoeff, C_1, one_mul]
  have hAuxBound6 : AdjoinRoot.mk G (X - C σ) = pb.gen - algebraMap L _ σ := by
    rw [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.powerBasis_gen]; rfl
  have hFourK :
      algebraMap L (Matrix (Fin pb.dim) (Fin pb.dim) L) σ = Matrix.scalar (Fin pb.dim) σ := by
    ext i j
    simp [Matrix.algebraMap_matrix_apply, Matrix.diagonal_apply]
  rw [hAuxBound6, Algebra.norm_eq_matrix_det pb.basis, map_sub, AlgHom.commutes, hFourK, ← neg_sub,
    Matrix.det_neg,
    ← Matrix.eval_charpoly, charpoly_leftMulMatrix, hMin2, Fintype.card_fin,
    AdjoinRoot.powerBasis_dim, ← hs]
  have heval : eval σ G = (G.roots.map fun ρ => σ - ρ).prod := by
    conv_lhs => rw [hsplit]
    simp [eval_multiset_prod, Multiset.map_map]
  rw [heval, ← Multiset.card_map (fun ρ => σ - ρ), ← Multiset.prod_map_neg, Multiset.map_map]
  simp

theorem norm_eq_prod_eval_roots {L : Type*} [Field L] [IsAlgClosed L] {G : L[X]} (hG : G.Monic)
    (g : L[X]) :
    Algebra.norm L (AdjoinRoot.mk G g) = (G.roots.map g.eval).prod := by
  have hs : ∀ p : L[X], p.roots.card = p.natDegree := fun p =>
    (splits_iff_card_roots.1 (IsAlgClosed.splits p))
  have hg := C_leadingCoeff_mul_prod_multiset_X_sub_C (hs g)
  set c := g.leadingCoeff
  set t := g.roots
  have hfin : finrank L (AdjoinRoot G) = G.roots.card := by
    rw [(AdjoinRoot.powerBasis hG.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hs]
  rw [← hg, map_mul, map_mul, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq,
    Algebra.norm_algebraMap, map_multiset_prod, map_multiset_prod, Multiset.map_map,
    Multiset.map_map]
  simp only [Function.comp_def, norm_x_sub_c_eq_prod_root_sub hG (hs G), eval_mul, eval_C,
    eval_multiset_prod, Multiset.map_map, eval_sub, eval_X]
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hfin,
    Multiset.prod_map_prod_map]

theorem aeval_aeval_eq_eval_map3 {K A : Type*} [Field K] [CommRing A] [Algebra K A] (x y : A)
    (P : K[X][X]) : aevalAeval x y P = (P.map (aeval x).toRingHom).eval y := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, Polynomial.map_add, eval_add]
  | monomial n a => simp

theorem valuation_aeval_of_not_mem {K L : Type*} [Field K] [Field L] [Algebra K L] (B : ValuationSubring L)
    (hK : ∀ c : K, algebraMap K L c ∈ B) {x : L} (hx : x ∉ B) {p : K[X]} (hp : p ≠ 0) :
    B.valuation (aeval x p) = B.valuation x ^ p.natDegree := by
  have hx1 : 1 < B.valuation x := lt_of_not_ge fun h => hx ((B.valuation_le_one_iff x).1 h)
  have hle : ∀ c : K, B.valuation (algebraMap K L c) ≤ 1 := fun c => B.valuation_le_one ⟨_, hK c⟩
  have hlead : B.valuation (algebraMap K L p.leadingCoeff) = 1 := by
    have hu : IsUnit (⟨_, hK p.leadingCoeff⟩ : B) := by
      refine IsUnit.of_mul_eq_one (⟨_, hK p.leadingCoeff⁻¹⟩ : B) (Subtype.ext ?_)
      simp only [map_inv₀, Subring.coe_one]
      exact mul_inv_cancel₀ ((_root_.map_ne_zero _).2 (leadingCoeff_ne_zero.2 hp))
    exact (B.valuation_eq_one_iff _).1 hu
  rw [aeval_eq_sum_range, Finset.sum_range_succ, Valuation.map_add_eq_of_lt_right]
  · rw [Algebra.smul_def, map_mul, map_pow, coeff_natDegree, hlead, one_mul]
  · rw [Algebra.smul_def, map_mul, map_pow, coeff_natDegree, hlead, one_mul]
    refine Valuation.map_sum_lt _ (pow_ne_zero _ (zero_lt_one.trans hx1).ne') fun i hi => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    calc B.valuation (algebraMap K L (p.coeff i)) * B.valuation x ^ i ≤ B.valuation x ^ i :=
          mul_le_of_le_one_left' (hle _)
      _ < B.valuation x ^ p.natDegree := pow_lt_pow_right₀ hx1 (Finset.mem_range.1 hi)

theorem exists_valuation_subring_excluding_x (K : Type*) [Field K] :
    ∃ B : ValuationSubring (AlgebraicClosure (RatFunc K)),
      (∀ c : K, algebraMap K _ c ∈ B) ∧ algebraMap (RatFunc K) _ RatFunc.X ∉ B := by
  classical
  let O := (RatFunc.inftyValuation K).valuationSubring
  let f : O →+* AlgebraicClosure (RatFunc K) :=
    (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K))).comp O.subtype
  obtain ⟨B, hB, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨B, fun c => ?_, fun hX => ?_⟩
  · have hc : algebraMap K (RatFunc K) c ∈ O := by
      rw [Valuation.mem_valuationSubring_iff]
      rcases eq_or_ne c 0 with rfl | hc
      · simp
      · rw [RatFunc.algebraMap_eq_C, RatFunc.inftyValuation.C K hc]
    have := hB ⟨_, hc⟩
    rw [IsScalarTower.algebraMap_apply K (RatFunc K) (AlgebraicClosure (RatFunc K))]
    exact this
  · have hXZero : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
    have ht : (RatFunc.X : RatFunc K)⁻¹ ∈ O := by
      rw [Valuation.mem_valuationSubring_iff, ← one_div, RatFunc.inftyValuation.X_inv]
      exact le_of_lt (by decide)
    have hu : IsUnit (f.codRestrict B.toSubring hB ⟨_, ht⟩) := by
      refine IsUnit.of_mul_eq_one (⟨_, hX⟩ : B) (Subtype.ext ?_)
      change algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K)) (RatFunc.X⁻¹) *
        algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K)) RatFunc.X = 1
      rw [← map_mul, inv_mul_cancel₀ hXZero, map_one]
    obtain ⟨w, hw⟩ := (IsLocalHom.map_nonunit _ hu).exists_right_inv
    have hwAux2 : (w : RatFunc K) = RatFunc.X := by
      have := congrArg Subtype.val hw
      simp only [Subring.coe_one] at this
      exact ((inv_mul_eq_one₀ hXZero).1 this).symm
    have := (Valuation.mem_valuationSubring_iff _ _).1 w.2
    rw [hwAux2, RatFunc.inftyValuation.X] at this
    exact absurd this (by decide)

end IntersectionRankAtInfinity

open Polynomial Module

theorem intersection_rank_at_infinity : IntersectionRankAtInfinity := by
  intro K _ _ F Φ hF hΦ
  classical
  obtain ⟨B, hK, hx⟩ := IntersectionRankAtInfinity.exists_valuation_subring_excluding_x K
  set x : AlgebraicClosure (RatFunc K) := algebraMap (RatFunc K) _ RatFunc.X
  let φ : K[X] →+* AlgebraicClosure (RatFunc K) := (aeval x).toRingHom
  have hx0 : B.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 fun h => hx (h ▸ B.zero_mem)
  have hx1 : 1 < B.valuation x := lt_of_not_ge fun h => hx ((B.valuation_le_one_iff x).1 h)
  have hFAux2 : (F.map φ).Monic := hF.map φ
  have hcard : (F.map φ).roots.card = F.natDegree := by
    rw [splits_iff_card_roots.1 (IsAlgClosed.splits _), hF.natDegree_map]
  have hProdBound := IntersectionRankAtInfinity.map_norm_adjoin_root_mk φ hF Φ
  rw [IntersectionRankAtInfinity.norm_eq_prod_eval_roots hFAux2] at hProdBound
  have hRoot5 : ∀ ρ ∈ (F.map φ).roots, B.valuation ((Φ.map φ).eval ρ) = B.valuation x := by
    intro ρ hρ
    have h0 : aevalAeval x ρ F = 0 := by
      rw [IntersectionRankAtInfinity.aeval_aeval_eq_eval_map3]
      exact (mem_roots hFAux2.ne_zero).1 hρ
    have h := hΦ _ B x ρ hK hx h0
    rwa [IntersectionRankAtInfinity.aeval_aeval_eq_eval_map3, map_div₀, div_eq_one_iff_eq hx0] at h
  set N := Algebra.norm K[X] (AdjoinRoot.mk F Φ)
  have hV5 : B.valuation (φ N) = B.valuation x ^ F.natDegree := by
    rw [hProdBound, map_multiset_prod, Multiset.map_map,
      Multiset.map_congr rfl (f := ⇑B.valuation ∘ fun ρ => eval ρ (map φ Φ))
        (g := fun _ => B.valuation x) fun ρ hρ => hRoot5 ρ hρ,
      Multiset.map_const', Multiset.prod_replicate, hcard]
  have hNNeZero : N ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero] at hV5
    exact pow_ne_zero _ hx0 hV5.symm
  have hdeg : B.valuation (φ N) = B.valuation x ^ N.natDegree :=
    IntersectionRankAtInfinity.valuation_aeval_of_not_mem B hK hx hNNeZero
  have hd : N.natDegree = F.natDegree :=
    pow_right_injective₀ (zero_lt_iff.2 hx0) hx1.ne' (hdeg.symm.trans hV5)
  rw [IntersectionRankAtInfinity.finrank_quotient_eq_nat_degree_norm F Φ (AdjoinRoot.powerBasisAux' hF) hNNeZero]
  exact hd

end ArithmeticCore.Deduction2.RationalValues2
