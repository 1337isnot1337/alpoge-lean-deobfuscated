/- Reading edition
Uses specialization of valuation centers and local differential coordinates extending
independent cotangent elements to establish the ideal sheaf valuative condition at the
corresponding weight.
-/

module
public import P.Arithmetic.I.IdealSheafHeightTransferStatements
public import P.Arithmetic.L.LocalRingsAndPointEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.IdealSheafHeightBounds
open AlgebraicGeometry Module IsLocalRing ArithmeticCore.V.SchemeSetting2 Variety2

namespace DeriveCotangentCriterion

private theorem exists_affineOpen_mem2 {k : Type} [Field k] {V : Variety2 k} (x : V.X) :
    ∃ U : V.X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

private theorem exists_derivation_lift_of_injective {A K k : Type} [CommRing A] [Field K] [CommRing k]
    [Algebra k K] (ρ : A →+* K) (hρ : Function.Injective ρ) (δ : Derivation k K K)
    (hδ : ∀ a, ∃ b, ρ b = δ (ρ a)) : ∃ δ' : Derivation ℤ A A, ∀ a, ρ (δ' a) = δ (ρ a) := by
  choose f hf using hδ
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_, map_one_eq_zero' := ?_, leibniz' := ?_ },
    hf⟩
  · intro a b
    apply hρ
    simp only [hf, map_add]
  · intro m a
    apply hρ
    simp only [hf, map_zsmul, eq_intCast, Int.cast_id]
  · apply hρ
    simp [hf]
  · intro a b
    apply hρ
    simp only [LinearMap.coe_mk, AddHom.coe_mk, hf, map_mul, smul_eq_mul, map_add,
      Derivation.leibniz]

private theorem map_binaryValuesInput2 {S S' A K : Type} [CommRing S] [CommRing S'] [CommRing A] [CommRing K]
    [Algebra S A] [Algebra S' K] (ρ : A →+* K) {n : ℕ} (δ' : Fin n → Derivation S A A)
    (δ : Fin n → Derivation S' K K) (hδ : ∀ i a, ρ (δ' i a) = δ i (ρ a)) (u : Fin n → A) :
    ρ (jacobianDet4 δ' u) = jacobianDet4 δ fun i => ρ (u i) := by
  unfold jacobianDet4
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [hδ]

private theorem det_mem_subring3 {K : Type} [CommRing K] (S : Subring K) {n : ℕ}
    (M : Matrix (Fin n) (Fin n) K) (h : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply]
  exact S.sum_mem fun σ _ => by
    rw [Units.smul_def]
    exact S.zsmul_mem (S.prod_mem fun i _ => h _ _) _

private theorem det_eq_submatrix_of_identity_rows {R : Type} [CommRing R] {m n : ℕ} (l : Fin m ↪ Fin n)
    (M : Matrix (Fin n) (Fin n) R)
    (hM : ∀ a ∉ Set.range l, ∀ b, M a b = if a = b then 1 else 0) :
    M.det = (M.submatrix l l).det := by
  classical
  let e : Fin m ⊕ {a // a ∉ Set.range l} ≃ Fin n :=
    (Equiv.sumCongr (Equiv.ofInjective l l.injective) (Equiv.refl _)).trans
      (Equiv.sumCompl (· ∈ Set.range l))
  have he₁ : ∀ i, e (Sum.inl i) = l i := fun i => rfl
  have he₂ : ∀ c, e (Sum.inr c) = c.1 := fun c => rfl
  have h₂₁ : (M.submatrix e e).toBlocks₂₁ = 0 := by
    ext c j
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.submatrix_apply, he₁, he₂,
      Matrix.zero_apply]
    simp only [hM c.1 c.2, ite_eq_right_iff]
    exact fun h => absurd ⟨j, h.symm⟩ c.2
  have h₂₂ : (M.submatrix e e).toBlocks₂₂ = 1 := by
    ext c c'
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.submatrix_apply, he₂, Matrix.one_apply,
      hM c.1 c.2, Subtype.ext_iff]
  rw [← Matrix.det_submatrix_equiv_self e, ← Matrix.fromBlocks_toBlocks (M.submatrix e e), h₂₁,
    h₂₂, Matrix.det_fromBlocks_one₂₂, Matrix.mul_zero, sub_zero]
  rfl

private theorem specializes_of_valuation_inclusion {X : Scheme.{0}} [IsIntegral X] {x x' : X} (U : X.affineOpens)
    (hx : x ∈ U.1) (hx' : x' ∈ U.1) {O O' : ValuationSubring X.functionField} (hle : O' ≤ O)
    (hmax : ∀ a ∈ maximalIdeal (X.presheaf.stalk x), O.valuation (algebraMap _ _ a) < 1)
    (hdom : Dominates2 O' (algebraMap (X.presheaf.stalk x') X.functionField)) : x ⤳ x' := by
  rw [specializes_iff_forall_open]
  intro W hW hxPrimeMem2
  by_contra hxW
  obtain ⟨f, hBasicLe, hxMemBasic⟩ := U.2.exists_basicOpen_le (V := ⟨W, hW⟩) ⟨x', hxPrimeMem2⟩ hx'
  have : Nonempty U.1 := ⟨⟨x, hx⟩⟩
  have hxf : x ∉ X.basicOpen f := fun h => hxW (hBasicLe h)
  rw [Scheme.mem_basicOpen X f x hx] at hxf
  rw [Scheme.mem_basicOpen X f x' hx'] at hxMemBasic
  obtain ⟨e, he⟩ := hxMemBasic
  have hlt := hmax _ ((IsLocalRing.mem_maximalIdeal _).2 hxf)
  rw [Scheme.algebraMap_germ_eq_germToFunctionField,
    ← Scheme.algebraMap_germ_eq_germToFunctionField (X := X) hx', ← he] at hlt
  set ρ := algebraMap (X.presheaf.stalk x') X.functionField
  have h0 : ρ e ≠ 0 := fun h => by
    have h1 := congrArg ρ e.mul_inv
    rw [map_mul, h, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have hinv : (ρ e)⁻¹ ∈ O := by
    rw [← map_units_inv]
    exact hle (hdom.1 _)
  have hWitness := (O.valuation_le_one_iff _).2 hinv
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 h0))] at hWitness
  exact not_le.2 hlt hWitness

private theorem ideal_germ_of_specializes {k : Type} [Field k] {V : Variety2 k}
    {Y : V.X.IdealSheafData} {x x' : V.X} (h : x ⤳ x') {f : V.K} (hf : f ∈ idealGerms Y x') :
    f ∈ idealGerms Y x := by
  obtain ⟨U, hx'U, a, ha, rfl⟩ := hf
  have hxU : x ∈ U.1 := h.mem_open U.1.isOpen hx'U
  have : Nonempty U.1 := ⟨⟨x, hxU⟩⟩
  refine ⟨U, hxU, a, ha, ?_⟩
  rw [Scheme.algebraMap_germ_eq_germToFunctionField, Scheme.algebraMap_germ_eq_germToFunctionField]

private theorem exists_local_dual_derivations {k : Type} [Field k] {V : Variety2 k}
    (hKaehlerRank3 : Module.rank V.K Ω[V.K⁄k] = V.dim) (hExistsSigma : WedgeSumCollapse) {x : V.X}
    {v : Fin V.dim → V.K} (hli : LinearIndependent V.K fun l => KaehlerDifferential.D k V.K (v l))
    (hRegularExpand : ∀ f, IsRegularAt2 x f → ∃ c : Fin V.dim → V.K, (∀ l, IsRegularAt2 x (c l)) ∧
      KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (v l)) :
    ∃ d : Fin V.dim → Derivation k V.K V.K, (∀ i l, d l (v i) = if i = l then 1 else 0) ∧
      (∀ (c g : Fin V.dim → V.K) f, KaehlerDifferential.D k V.K f =
        ∑ i, c i • KaehlerDifferential.D k V.K (g i) → ∀ l, d l f = ∑ i, c i * d l (g i)) ∧
      (∀ l f, IsRegularAt2 x f → IsRegularAt2 x (d l f)) ∧ ∀ w, wedge2 w = jacobianDet4 d w • wedge2 v := by
  have hfin : Module.finrank V.K Ω[V.K⁄k] = V.dim := Module.finrank_eq_of_rank_eq hKaehlerRank3
  have : FiniteDimensional V.K Ω[V.K⁄k] := FiniteDimensional.of_rank_eq_nat hKaehlerRank3
  have hSpanTop : Submodule.span V.K (Set.range fun l => KaehlerDifferential.D k V.K (v l)) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hfin])
  let b : Basis (Fin V.dim) V.K Ω[V.K⁄k] := Basis.mk hli hSpanTop.ge
  have hb : ∀ l, b l = KaehlerDifferential.D k V.K (v l) := fun l => Basis.mk_apply _ _ _
  let d : Fin V.dim → Derivation k V.K V.K :=
    fun l => (b.coord l).compDer (KaehlerDifferential.D k V.K)
  have hd : ∀ l f, d l f = b.repr (KaehlerDifferential.D k V.K f) l := by
    intro l f
    simp [d, Basis.coord_apply]
  refine ⟨d, fun i l => ?_, fun c g f hf l => ?_, fun l f hf => ?_, fun w => ?_⟩
  · rw [hd, ← hb, b.repr_self, Finsupp.single_apply]
  · rw [hd, hf, map_sum]
    simp [hd]
  · obtain ⟨c, hc, hcf⟩ := hRegularExpand f hf
    have hdc : d l f = c l := by
      rw [hd, hcf]
      simp [← hb, Finsupp.single_apply]
    exact hdc ▸ hc l
  · obtain ⟨s, hs⟩ := hExistsSigma k V.K V.K V.dim v (fun a => ⟨fun l => d l a, by
      simp only [Algebra.algebraMap_self, RingHom.id_apply, hd, ← hb]
      exact (b.sum_repr _).symm⟩) 1 (fun _ => 1) (fun _ => w)
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Finset.univ_unique, Finset.sum_singleton,
      one_smul] at hs
    have hL := congrArg (exteriorPower.alternatingMapLinearEquiv b.det) hs
    rw [map_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      exteriorPower.alternatingMapLinearEquiv_apply_ιMulti] at hL
    have hWitness : (fun i => KaehlerDifferential.D k V.K (v i)) = ⇑b := funext fun i => (hb i).symm
    rw [hWitness, b.det_self, smul_eq_mul, mul_one] at hL
    have hInputEq : jacobianDet4 d w = s := by
      rw [← hL, b.det_apply, jacobianDet4, ← Matrix.det_transpose]
      congr 1
    rw [hInputEq]
    exact hs

private theorem exists_valuation_wedge_decomposition {k : Type} [Field k] [NumberField k] {V : Variety2 k}
    (hDiffBasis2 : LocalCoordDifferentialBasis) (hCoreAux2 : ClosedPointParametersExist) (hLocalCriterion2 : SelectUnitJacobianSubframe)
    (hKaehlerRank3 : KaehlerRankEqDim) (hExistsSigma : WedgeSumCollapse) {U : V.X.affineOpens} {s : ℕ}
    {t : Fin s → V.K} (ht : AffineCoordinates U t) {x x' : V.X} (hxU : x ∈ U.1) (hx'U : x' ∈ U.1)
    (hxPrimeClosure : IsClosed ({x'} : Set V.X)) {O O' : ValuationSubring V.K} (hle : O' ≤ O)
    (hdom : Dominates2 O' (algebraMap (V.X.presheaf.stalk x') V.K))
    (hreg : ∀ f, IsRegularAt2 x f → f ∈ O) {η : ⋀[V.K]^V.dim Ω[V.K⁄k]} (hη : IsRegularFormAt2 x η)
    {m : ℕ} {z : Fin m → V.X.presheaf.stalk x'} (hz : IsCotangentIndependent z) :
    ∃ (u : Fin V.dim → V.K) (σ : V.K) (l : Fin m ↪ Fin V.dim), σ ∈ O ∧ (∀ a, u a ∈ O) ∧
      (∀ a, u a ≠ 0) ∧ η = σ • wedge2 u ∧ ∀ i, u (l i) = algebraMap _ V.K (z i) := by
  set ρ := algebraMap (V.X.presheaf.stalk x') V.K with hRhoDef
  have hρ : Function.Injective ρ := IsFractionRing.injective (V.X.presheaf.stalk x') V.K
  have hMemO : ∀ f, IsRegularAt2 x' f → f ∈ O := fun f ⟨a, ha⟩ => ha ▸ hle (hdom.1 a)
  have hAllT : ∀ y ∈ U.1, ∀ j, IsRegularAt2 y (t j) := fun y hy j =>
    (ht (t j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) y hy
  obtain ⟨I, hli, hRegularExpand⟩ := hDiffBasis2 k V U s t x ht hxU
  obtain ⟨dualData, -, -, hDualCoord, hDualSpec4⟩ := exists_local_dual_derivations (hKaehlerRank3 k V) hExistsSigma hli hRegularExpand
  obtain ⟨T, c, w, hc, hw, rfl⟩ := hη
  have hSumSmul : ∑ a, c a • wedge2 (w a) = (∑ a, c a * jacobianDet4 dualData (w a)) • wedge2 (fun l => t (I l)) := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hDualSpec4 (w a), smul_smul]
  have hSumMem10 : ∑ a, c a * jacobianDet4 dualData (w a) ∈ O := sum_mem fun a _ =>
    mul_mem (hreg _ (hc a)) (det_mem_subring3 O.toSubring _ fun i j => hreg _ (hDualCoord _ _ (hw a i)))
  obtain ⟨I', hLinIndep, hCoordEq⟩ := hDiffBasis2 k V U s t x' ht hx'U
  obtain ⟨d, hdt, hDerivSpec, hdCoord, hDerivEq⟩ := exists_local_dual_derivations (hKaehlerRank3 k V) hExistsSigma hLinIndep hCoordEq
  have hdt' : ∀ i l, d l (t (I' i)) = if i = l then 1 else 0 := hdt
  have hJx : jacobianDet4 d (fun l => t (I l)) ∈ O :=
    det_mem_subring3 O.toSubring _ fun i j => hMemO _ (hdCoord _ _ (hAllT x' hx'U _))
  choose d' hd' using fun l => exists_derivation_lift_of_injective ρ hρ (d l) fun a => hdCoord l _ ⟨a, rfl⟩
  choose y hy using fun i => hAllT x' hx'U (I' i)
  have hDual : ∀ i l, d' l (y i) = if i = l then 1 else 0 := by
    intro i l
    apply hρ
    rw [hd', hy, hdt']
    split_ifs <;> simp
  obtain ⟨p, hpMem, hpSpec⟩ := hCoreAux2 k V x' hxPrimeClosure
  have hunit : IsUnit (jacobianDet4 d' p) := by
    choose e he hed using fun i => hpSpec (t (I' i)) (hAllT x' hx'U (I' i))
    choose e' hOneLeE4 using fun i l => (he i l : ∃ a, ρ a = e i l)
    have hInverse : ∀ i j, ∑ l, e i l * d j (ρ (p l)) = if i = j then 1 else 0 := by
      intro i j
      rw [← hdt' i j]
      exact (hDerivSpec (e i) (fun l => ρ (p l)) _ (hed i) j).symm
    have hDetUnit : ρ ((Matrix.of e').det * jacobianDet4 d' p) = 1 := by
      unfold jacobianDet4
      rw [← Matrix.det_mul, RingHom.map_det, ← Matrix.det_one (R := V.K) (n := Fin V.dim)]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply, Matrix.of_apply,
        map_mul, hd']
      rw [Matrix.one_apply]
      simp only [← hOneLeE4] at hInverse
      exact hInverse i j
    exact IsUnit.of_mul_eq_one_right _ (hρ (hDetUnit.trans (map_one ρ).symm))
  obtain ⟨l, hl⟩ := hLocalCriterion2 (V.X.presheaf.stalk x') V.dim m d' p z hpMem hunit hz
  let u' : Fin V.dim → V.X.presheaf.stalk x' := Function.extend l z y
  have hExtendRange : ∀ i, u' (l i) = z i := fun i => l.injective.extend_apply z y i
  have hExtendOutside : ∀ a ∉ Set.range l, u' a = y a := fun a ha => Function.extend_apply' z y a ha
  have hInputEq : jacobianDet4 d' u' = jacobianDet4 (d' ∘ l) z := by
    unfold jacobianDet4
    rw [det_eq_submatrix_of_identity_rows l]
    · congr 1
      ext i j
      simp [Matrix.submatrix_apply, hExtendRange]
    · intro a ha b
      simp only [Matrix.of_apply, hExtendOutside a ha, hDual]
  have hUnit : IsUnit (jacobianDet4 d' u') := by
    rw [hInputEq]
    exact hl
  obtain ⟨J, hJEq⟩ := hUnit
  have hJK : jacobianDet4 d (fun a => ρ (u' a)) = ρ J := by rw [hJEq, map_binaryValuesInput2 ρ d' d hd' u']
  have hRhoNe : ρ J ≠ 0 := fun h => by
    have h1 := congrArg ρ J.mul_inv
    rw [map_mul, h, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have hInvMem : (ρ J)⁻¹ ∈ O := by
    rw [← map_units_inv]
    exact hle (hdom.1 _)
  refine ⟨fun a => ρ (u' a), (∑ a, c a * jacobianDet4 dualData (w a)) * jacobianDet4 d (fun l => t (I l)) * (ρ J)⁻¹, l,
    mul_mem (mul_mem hSumMem10 hJx) hInvMem, fun a => hle (hdom.1 _), fun a h0 => hRhoNe ?_, ?_,
    fun i => congrArg ρ (hExtendRange i)⟩
  · rw [← hJK]
    unfold jacobianDet4
    exact Matrix.det_eq_zero_of_row_eq_zero a fun j => by simp only [Matrix.of_apply, h0, map_zero]
  · rw [hSumSmul, hDerivEq (fun l => t (I l)), hDerivEq (fun a => ρ (u' a)), hJK, smul_smul, smul_smul,
      inv_mul_cancel_right₀ hRhoNe]

end DeriveCotangentCriterion

open DeriveCotangentCriterion in
theorem derive_cotangent_criterion : DeriveCotangentCriterion := by
  unfold DeriveCotangentCriterion CotangentLogCanonicalCriterion IsLogCanonical IsLogCanonicalWithIdeal
  intro hOrthogonalCore hCoreAux2 hCoreStep hDiffBasis2 hExistsSigma hLocalCriterion2 hKaehlerRank3 _ k _ _ V Y r hY
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    obtain ⟨x₀⟩ : Nonempty V.X := inferInstance
    obtain ⟨U, hx0U⟩ := exists_affineOpen_mem2 x₀
    obtain ⟨x, -, hxSpec, -⟩ := hOrthogonalCore k V U ⊤ ⟨x₀, hx0U⟩ fun _ _ => trivial
    obtain ⟨z, hz, hLocal64⟩ := hY x (by rw [Scheme.IdealSheafData.support_bot]; trivial) hxSpec
    have hzZero : ∀ i, z i = 0 := by
      intro i
      obtain ⟨U', hMemOpen5, a, ha, hGerm⟩ := hLocal64 i
      simp only [Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, Ideal.mem_bot] at ha
      subst ha
      apply stalk_algebraMap_injective x
      rw [← hGerm]
      simp
    exact (IsLocalRing.mem_maximalIdeal _).1 (hz.2 (fun _ => 1) (by simp [hzZero]) 0) isUnit_one
  · intro h
    obtain ⟨x₀⟩ : Nonempty V.X := inferInstance
    have h1 := congrArg (fun I : V.X.IdealSheafData => x₀ ∈ I.support) h
    simp only [Scheme.IdealSheafData.support_top, Scheme.IdealSheafData.support_bot] at h1
    have h2 : x₀ ∈ (⊥ : TopologicalSpace.Closeds V.X) := by
      rw [h1]
      trivial
    simp [← SetLike.mem_coe] at h2
  · intro x O _ hreg hmax η hη j hj
    rw [NNRat.num_natCast, NNRat.den_natCast]
    simp only [pow_one]
    obtain ⟨U, hxU⟩ := exists_affineOpen_mem2 x
    obtain ⟨s, t, ht⟩ := hCoreStep k V U ⟨x, hxU⟩
    obtain ⟨x', hx'U, hxPrimeClosure, O', hle, hdom⟩ :=
      hOrthogonalCore k V U O ⟨x, hxU⟩ fun f hf => hreg f (hf x hxU)
    have hSpecializes : x ⤳ x' := specializes_of_valuation_inclusion U hxU hx'U hle hmax hdom
    have hjMem : j ∈ O := by
      obtain ⟨U', hMemOpen5, a, -, rfl⟩ := hj
      exact hreg _ ⟨_, rfl⟩
    by_cases hxSupport5 : x ∈ Y.support
    · obtain ⟨z, hz, hLocal64⟩ := hY x' (hSpecializes.mem_closed Y.support.isClosed hxSupport5) hxPrimeClosure
      obtain ⟨u, σ, l, hσ, hSigmaProp4, hu0, hCoordSpec13, hul⟩ :=
        exists_valuation_wedge_decomposition hDiffBasis2 hCoreAux2 hLocalCriterion2 hKaehlerRank3 hExistsSigma ht hxU hx'U hxPrimeClosure hle hdom hreg hη hz
      obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (algebraMap _ V.K (z i))
      have hAlgMapNe : algebraMap _ V.K (z i₀) ≠ 0 := hul i₀ ▸ hu0 (l i₀)
      refine ⟨u, σ * ∏ a, u a, _, ideal_germ_of_specializes hSpecializes (hLocal64 i₀), hAlgMapNe, ?_, ?_⟩
      · rw [mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.2 fun a _ => hu0 a)]
        exact hCoordSpec13
      · rw [mul_div_assoc, mul_div_assoc]
        refine mul_mem hjMem (mul_mem hσ ?_)
        have hpos : 0 < O.valuation (algebraMap _ V.K (z i₀)) ^ (r + 1) :=
          pow_pos (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hAlgMapNe)) _
        rw [← O.valuation_le_one_iff, map_div₀, map_pow, div_le_one₀ hpos, map_prod]
        calc ∏ a, O.valuation (u a) ≤ ∏ a ∈ Finset.univ.map l, O.valuation (u a) :=
              Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ _)
                fun a _ _ => (O.valuation_le_one_iff _).2 (hSigmaProp4 a)
          _ = ∏ i, O.valuation (algebraMap _ V.K (z i)) := by
              rw [Finset.prod_map]
              exact Finset.prod_congr rfl fun i _ => by rw [hul]
          _ ≤ ∏ _i : Fin (r + 1), O.valuation (algebraMap _ V.K (z i₀)) :=
              Finset.prod_le_prod fun i _ => hi₀ i
          _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · rw [Scheme.IdealSheafData.mem_support_iff_of_mem hxU, Scheme.mem_zeroLocus_iff] at hxSupport5
      push Not at hxSupport5
      obtain ⟨a, ha, hxa⟩ := hxSupport5
      rw [Scheme.mem_basicOpen _ _ _ hxU] at hxa
      have hGermProp : IsUnitAt2 x (algebraMap _ V.K (V.X.presheaf.germ U.1 x hxU a)) :=
        isUnitAt_algebraMap_iff.2 hxa
      obtain ⟨u, σ, -, hσ, hSigmaProp4, hu0, hCoordSpec13, -⟩ :=
        exists_valuation_wedge_decomposition hDiffBasis2 hCoreAux2 hLocalCriterion2 hKaehlerRank3 hExistsSigma ht hxU hx'U hxPrimeClosure hle hdom hreg hη
          (z := Fin.elim0) ⟨fun i => i.elim0, fun _ _ i => i.elim0⟩
      refine ⟨u, σ * ∏ a, u a, _, ⟨U, hxU, a, ha, rfl⟩, hGermProp.1, ?_, ?_⟩
      · rw [mul_div_cancel_right₀ _ (Finset.prod_ne_zero_iff.2 fun a _ => hu0 a)]
        exact hCoordSpec13
      · rw [div_eq_mul_inv, ← inv_pow]
        exact mul_mem (mul_mem hjMem (mul_mem hσ (prod_mem fun a _ => hSigmaProp4 a)))
          (pow_mem (hreg _ hGermProp.2.2) _)

end ArithmeticCore.Complete2.IdealSheafHeightBounds
