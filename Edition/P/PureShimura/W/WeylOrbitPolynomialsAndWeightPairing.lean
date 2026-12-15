/- Reading edition
Defines the pairing of integer weights with coordinates and Weyl orbit polynomials, proves
finiteness of the Weyl group, injectivity of diagonal weight matrices, and recovers Weyl
elements from equal orbit polynomials.
-/

import P.PureShimura.J.JordanConjugacyOverFields
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R]
open SecondAuxIndex (WittMultiIndex IntLatticeAut AdmissibleRing IsRegularCoweight)
open IsLocalRing MvPolynomial
variable {Λ : AuxVar2 l} {y y₀ : Vec2 n R} {t t' : Fin l → R} {g u : SquareMatrix n R} {w : IntLatticeAut l}

def weightEval (v : Fin l → ℤ) (t : Fin l → R) : R := (fun k => (v k : R)) ⬝ᵥ t
theorem pairEval_single (k) (t : Fin l → R) : weightEval (Pi.single k 1) t = t k := by simp [weightEval, dotProduct, Pi.single_apply]
theorem pairEval_map_of_single {ω : IntLatticeEnd l} (h : ∀ k, weightEval (ω (Pi.single k 1)) t = t' k) (v) : weightEval (ω v) t = weightEval v t' := by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum]
  simp only [weightEval, dotProduct, ← h, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
theorem Std.weylGroup_finite (σ : Std H) : (weylSubmonoid H Λ : Set (IntLatticeEnd l)).Finite :=
  Set.Finite.of_injOn (f := fun (w : IntLatticeEnd l) b => w (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt}) (fun _ h b => (σ.weyl_preserves_weights_and_lattice h).1 _ ⟨b, rfl⟩)
    (fun _ _ _ _ e => (Pi.basisFun ℤ _).ext fun k => by
      obtain ⟨b, f⟩ := σ.base.1 k; rw [Pi.basisFun_apply, ← f]; exact congrFun e b) (Set.Finite.pi' fun _ => Set.finite_range _)
def weylOrbitPolynomial (s : Finset (IntLatticeEnd l)) (t : Fin l → R) : MvPolynomial (Option (Fin l)) R :=
  ∏ ω ∈ s, (X none - ∑ k, C (weightEval (ω (Pi.single k 1)) t) * X (some k))
variable (H) in
def ConjugateToCartanPlusPositive (y : Vec2 n R) (t : Fin l → R) : Prop :=
  ∃ g ∈ G H ⊤ (⊤ : Subring R), ∃ y₀ ∈ supportedOn2 H R {0}, g *ᵥ y - y₀ ∈ supportedOn2 H R (positiveHalfspace 1) ∧ ad H.L R y₀ = degree4 H t
section
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem map_orbitPoly (s) (t : Fin l → R) : map φ (weylOrbitPolynomial s t) = weylOrbitPolynomial s (φ ∘ t) := by simp [weylOrbitPolynomial, weightEval, dotProduct]
theorem mapMatrix_diagonalWeight (t : Fin l → R) : φ.mapMatrix (degree4 H t) = degree4 H (φ ∘ t) := by simp [degree4, diagonal_map, dotProduct]
theorem ConjugateToCartanPlusPositive.map (h2 : IsUnit (2 : R)) (h : ConjugateToCartanPlusPositive H y t) : ConjugateToCartanPlusPositive H (φ ∘ y) (φ ∘ t) :=
  let ⟨_, a, y₀, b, c, d⟩ := h
  ⟨_, map_mem_group φ h2 a, _, map_mem_weightSpace φ b, by rw [mapMatrix_mulVec_comp2]; exact fun i e => (map_sub φ _ _).symm.trans (map_mem_weightSpace φ c i e), by rw [← ad_map_ringHom, d, mapMatrix_diagonalWeight]⟩
end
theorem Std.diagonalWeight_injective (σ : Std H) (h : degree4 H t = degree4 H t') : t = t' := funext fun k => by
  obtain ⟨b, e⟩ := σ.base.1 k
  rw [← pairEval_single k t, ← pairEval_single k t', ← e]; exact congrFun (diagonal_injective h) b
theorem Std.rep (σ : Std H) (hg : g ∈ G H ⊤ ⊤) (h : g *ᵥ y ∈ supportedOn2 H R (natSmulCancels (l := l) 1)) : ∃ t, ConjugateToCartanPlusPositive H y t :=
  let ⟨p, a, b⟩ := exists_weight_zero_part (SecondAuxIndex.ones_coweight_regular σ) h; let ⟨t, c⟩ := σ.ad_weight_zero_eq_diagonal a; ⟨t, g, hg, p, a, b, c⟩
theorem mem_nonzero_of_mem_positive (h : y ∈ supportedOn2 H R (positiveHalfspace 1)) : y ∈ supportedOn2 H R {0}ᶜ := fun a b => h a (by simp [show H.wt a = 0 from not_not.1 b, positiveHalfspace])
theorem TaggedIndex.upper_mulVec_sub_mem_positive (γ : TaggedIndex H R) (hu : u ∈ Upper H Λ ⊤ 1) (h0 : y₀ ∈ supportedOn2 H R {0}) (h : y - y₀ ∈ supportedOn2 H R (positiveHalfspace 1)) : u *ᵥ y - y₀ ∈ supportedOn2 H R (positiveHalfspace 1) := by
  convert add_mem ((mem_stabilizers_of_nonneg_graded (γ.upper_mem_nonneg_graded hu)).1 _ h) (mulVec_mem_supportedOn_of_graded (γ.mem_upper_iff.1 hu).2 h0 (by rintro v a _ rfl; rw [add_zero]; exact a.2)) using 1
  rw [mulVec_sub, sub_mulVec, one_mulVec, sub_add_sub_cancel]
theorem Std.orbitPoly_eq_of_mem_weyl (σ : Std H) {ω} (h : ω ∈ weylSubmonoid H Λ) (e : ∀ v, weightEval (ω v) t = weightEval v t') : weylOrbitPolynomial (σ.weylGroup_finite (Λ := Λ)).toFinset t' = weylOrbitPolynomial (σ.weylGroup_finite (Λ := Λ)).toFinset t :=
  let ⟨ω', a, b, c⟩ := weylMonoid_le_invertible h
  Finset.prod_nbij' (ω * ·) (ω' * ·) (fun _ f => by simpa using mul_mem h (by simpa using f)) (fun _ f => by simpa using mul_mem a (by simpa using f))
    (fun _ _ => by simp only [← mul_assoc, c, one_mul]) (fun _ _ => by simp only [← mul_assoc, b, one_mul]) fun _ _ => by
      simp only [Module.End.mul_apply, e]
theorem exists_weyl_of_orbitPoly_eq [IsDomain R] {s : Finset (IntLatticeEnd l)} (h : 1 ∈ s) (e : weylOrbitPolynomial s t = weylOrbitPolynomial s t') : ∃ ω ∈ s, ∀ v, weightEval (ω v) t = weightEval v t' := by
  have := congrArg (aeval fun o : Option (Fin l) => (o.elim (∑ k, C (t' k) * X k) X : MvPolynomial (Fin l) R)) e
  simp only [weylOrbitPolynomial, map_prod] at this
  obtain ⟨ω, a, b⟩ := Finset.prod_eq_zero_iff.1 (this.trans (Finset.prod_eq_zero h (by simp [pairEval_single])))
  exact ⟨ω, a, pairEval_map_of_single fun k => Eq.symm (by simpa [Pi.single_apply, sub_eq_zero] using congrArg (eval (Pi.single k 1)) b)⟩
theorem ConjugateToCartanPlusPositive.int {A : Type} [CommRing A] (φ : A →+* R) (γ : TaggedIndex H R) {y : Vec2 n A} (h : ConjugateToCartanPlusPositive H (φ ∘ y) t) (a) : φ.IsIntegralElem (weightEval (H.wt a) t) := by
  obtain ⟨g, g1, p, -, p2, hStep16⟩ := h
  obtain ⟨g', -, g2, -⟩ := γ.G_le_units g1
  have h1 := ad_mem_graded_of_support p2
  rw [ad_sub, hStep16] at h1
  have h2 := congrArg (fun M => (g * M * g') a a) (aeval_self_charpoly (ad H.L R (φ ∘ y)))
  simp only [Polynomial.aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    fun i => (SemiconjBy.pow_right ((γ.G_le_heightSubmodule g1).1 (φ ∘ y)) i).eq, mul_assoc _ g, g2, mul_one, Matrix.sum_apply, Matrix.smul_apply,
    fun i => sub_eq_zero.1 (pow_sub_diagonal_pow_mem_positive h1 i a a (by simp [positiveHalfspace])), diagonal_pow, diagonal_apply_eq, mul_zero, zero_mul] at h2
  refine ⟨_, charpoly_monic (ad H.L A y), ?_⟩
  rw [← Polynomial.eval_map, ← charpoly_map, ← φ.mapMatrix_apply, ad_map_ringHom, Polynomial.eval_eq_sum_range]
  exact h2
theorem ConjugateToCartanPlusPositive.val {K : Type} [Field K] {O : ValuationSubring K} (δ : AdmissibleRing H O) {y : Vec2 n O} {t} (h : ConjugateToCartanPlusPositive H (O.subtype ∘ y) t) :
    ∃ t₀, O.subtype ∘ t₀ = t ∧ ConjugateToCartanPlusPositive H y t₀ := by
  obtain ⟨g, g1, p, p1, p2, hStep16⟩ := h
  obtain ⟨u, u1, _, r1, k, hAdjointPairs, hkAddTwo⟩ := exists_valuation_triangular_decomposition δ g1
  obtain ⟨z, -, rfl⟩ := SecondAuxIndex.mem_torus_iff.1 r1
  have h1 := (mem_stabilizers_of_nonneg_graded (T_le_heightSubmodule _ r1).2).1 _ ((δ.map O.subtype).upper_mulVec_sub_mem_positive u1 p1 p2)
  rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, ← hkAddTwo, mapMatrix_mulVec_comp2, show SecondAuxIndex.torusElement2 H z *ᵥ p = p from funext fun a => by
    by_cases e : H.wt a = 0 <;> simp [SecondAuxIndex.torusElement2, mulVec_diagonal, e, SecondAuxIndex.selectCoordinateBlock_zero, p1 a]] at h1
  obtain ⟨q, cartanForm_map_one, complement_mul_add⟩ := exists_weight_zero_part (SecondAuxIndex.ones_coweight_regular δ.standard_statement) (mem_weightSpace_of_injective _ O.subtype_injective (y := k *ᵥ y) (sub_add_cancel (O.subtype ∘ (k *ᵥ y)) p ▸
    add_mem (fun a b => h1 a fun c => b (le_of_lt c : 0 ≤ H.wt a ⬝ᵥ 1)) fun a b => p1 a fun c => b (c ▸ zero_mem (natSmulCancels (l := l) 1))))
  obtain ⟨t₀, theta_structure_properties⟩ := δ.standard_statement.ad_weight_zero_eq_diagonal cartanForm_map_one
  refine ⟨t₀, δ.standard_statement.diagonalWeight_injective ?_, k, hAdjointPairs, q, cartanForm_map_one, complement_mul_add, theta_structure_properties⟩
  rw [← mapMatrix_diagonalWeight, ← theta_structure_properties, ad_map_ringHom, ← hStep16, sub_eq_zero.1 (eq_zero_of_mem_support_and_compl (sub_mem (map_mem_weightSpace O.subtype cartanForm_map_one) p1) (mem_nonzero_of_mem_positive ?_))]
  convert sub_mem h1 (map_mem_weightSpace O.subtype complement_mul_add) using 1
  ext; simp
theorem exists_algClosure_lift {A K : Type} [CommRing A] [IsDomain A] [Field K] [IsAlgClosed K] (f : A →+* K) (i : Function.Injective f) :
    ∃ e : AlgebraicClosure (FractionRing A) →+* K, e.comp (algebraMap A _) = f := by
  let _ := (IsFractionRing.lift i : FractionRing A →+* K).toAlgebra
  let e : AlgebraicClosure (FractionRing A) →ₐ[FractionRing A] K := IsAlgClosed.lift
  exact ⟨e.toRingHom, RingHom.ext fun a => (e.commutes (algebraMap A _ a)).trans (IsFractionRing.lift_algebraMap i a)⟩
theorem ConjugateToCartanPlusPositive.model_hom_ext_of_projection {k : Type} [Field k] (γ : IsGoodRing H k) {y : Vec2 n k} {t t'} (h : ConjugateToCartanPlusPositive H y t) (h' : ConjugateToCartanPlusPositive H y t') :
    weylOrbitPolynomial (γ.standard_statement.weylGroup_finite (Λ := ⊤)).toFinset t' = weylOrbitPolynomial (γ.standard_statement.weylGroup_finite (Λ := ⊤)).toFinset t := by
  obtain ⟨g, g1, p, p1, p2, hStep16⟩ := h
  obtain ⟨f, f1, q, cartanForm_map_one, complement_mul_add, theta_structure_properties⟩ := h'
  obtain ⟨f', f2, -, hF⟩ := γ.G_le_units f1
  obtain ⟨u, u1, s, ⟨s1, w, s2, hS⟩, v, v1, e⟩ := γ.bruhat_decomposition (SecondAuxIndex.ones_coweight_regular γ.standard_statement) (SecondAuxIndex.ones_coweight_regular γ.standard_statement) (mul_mem g1 f2)
  obtain ⟨u', hLeMul, -, hU⟩ := γ.exists_inv_mem u1
  have h1 := mem_nonzero_of_mem_positive (γ.upper_mulVec_sub_mem_positive hLeMul p1 p2)
  rw [← mul_one g, ← hF, ← mul_assoc, e, mulVec_mulVec, mul_assoc u, mul_assoc u, ← mul_assoc u', hU, one_mul, ← mulVec_mulVec, ← mulVec_mulVec] at h1
  have h2 := sub_mem h1 (mulVec_mem_supportedOn_of_entries_zero (g := s) (S := {0}ᶜ) (fun a b c d => s2 a b fun z => d ((map_eq_zero_iff w w.injective).1 (z.symm.trans (not_not.1 c))))
    (mem_nonzero_of_mem_positive (γ.upper_mulVec_sub_mem_positive v1 cartanForm_map_one complement_mul_add)))
  rw [mulVec_sub s, sub_sub_sub_cancel_left] at h2
  have h3 := (γ.G_le_heightSubmodule s1).1 q
  rw [sub_eq_zero.1 (eq_zero_of_mem_support_and_compl (sub_mem (mulVec_mem_supportedOn_of_entries_zero (S := {0}) (S' := {0}) (fun a b c d => s2 a b fun z => c (z.trans ((congrArg w d).trans (map_zero w)))) cartanForm_map_one) p1) h2),
    hStep16, theta_structure_properties] at h3
  refine γ.standard_statement.orbitPoly_eq_of_mem_weyl hS (pairEval_map_of_single fun j => ?_)
  obtain ⟨b, hb⟩ := γ.standard_statement.base.1 j
  obtain ⟨a, ha⟩ := SecondAuxIndex.exists_ne_zero_of_mul_eq_one (γ.G_le_units s1).choose_spec.2.1 b
  have := congrFun₂ h3 a b
  rw [degree4, degree4, mul_diagonal, diagonal_mul, mul_comm, not_not.1 (mt (s2 a b) ha), hb] at this
  exact (mul_right_cancel₀ ha this).symm.trans (pairEval_single j t')

theorem invariantSeparation_of_gramBounds (reg : GramDeterminantAndGenerationBounds) : InvariantsSeparateCartanOrbits := fun n l H σ => by
  classical
  obtain ⟨c1, c0, h1⟩ := exists_good_field_bound reg σ
  obtain ⟨c2, -, h2⟩ := σ.std_properties
  replace h2 := h2 (c1 + c2) le_add_self
  have ex : ∀ (k : Type) [Field k] [IsAlgClosed k], IsUnit ((c1 + c2).factorial : k) → ∀ y : Vec2 n k, ∃ t, ConjugateToCartanPlusPositive H y t := fun k _ _ u y =>
    let ⟨γ, δ, hFlatRep⟩ := h1 _ le_self_add k u; let ⟨_, a, b⟩ := γ.exists_conj_into_nonpos δ (hFlatRep ⊤) y; σ.rep a b
  let A := MvPolynomial (Fin n) ℤ
  let K := AlgebraicClosure (FractionRing A)
  have u0 : IsUnit ((c1 + c2).factorial : K) := (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)).isUnit
  have hKCond := (h2 K u0).1
  obtain ⟨t, ht⟩ := ex K u0 (algebraMap A K ∘ X)
  obtain ⟨Ψ, hΨ⟩ : weylOrbitPolynomial (σ.weylGroup_finite (Λ := ⊤)).toFinset t ∈ Set.range (map (algebraMap A K)) := mem_range_map_iff_coeffs_subset.2 fun z hz => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hz
    obtain ⟨r, hr⟩ := (InfiniteGalois.mem_bot_iff_fixed (k := FractionRing A) ((weylOrbitPolynomial (σ.weylGroup_finite (Λ := ⊤)).toFinset t).coeff m)).2 fun τ => by
      have := ht.map τ.toRingEquiv.toRingHom hKCond.two
      rw [show τ.toRingEquiv.toRingHom ∘ algebraMap A K ∘ X = algebraMap A K ∘ X from funext fun i => τ.commutes (algebraMap A _ (X i))] at this
      exact (coeff_map τ.toRingEquiv.toRingHom _ m).symm.trans (congrArg (·.coeff m) ((map_orbitPoly _ _ _).trans (ht.model_hom_ext_of_projection hKCond this)))
    obtain ⟨a, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (x := r)).1 (isIntegral_algebraMap_iff.1 (show IsIntegral A (algebraMap _ K r) by
      have := map_orbitPoly (integralClosure A K).val.toRingHom (σ.weylGroup_finite (Λ := ⊤)).toFinset fun j => ⟨t j, by
        obtain ⟨b, e⟩ := σ.base.1 j
        exact pairEval_single j t ▸ e ▸ ht.int _ hKCond.toTaggedIndex b⟩
      exact (((coeff_map _ _ m).symm.trans (congrArg (·.coeff m) this)).trans hr.symm) ▸ Subtype.prop _))
    exact ⟨a, hr⟩
  have key : ∀ (k : Type) [Field k], IsUnit ((c1 + c2).factorial : k) → ∀ (y : Vec2 n k) s, ConjugateToCartanPlusPositive H y s →
      map (eval₂Hom (Int.castRingHom k) y) Ψ = weylOrbitPolynomial (σ.weylGroup_finite (Λ := ⊤)).toFinset s := fun k _ u y s hs => by
    obtain ⟨K', _, _, ι, i⟩ : ∃ (K' : Type) (_ : Field K') (_ : IsAlgClosed K') (ι : MvPolynomial (k ⊕ Fin n) ℤ →+* K'), Function.Injective ι :=
      ⟨AlgebraicClosure (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)), inferInstance, inferInstance,
        (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).comp (algebraMap _ _), (algebraMap (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)) _).injective.comp
          (IsFractionRing.injective _ (FractionRing (MvPolynomial (k ⊕ Fin n) ℤ)))⟩
    obtain ⟨O, β, lam, hBetaSpec, hLamSpec⟩ := exists_valuationSubring_residue_lift (eval₂Hom (Int.castRingHom k) (Sum.elim id y)) (fun a => ⟨X (Sum.inl a), eval₂_X _ _ _⟩) ι i
    obtain ⟨e, he⟩ := exists_algClosure_lift (ι.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom) (i.comp (rename_injective _ Sum.inr_injective))
    let β' := β.comp (rename (R := ℤ) (Sum.inr : Fin n → k ⊕ Fin n)).toRingHom
    replace he : e.comp (algebraMap A K) = O.subtype.comp β' := he.trans (RingHom.ext fun a => (hBetaSpec _).symm)
    have hl : lam.comp (eval₂Hom (Int.castRingHom k) y) = (residue O).comp β' := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      simpa [β'] using hLamSpec (X (Sum.inr i))
    obtain ⟨γ, δ⟩ := h2 O (isUnit_of_map_unit (residue O) _ (by rw [map_natCast, ← map_natCast lam]; exact u.map lam))
    obtain ⟨t₀, t1, t2⟩ := ConjugateToCartanPlusPositive.val δ (y := β' ∘ X) (by
      have := ht.map e hKCond.two
      rwa [← Function.comp_assoc, ← RingHom.coe_comp, he] at this)
    have hResidueMap := t2.map (residue O) γ.two
    rw [← Function.comp_assoc, ← RingHom.coe_comp, ← hl, show lam.comp _ ∘ X = lam ∘ y from funext fun i => by simp] at hResidueMap
    refine map_injective lam lam.injective ?_
    rw [MvPolynomial.map_map, hl, ← MvPolynomial.map_map, MvPolynomial.map_injective _ O.subtype_injective
      (show MvPolynomial.map O.subtype (MvPolynomial.map β' Ψ) = MvPolynomial.map O.subtype (weylOrbitPolynomial (σ.weylGroup_finite (Λ := ⊤)).toFinset t₀) by
        rw [MvPolynomial.map_map, ← he, ← MvPolynomial.map_map, hΨ, map_orbitPoly, map_orbitPoly, t1]), map_orbitPoly, map_orbitPoly]
    exact (hs.map lam (h2 k u).1.two).model_hom_ext_of_projection (γ.map (residue O)) hResidueMap
  refine ⟨c1 + c2, by omega, fun _ => ⟨Ψ.coeffs, fun k _ ok => ?_⟩⟩
  have γ := (h2 k ok.unit').1
  refine ⟨fun P hP g hg y => ?_, fun y y' a a' e => ?_⟩
  · obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hP
    let φ := algebraMap k (AlgebraicClosure k)
    have u : IsUnit ((c1 + c2).factorial : AlgebraicClosure k) := map_natCast φ _ ▸ ok.unit'.map φ
    obtain ⟨s, f, f1, f2⟩ := ex _ u (φ ∘ (g *ᵥ y))
    have := congrArg (·.coeff m) ((key _ u _ s ⟨f, f1, f2⟩).trans (key _ u (φ ∘ y) s ⟨_, mul_mem f1 (map_mem_group φ γ.two ((K_eq_G_top γ.two).le hg)), by
      rwa [← mulVec_mulVec, mapMatrix_mulVec_comp2]⟩).symm)
    rw [coeff_map, coeff_map] at this
    refine φ.injective ?_
    rw [map_aeval, map_aeval, RingHom.ext_int (φ.comp _) (Int.castRingHom _)]
    exact this
  obtain ⟨s, hs⟩ := σ.ad_weight_zero_eq_diagonal (y := y) a
  obtain ⟨s', hs'⟩ := σ.ad_weight_zero_eq_diagonal (y := y') a'
  obtain ⟨ω, hOmegaEq, hOmegaSpec⟩ := exists_weyl_of_orbitPoly_eq (by simp) ((key k ok.unit' y' s' ⟨1, one_mem _, y', a', by simp, hs'⟩).symm.trans
    ((MvPolynomial.ext _ _ fun m => by
      rw [coeff_map, coeff_map]
      exact (em (Ψ.coeff m = 0)).elim (fun z => by simp [z]) fun z => (e _ (coeff_mem_coeffs m z)).symm).trans
      (key k ok.unit' y s ⟨1, one_mem _, y, a, by simp, hs⟩)))
  obtain ⟨g, g1, w, g2, rfl⟩ := γ.exists_monomial_of_lattice (Λ := ⊤) (by simpa using hOmegaEq)
  obtain ⟨g', -, hGPrimeSpec, -⟩ := γ.G_le_units g1
  refine ⟨g, γ.mem_normalizer2 ⟨g1, w, g2, by simpa using hOmegaEq⟩, sub_eq_zero.1 (γ.inj ?_)⟩
  rw [ad_sub, (γ.G_le_heightSubmodule g1).1.ad_mulVec_eq_conj hGPrimeSpec, hs, hs', show g * degree4 H s = degree4 H s' * g from Matrix.ext fun p q => ?_, mul_assoc, hGPrimeSpec, mul_one, sub_self]
  rw [degree4, degree4, mul_diagonal, diagonal_mul, mul_comm]
  exact (em (H.wt p = w (H.wt q))).elim (fun z => by rw [z]; exact congrArg (· * _) (hOmegaSpec _).symm) fun z => by rw [g2 p q z, mul_zero, mul_zero]

end PureShimura2.FiniteGrowthAlgebra
