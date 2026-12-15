/- Reading edition
Defines a power series lifting property and, assuming a Hensel style regularity statement,
proves Jordan decomposition conjugacy, torus conjugacy through Weyl representatives, and
semisimple conjugacy into the weight zero part over algebraically closed fields.
-/

import P.PureShimura.V.ValuativeGroupDecompositionLemmas
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R]
open SecondAuxIndex (WittMultiIndex IntLatticeAut AdmissibleRing IsRegularCoweight)
open IsLocalRing PowerSeries
variable {Λ : AuxVar2 l}

theorem TaggedIndex.torus_mul_upper_mem_graded (γ : TaggedIndex H R) {t u : SquareMatrix n R} (ht : t ∈ T H ⊤) (hu : u ∈ Upper H Λ ⊤ 1) :
    t * u ∈ heightSubmodule H R (natSmulCancels (l := l) 1) ∧ ∃ b ∈ heightSubmodule H R (natSmulCancels (l := l) 1), t * u * b = 1 :=
  let ⟨_, a, b, _⟩ := T_le_units ht; let ⟨_, c, d, _⟩ := γ.exists_inv_mem hu
  ⟨mul_mem (T_le_heightSubmodule _ ht) (γ.U_le_heightSubmodule (fun _ _ e => e.2.le) hu), _, mul_mem (γ.U_le_heightSubmodule (fun _ _ e => e.2.le) c) (T_le_heightSubmodule _ a), SecondAuxIndex.mul_inv_pair b d⟩
theorem mul_supported {A B : Type} [CommRing A] [CommRing B] (φ : R →+* A) (ψ : A →+* B) (g : SquareMatrix n R) :
    ψ.mapMatrix (φ.mapMatrix g) = (ψ.comp φ).mapMatrix g := rfl
variable (H Λ R) in
def powerSeriesHenselProperty : Prop := (∀ t₀ ∈ T H (⊤ : Subring R⟦X⟧), (∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1)) →
    ∀ g ∈ G H Λ (⊤ : Subring R⟦X⟧), EntrywiseCongrMod (.span {X}) g t₀ → ∃ k ∈ G H Λ (⊤ : Subring R⟦X⟧), ∃ t ∈ T H (⊤ : Subring R⟦X⟧),
      EntrywiseCongrMod (.span {X}) k 1 ∧ k * g = t * k) ∧
  ∀ y₀ y : Vec2 _ R⟦X⟧, IsZeroWeightSupported H y₀ → (∀ i, H.wt i ≠ 0 → IsUnit (ad H.L R⟦X⟧ y₀ i i)) → (∀ i, (y - y₀) i ∈ Ideal.span {(X : R⟦X⟧)}) →
    ∃ k ∈ H.K (⊤ : Subring R⟦X⟧), EntrywiseCongrMod (.span {X}) k 1 ∧ IsZeroWeightSupported H (k *ᵥ y)
theorem exists_good_field_bound (reg : GramDeterminantAndGenerationBounds) (σ : Std H) : ∃ c, 0 < c ∧ ∀ c', c ≤ c' → ∀ (k : Type) [Field k], IsUnit (c'.factorial : k) →
    IsGoodRing H k ∧ AdmissibleRing H k ∧ ∀ Λ, powerSeriesHenselProperty H k Λ :=
  let ⟨c, a, b⟩ := σ.std_properties; let ⟨d, _, e⟩ := reg n l H σ
  ⟨c + d, by omega, fun c' f k _ u => ⟨(b c' (by omega) k u).1, (b c' (by omega) k u).2, fun Λ =>
    e Λ k⟦X⟧ _ (SecondAuxIndex.withinBounds_top_of_factorial (SecondAuxIndex.factorial_le_tensorPow (by omega) (map_natCast (C : k →+* k⟦X⟧) c'.factorial ▸ u.map (C : k →+* k⟦X⟧))))⟩⟩
variable {k : Type} [Field k] (γ : IsGoodRing H k) (δ : AdmissibleRing H k)
include γ δ
theorem IsGoodRing.exists_weyl_conj_of_torus_conj {t t' h : SquareMatrix n k} (ht : t ∈ T H ⊤) (ht' : t' ∈ T H ⊤) (hh : h ∈ G H Λ ⊤) (e : h * t = t' * h) :
    ∃ s ∈ weylNormalizerSubmonoid H k Λ, s * t = t' * s := by
  obtain ⟨u, u1, s, s1, v, v1, rfl⟩ := γ.bruhat_decomposition (SecondAuxIndex.ones_coweight_regular γ.standard_statement) (SecondAuxIndex.ones_coweight_regular γ.standard_statement) hh
  obtain ⟨y, hY, y2⟩ := SecondAuxIndex.torus_mul_unipotent_eq ht' u1
  obtain ⟨u', hLeMul3, -, hUPrimeSpec⟩ := γ.exists_inv_mem u1
  obtain ⟨v', v2, v3, -⟩ := γ.exists_inv_mem v1
  obtain ⟨r, r1, r2, hRSpec⟩ := T_le_units ht
  obtain ⟨z, hOneLeZ2, dvd_of_hat_eq_zero⟩ := SecondAuxIndex.torus_mul_unipotent_eq r1 v1
  obtain ⟨a, w, b, -⟩ := mul_mem (torus_le_monomialSubmonoid ht') s1
  obtain ⟨a', w', b', -⟩ := mul_mem s1 (torus_le_monomialSubmonoid ht)
  refine ⟨s, s1, (δ.target_matches (γ.G_le_heightSubmodule a).1 (by simpa only [map_zero] using b.isActiveSlot 0) a' b' (mul_mem hLeMul3 hY) (mul_mem hOneLeZ2 v2) ?_).symm⟩
  rw [mul_assoc u', ← mul_assoc y, ← y2, ← mul_one (t' * u * s), ← v3, ← mul_assoc _ v, mul_assoc t', mul_assoc t', ← e, ← mul_one z, ← hRSpec,
    ← mul_assoc z, ← dvd_of_hat_eq_zero]
  simp only [mul_assoc, ← mul_assoc u', ← mul_assoc t r, hUPrimeSpec, r2, one_mul]
variable [IsAlgClosed k] (hFlatRep : powerSeriesHenselProperty H k Λ)
include hFlatRep
theorem IsGoodRing.exists_conj_into_nonpos (y : Vec2 n k) : ∃ g ∈ G H ⊤ (⊤ : Subring k), g *ᵥ y ∈ supportedOn2 H k (natSmulCancels (l := l) 1) := by
  obtain ⟨h, d, hd, h0, d1, -⟩ := γ.reg2
  obtain ⟨F, _, ι, O, B, j, c, s, p1, p2, hStep16, hBound77, -⟩ := exists_valuation_extension_powerSeries k
  have hCoe4 : ∀ a, (c a).1 = C a := RingHom.congr_fun p2
  obtain ⟨a, a1, -, a2⟩ := hFlatRep.2 (C ∘ h) (B.subtype ∘ fun i => c (h i) + s * c (y i - h i)) (map_mem_weightSpace (C : k →+* k⟦X⟧) h0)
    (fun i f => by simpa [← ad_map_ringHom, hd] using (d1 i f).map (C : k →+* k⟦X⟧)) fun i => Ideal.mem_span_singleton.2 ⟨C (y i - h i), by simp [hStep16, hCoe4]⟩
  have t2 := (γ.map (C : k →+* k⟦X⟧)).two
  obtain ⟨u, u1, t, t1, b, b1, b2⟩ := exists_valuation_triangular_decomposition (δ.map (j.comp c)) (map_mem_group ι t2 ((K_eq_G_top t2).le a1))
  have q := map_mem_weightSpace (residue O) (mem_weightSpace_of_injective O.subtype O.subtype_injective (y := b *ᵥ (j ∘ fun i => c (h i) + s * c (y i - h i))) (S := natSmulCancels (l := l) 1) (by
    rw [← mapMatrix_mulVec_comp2, b2, ← mulVec_mulVec, ← Function.comp_assoc, ← RingHom.coe_comp, p1, RingHom.coe_comp, Function.comp_assoc, mapMatrix_mulVec_comp2]
    exact mulVec_mem_supportedOn_of_graded (((δ.map (j.comp c)).map O.subtype).torus_mul_upper_mem_graded t1 u1).1.2 (map_mem_weightSpace (S := {0}) _ a2) (by rintro v a _ rfl; rwa [add_zero])))
  rw [← mapMatrix_mulVec_comp2, show residue O ∘ j ∘ _ = (residue O).comp (j.comp c) ∘ y from funext fun i => by simp [hBound77]] at q
  obtain ⟨A, c', χ, e1, e2, -, g, g1, g2⟩ := spec ((residue O).comp (j.comp c)) γ.two (map_mem_group (residue O) (δ.map (j.comp c)).two b1) 0
  rw [g2, ← e1, RingHom.coe_comp, Function.comp_assoc, mapMatrix_mulVec_comp2] at q
  have := map_mem_weightSpace χ (mem_weightSpace_of_injective _ A.subtype_injective q)
  rw [← mapMatrix_mulVec_comp2, ← Function.comp_assoc, ← RingHom.coe_comp, e2] at this
  exact ⟨_, map_mem_group χ (γ.map c').two g1, this⟩
theorem IsGoodRing.exists_conj_into {g : SquareMatrix n k} (hg : g ∈ G H Λ ⊤) : ∃ h ∈ G H Λ (⊤ : Subring k), ConjugatesIntoZeroBlock H h g := by
  classical
  obtain ⟨M, hM⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ 1).natAbs
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (insert 0 (Polynomial.nthRootsFinset M.factorial (1 : k)))
  rw [Finset.mem_insert, not_or, Polynomial.mem_nthRootsFinset M.factorial_pos] at hz
  obtain ⟨t₀, hOneLeZ2, dvd_of_hat_eq_zero⟩ : ∃ t₀ ∈ T H (⊤ : Subring k), ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → IsUnit (t₀ i i - 1) :=
    ⟨_, SecondAuxIndex.torusElt_mem_torus2 1 (Units.mk0 z hz.1), fun i a b => (sub_ne_zero.2 fun e => hz.2 (by
      obtain ⟨f, hf⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 (SecondAuxIndex.ones_coweight_regular γ.standard_statement i a b)) (hM i)))
      rw [← _root_.zpow_natCast, hf, _root_.zpow_mul, show z ^ (H.wt i ⬝ᵥ 1) = 1 by simpa [WeightedLieData.scale2] using e, _root_.one_zpow])).isUnit⟩
  obtain ⟨t', hTPrime, -, hTPrimeSpec⟩ := T_le_units hOneLeZ2
  obtain ⟨F, _, ι, O, B, j, c, s, p1, p2, hStep16, hBound77, hCoe4⟩ := exists_valuation_extension_powerSeries k
  have δ' := δ.map (j.comp c)
  obtain ⟨p, a1, a2, a3⟩ := exists_path_to_identity c (constantCoeff.comp B.subtype) ((residue O).comp j) (s := s) (by simp [hStep16]) hBound77 hCoe4 γ.two (mul_mem hg (T_le_G hTPrime))
  obtain ⟨a, hA, t, hT, -, hTSpec⟩ := hFlatRep.1 _ (map_mem_torus (C : k →+* k⟦X⟧) hOneLeZ2) (fun i a b => by simpa using (dvd_of_hat_eq_zero i a b).map (C : k →+* k⟦X⟧)) _
    (map_mem_group B.subtype (γ.map c).two (mul_mem a1 (T_le_G (map_mem_torus c hOneLeZ2)))) fun a b => Ideal.mem_span_singleton.2 (X_dvd_iff.2
      (congrFun₂ (show (constantCoeff : k⟦X⟧ →+* k).mapMatrix (B.subtype.mapMatrix (p * c.mapMatrix t₀) - (C : k →+* k⟦X⟧).mapMatrix t₀) = 0 by
        rw [map_sub, map_mul, map_mul, mul_supported _ _ p, a2, one_mul, mul_supported c, p2, sub_self]) a b))
  obtain ⟨a', -, a7, -⟩ := (γ.map (C : k →+* k⟦X⟧)).G_le_units hA
  obtain ⟨u, u1, r, r1, b, b1, b2⟩ := exists_valuation_triangular_decomposition δ' (map_mem_group ι (γ.map (C : k →+* k⟦X⟧)).two hA)
  obtain ⟨f1, f, f2, hFSpec⟩ := (δ'.map O.subtype).torus_mul_upper_mem_graded r1 u1
  have q := (ConjugatesIntoZeroBlock.comap2 O.subtype (g := j.mapMatrix (p * c.mapMatrix t₀)) O.subtype_injective (δ'.G_le_units b1).choose_spec.2.1
    ⟨_, b2 ▸ SecondAuxIndex.mul_inv_pair hFSpec (by rw [← map_mul, a7, map_one]), by
      rw [b2, mul_supported j, p1, ← mul_supported _ ι, mul_assoc (r * u), mul_assoc (r * u), ← mul_assoc _ _ f, ← map_mul, ← map_mul, hTSpec, mul_assoc t, a7, mul_one]
      exact (mul_mem f1 (mul_mem (T_le_heightSubmodule _ (map_mem_torus _ hT)) f2)).2⟩).map (residue O)
  rw [mul_supported j, map_mul, a3, mul_supported c, ← map_mul, mul_assoc, hTPrimeSpec, mul_one] at q
  obtain ⟨A, c', χ, e1, e2, -, h, h1, h2⟩ := spec (((residue O).comp j).comp c) γ.two (map_mem_group (residue O) δ'.two b1) 0
  rw [h2, ← e1, ← mul_supported c'] at q
  have := (q.comap2 _ A.subtype_injective ((γ.map c').G_le_units h1).choose_spec.2.1).map χ
  rw [mul_supported c', e2] at this
  exact ⟨_, map_mem_group χ (γ.map c').two h1, this⟩
theorem IsGoodRing.exists_jordan_conj {g : SquareMatrix n k} (hg : g ∈ G H Λ ⊤) :
    ∃ h ∈ G H Λ (⊤ : Subring k), ∃ t ∈ T H ⊤, ∃ u ∈ Upper H Λ ⊤ 1, h * g = t * u * h ∧ t * u = u * t := by
  obtain ⟨h, h1, _, h2, h3⟩ := γ.exists_conj_into δ hFlatRep hg
  obtain ⟨h', h4, h5, hHPrimeSpec⟩ := γ.G_le_units h1
  obtain rfl := right_inv_eq_right_inv h5 h2
  obtain ⟨t, t1, u, u1, e⟩ := γ.main_statement_of_theta_inputs δ (mul_mem (mul_mem h1 hg) h4) h3
  obtain ⟨v, v1, u', hLeMul3, f, c⟩ := γ.unipotent_commute_with_torus t1 u1
  exact ⟨_, mul_mem (upper_le_G v1) h1, t, t1, u', hLeMul3, by rw [← mul_assoc _ v h, ← f, ← e]; simp only [mul_assoc, hHPrimeSpec, mul_one], c⟩
theorem IsGoodRing.exists_conj_mem_cartan_of_semisimple {y : Vec2 n k} (hy : Module.End.IsSemisimple (toLin' (ad H.L k y))) : ∃ g ∈ G H ⊤ (⊤ : Subring k), g *ᵥ y ∈ supportedOn2 H k {0} := by
  obtain ⟨g, g1, g2⟩ := γ.exists_conj_into_nonpos δ hFlatRep y
  obtain ⟨p, p1, p2⟩ := exists_weight_zero_part (SecondAuxIndex.ones_coweight_regular γ.standard_statement) g2
  obtain ⟨d, hd, d0⟩ : ∃ d, ad H.L k p = diagonal d ∧ ∀ a, H.wt a = 0 → d a = 0 :=
    let ⟨t, ht⟩ := γ.standard_statement.ad_weight_zero_eq_diagonal p1; ⟨_, ht, fun a e => by simp [e, dotProduct]⟩
  obtain ⟨u, u1, z, hOneLeZ2, dvd_of_hat_eq_zero, e⟩ := γ.unipotent_reduces_to_cartan (Λ := ⊤) (ρ := 1) hd p1 fun a f => p2 a fun b => f ⟨trivial, b⟩
  have s1 := mul_mem (upper_le_G u1) g1
  rw [mulVec_mulVec] at e
  generalize u * g = s at s1 e
  obtain ⟨s', -, s2, hSPrimeSpec⟩ := γ.G_le_units s1
  have m := (γ.G_le_heightSubmodule s1).1
  obtain ⟨h, d', hd', h0, d1, -⟩ := γ.reg2
  have hAdMulVecZero : ∀ {v}, (∀ a, d a ≠ 0 → v a = 0) → ad H.L k p *ᵥ v = 0 := fun a => funext fun b => by
    rw [hd, mulVec_diagonal]; exact mul_eq_zero.2 ((em _).imp_right (a b))
  have cm := ad_bracket_eq_commutator (L := H.L) p z
  rw [hAdMulVecZero fun a b => dvd_of_hat_eq_zero a b.isUnit, ad_zero, eq_comm, sub_eq_zero] at cm
  have : ∀ i : ℕ, ad H.L k p *ᵥ ad H.L k z ^ i *ᵥ h = 0 ∧ s *ᵥ ad H.L k y ^ i *ᵥ s' *ᵥ h = ad H.L k z ^ i *ᵥ h := fun i => by
    induction i with
    | zero => exact ⟨by rw [pow_zero, one_mulVec]; exact hAdMulVecZero fun a b => h0 a (mt (d0 a) b), by simp [s2]⟩
    | succ i ih =>
      simp only [pow_succ', ← mulVec_mulVec]
      exact ⟨by rw [mulVec_mulVec, cm, ← mulVec_mulVec, ih.1, mulVec_zero], by rw [m.monoElt, e, ih.2, ad_add, add_mulVec, ih.1, zero_add]⟩
  obtain ⟨i, hi⟩ := isNilpotent_of_mem_positive (ρ := 1) (ad_mem_graded_of_support fun a b => hOneLeZ2 a fun c => b c.2)
  have q := Module.End.mem_eigenspace_iff.1 ((hy.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace 0).le
    ((Module.End.mem_maxGenEigenspace _ 0 (s' *ᵥ h)).2 ⟨i, by
      rw [zero_smul, sub_zero, ← toLin'_pow, toLin'_apply, ← one_mulVec (_ *ᵥ _), ← hSPrimeSpec, ← mulVec_mulVec, (this i).2, hi, zero_mulVec, mulVec_zero]⟩))
  have q' := (this 1).2
  rw [pow_one, pow_one, ← toLin'_apply (ad H.L k y), q, zero_smul, mulVec_zero, ad_mul_vec_antisymm, hd', zero_eq_neg] at q'
  exact ⟨s, s1, e ▸ add_mem p1 fun a b => (d1 a b).mul_right_eq_zero.1 ((mulVec_diagonal _ _ a).symm.trans (congrFun q' a))⟩
omit γ δ hFlatRep
theorem tripleNormLimit_of_gramBounds (reg : GramDeterminantAndGenerationBounds) : tripleNormLimit := fun n l H σ => by
  obtain ⟨c, c0, hc⟩ := exists_good_field_bound reg σ
  refine ⟨c, c0, fun Λ k _ _ ok => ?_⟩
  obtain ⟨γ, δ, hFlatRep⟩ := hc c le_rfl k ok.unit'
  exact ⟨fun g => γ.exists_jordan_conj δ (hFlatRep Λ), fun y h => K_eq_G_top γ.two ▸ γ.exists_conj_mem_cartan_of_semisimple δ (hFlatRep Λ) h,
    fun t a t' b h c e => (γ.exists_weyl_conj_of_torus_conj δ a b c e).imp fun s f => ⟨γ.mem_normalizer2 f.1, f.2⟩⟩

end PureShimura2.FiniteGrowthAlgebra
