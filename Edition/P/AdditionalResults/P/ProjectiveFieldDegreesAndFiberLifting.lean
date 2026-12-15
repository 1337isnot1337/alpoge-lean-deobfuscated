/- Reading edition
Develops transcendence degree and valuation identities for projective coordinates,
computes dimensions of bihomogeneous quotients, and lifts specializations using
automorphisms of fibers.
-/

import P.AdditionalResults.C.ChowFormsAndValuativeIncidence
set_option maxSynthPendingDepth 3

set_option autoImplicit false

namespace BoundContext.ProjectiveIncidence
open MvPolynomial IntermediateField ArithmeticBackground
noncomputable section
variable {k Ω K ι σ τ : Type} [Field k] [Field Ω] [Field K] [Algebra k Ω] [Algebra k K]

variable (k) in
def algebraicClosureOfAdjoin (s : Set Ω) : IntermediateField k Ω := (algebraicClosure (adjoin k s) Ω).restrictScalars k
theorem mem_relative_algebraic_closure_iff2 {s : Set Ω} {a : Ω} : a ∈ algebraicClosureOfAdjoin k s ↔ IsAlgebraic (adjoin k s) a := mem_algebraicClosure_iff
instance isAlgClosedRelativeClosure [IsAlgClosed Ω] (s : Set Ω) : IsAlgClosed (algebraicClosureOfAdjoin k s) :=
  (algebraicClosure.isAlgClosure (adjoin k s) Ω).isAlgClosed
theorem closure_le_of_subset_closure {s s' : Set Ω} (h : s ⊆ algebraicClosureOfAdjoin k s') : algebraicClosureOfAdjoin k s ≤ algebraicClosureOfAdjoin k s' := by
  intro a ha
  rw [mem_relative_algebraic_closure_iff2] at ha ⊢
  have hle : adjoin k s ≤ algebraicClosureOfAdjoin k s' := adjoin_le_iff.mpr h
  have h1 : IsAlgebraic (algebraicClosureOfAdjoin k s') a :=
    IsAlgebraic.tower_top_of_subalgebra_le (A := (adjoin k s).toSubalgebra) (B := (algebraicClosureOfAdjoin k s').toSubalgebra) hle ha
  have h2 : IsAlgebraic (algebraicClosure (adjoin k s') Ω) a := h1
  exact h2.restrictScalars (adjoin k s')
theorem map_mem_closure_image_iff (j : Ω →ₐ[k] K) (s : Set Ω) (a : Ω) : j a ∈ algebraicClosureOfAdjoin k (j '' s) ↔ a ∈ algebraicClosureOfAdjoin k s := by
  rw [mem_relative_algebraic_closure_iff2, mem_relative_algebraic_closure_iff2, ← adjoin_map]
  exact isAlgebraic_ringHom_iff_of_comp_eq (equivMap (adjoin k s) j) j j.injective (by ext; rfl)
theorem trdeg_image (j : Ω →ₐ[k] K) (s : Set Ω) : translateWitt k (j '' s) = translateWitt k s := by
  rw [translateWitt, translateWitt, ← adjoin_map]
  exact ((adjoin k s).equivMap j).trdeg_eq.symm
theorem exists_nat_trdeg_of_finite {s : Set Ω} (hs : s.Finite) : ∃ n : ℕ, translateWitt k s = n := by
  have : Algebra.EssFiniteType k (adjoin k s) := essFiniteType_iff.mpr (fg_adjoin_of_finite hs)
  exact Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k (adjoin k s))
theorem trdeg_union (s s' : Set Ω) : translateWitt k (s ∪ s') = translateWitt k s + translateWitt (adjoin k s) s' := by
  have : FaithfulSMul (adjoin k s) (adjoin (adjoin k s) s') :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  unfold translateWitt
  rw [trdeg_add_eq k (adjoin k s) (A := adjoin (adjoin k s) s'), ← adjoin_adjoin_left]
  rfl
theorem trdeg_le_of_subset_closure {s s' : Set Ω} (h : s ⊆ algebraicClosureOfAdjoin k s') : translateWitt k s ≤ translateWitt k s' := by
  let E := adjoin k s'
  let L := algebraicClosure E Ω
  have hle : ∀ x ∈ adjoin k s, x ∈ L := fun _ hx => (adjoin_le_iff.mpr h : adjoin k s ≤ algebraicClosureOfAdjoin k s') hx
  let f : adjoin k s →ₐ[k] L :=
    { toFun := fun x => ⟨x.1, hle x.1 x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hf : Function.Injective f := fun x y hxy => Subtype.ext (congrArg Subtype.val hxy :)
  have h1 : translateWitt k s ≤ Algebra.trdeg k L := trdeg_le_of_injective f hf
  have : FaithfulSMul k E := (faithfulSMul_iff_algebraMap_injective k E).mpr (algebraMap k E).injective
  have : FaithfulSMul E L := (faithfulSMul_iff_algebraMap_injective E L).mpr (algebraMap E L).injective
  have h2 : Algebra.trdeg k E + Algebra.trdeg E L = Algebra.trdeg k L := trdeg_add_eq k E
  rw [trdeg_eq_zero (R := E) (A := L), add_zero] at h2
  exact h1.trans h2.ge
theorem trdeg_antitone_base {E E' : IntermediateField k Ω} (h : E ≤ E') (s : Set Ω) : translateWitt E' s ≤ translateWitt E s := by
  set A := adjoin E' s
  let t : Set A := Subtype.val ⁻¹' s
  have htop : adjoin E' t = ⊤ := by
    apply lift_injective
    rw [lift_adjoin, lift_top, Set.image_preimage_eq_inter_range, Subtype.range_coe_subtype]
    exact le_antisymm (adjoin_le_iff.mpr fun x hx => subset_adjoin E' s hx.1)
      (adjoin_le_iff.mpr fun x hx => subset_adjoin E' _ ⟨hx, subset_adjoin E' s hx⟩)
  have : Algebra.IsAlgebraic (Algebra.adjoin E' t) A := by
    rw [← isAlgebraic_adjoin_iff_top]
    constructor
    intro x
    have hx : x ∈ adjoin E' t := htop ▸ IntermediateField.mem_top
    exact isAlgebraic_algebraMap (⟨x, hx⟩ : adjoin E' t)
  have : FaithfulSMul E' A := (faithfulSMul_iff_algebraMap_injective E' A).mpr (algebraMap E' A).injective
  obtain ⟨b, hbt, hb⟩ := exists_isTranscendenceBasis_subset (R := E') t
  let : Algebra E E' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower E E' Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hIndep : AlgebraicIndependent E (fun x : b => ((x : A) : Ω)) :=
    (hb.1.map' (f := A.val) Subtype.val_injective).restrictScalars (RingHom.injective _)
  let f : b → adjoin E s := fun x => ⟨((x : A) : Ω), subset_adjoin E s (hbt x.2)⟩
  have hf : AlgebraicIndependent E f := AlgebraicIndependent.of_comp (adjoin E s).val hIndep
  rw [translateWitt, translateWitt, ← hb.cardinalMk_eq_trdeg]
  exact hf.cardinalMk_le_trdeg
theorem trdeg_eq_of_algebraic_base (R S A : Type) [Field R] [Field S] [Field A] [Algebra R S]
    [Algebra S A] [Algebra R A] [IsScalarTower R S A] [Algebra.IsAlgebraic R S] :
    Algebra.trdeg S A = Algebra.trdeg R A := by
  rw [← trdeg_add_eq R S (A := A), trdeg_eq_zero (R := R) (A := S), zero_add]

theorem trdeg_eq_of_algebraic_extension (R S A : Type) [Field R] [Field S] [Field A] [Algebra R S]
    [Algebra S A] [Algebra R A] [IsScalarTower R S A] [Algebra.IsAlgebraic S A] :
    Algebra.trdeg R S = Algebra.trdeg R A := by
  rw [← trdeg_add_eq R S (A := A), trdeg_eq_zero (R := S) (A := A), add_zero]

theorem trdeg_over_relative_closure (s₀ s : Set Ω) : translateWitt (algebraicClosureOfAdjoin k s₀) s = translateWitt (adjoin k s₀) s := by
  set E := adjoin k s₀
  set L := algebraicClosureOfAdjoin k s₀
  have hELe : E ≤ L := fun x hx => mem_relative_algebraic_closure_iff2.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : E))
  let _ : Algebra E L := (IntermediateField.inclusion hELe).toRingHom.toAlgebra
  have : IsScalarTower E L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic E L := ⟨fun x =>
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom E L Ω) Subtype.val_injective).1 (mem_relative_algebraic_closure_iff2.1 x.2)⟩
  set F := IntermediateField.adjoin L s
  set F' := IntermediateField.adjoin E s
  have hle : F' ≤ F.restrictScalars E :=
    IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin L s hx
  let _ : Algebra F' F := ((IntermediateField.inclusion hle).toRingHom : F' →+* F).toAlgebra
  have : IsScalarTower E F' F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F' F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hF : F.toSubfield ≤ (algebraicClosure F' Ω).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro x (⟨y, rfl⟩ | hx)
    · exact mem_algebraicClosure_iff.2 ((mem_relative_algebraic_closure_iff2.1 y.2).tower_top F')
    · exact mem_algebraicClosure_iff.2
        (isAlgebraic_algebraMap (⟨x, IntermediateField.subset_adjoin E s hx⟩ : F'))
  have : Algebra.IsAlgebraic F' F := ⟨fun z =>
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom F' F Ω) Subtype.val_injective).1
      (mem_algebraicClosure_iff.1 (hF z.2))⟩
  unfold translateWitt
  rw [trdeg_eq_of_algebraic_base E L F, ← trdeg_eq_of_algebraic_extension E F' F]
theorem subset_relative_algebraic_closure (s : Set Ω) : s ⊆ algebraicClosureOfAdjoin k s := fun a ha =>
  mem_relative_algebraic_closure_iff2.2 (isAlgebraic_algebraMap (⟨a, subset_adjoin k s ha⟩ : adjoin k s))

theorem cardinal_eq_zero_of_nat_add_le {n : ℕ} {x : Cardinal} (h : (n : Cardinal) + x ≤ n) : x = 0 := by
  have hx : x < Cardinal.aleph0 := (le_add_self.trans h).trans_lt Cardinal.natCast_lt_aleph0
  obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.1 hx
  have : n + m ≤ n := by exact_mod_cast h
  have : m = 0 := by omega
  simp [this]

theorem closure_eq_of_reverse_trdeg_le {s s' : Set Ω} (hs' : s'.Finite) (h : s ⊆ algebraicClosureOfAdjoin k s') (ht : translateWitt k s' ≤ translateWitt k s) : algebraicClosureOfAdjoin k s = algebraicClosureOfAdjoin k s' := by
  refine le_antisymm (closure_le_of_subset_closure h) (closure_le_of_subset_closure ?_)
  obtain ⟨n, hn⟩ := exists_nat_trdeg_of_finite (k := k) hs'
  have hss : translateWitt k s = n := le_antisymm (hn ▸ trdeg_le_of_subset_closure h) (hn ▸ ht)
  have hu : translateWitt k (s ∪ s') ≤ translateWitt k s' :=
    trdeg_le_of_subset_closure (Set.union_subset h (subset_relative_algebraic_closure s'))
  rw [trdeg_union, hss, hn] at hu
  have h0 : translateWitt (adjoin k s) s' = 0 := cardinal_eq_zero_of_nat_add_le hu
  have halg : Algebra.IsAlgebraic (adjoin k s) (adjoin (adjoin k s) s') :=
    trdeg_eq_zero_iff.1 h0
  intro a ha
  exact mem_relative_algebraic_closure_iff2.2 ((IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic _ _).1 halg a ha)
theorem mem_of_is_algebraic_of_fixed_by_aut [CharZero k] [IsAlgClosed Ω] (E : IntermediateField k Ω) {a : Ω} (ha : IsAlgebraic E a)
    (h : ∀ φ : Ω ≃ₐ[k] Ω, (∀ x ∈ E, φ x = x) → φ a = a) : a ∈ E := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have hsep : IsSeparable E a := (minpoly.irreducible ha.isIntegral).separable
  have hc := BoundContext.D.ncard_separable_orbit_eq_finrank (k := E) (Ω := Ω) (fun _ : Unit => a) (fun _ => hsep)
  have hOrbitEq : {y' : Unit → Ω | ∃ τ : Ω ≃ₐ[E] Ω, y' = τ ∘ fun _ => a} = {fun _ => a} := by
    ext y'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨τ, rfl⟩
      funext u
      exact h (τ.restrictScalars k) fun x hx => τ.commutes ⟨x, hx⟩
    · rintro rfl
      exact ⟨AlgEquiv.refl, rfl⟩
  rw [hOrbitEq, Set.ncard_singleton, Set.range_const] at hc
  have hbot : adjoin E {a} = ⊥ := IntermediateField.finrank_eq_one_iff.mp hc.symm
  have ha' : a ∈ (⊥ : IntermediateField E Ω) := hbot ▸ mem_adjoin_simple_self E a
  obtain ⟨x, rfl⟩ := IntermediateField.mem_bot.mp ha'
  exact x.2
theorem exists_aut_mapping_to_minpoly_root [IsAlgClosed Ω] (E : IntermediateField k Ω) {g r : Ω} (hg : IsAlgebraic E g)
    (hr : Polynomial.aeval r (minpoly E g) = 0) : ∃ φ : Ω ≃ₐ[k] Ω, (∀ x ∈ E, φ x = x) ∧ φ g = r := by
  let L := algebraicClosure E Ω
  have : Module.IsTorsionFree E L := DivisionSemiring.to_moduleIsTorsionFree
  have : IsAlgClosed L := (algebraicClosure.isAlgClosure E Ω).isAlgClosed
  have hgMem : g ∈ L := mem_algebraicClosure_iff.2 hg
  have hrMem : r ∈ L :=
    mem_algebraicClosure_iff.2 ⟨minpoly E g, minpoly.ne_zero hg.isIntegral, hr⟩
  have hMinpolyEq : minpoly E (⟨g, hgMem⟩ : L) = minpoly E g :=
    (minpoly.algebraMap_eq (algebraMap L Ω).injective _).symm
  have hMinpolyRoot : Polynomial.aeval (⟨r, hrMem⟩ : L) (minpoly E (⟨g, hgMem⟩ : L)) = 0 := by
    rw [hMinpolyEq]
    apply (algebraMap L Ω).injective
    rw [← Polynomial.aeval_algebraMap_apply, map_zero]
    exact hr
  obtain ⟨ψ, hψ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval (F := E) (E := L) (K := L)
    (fun x => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩) hMinpolyRoot
  let τ : L ≃ₐ[E] L := AlgEquiv.ofBijective ψ (Algebra.IsAlgebraic.algHom_bijective ψ)
  obtain ⟨τ', hτ'⟩ := D.exists_extension_algAut L τ
  refine ⟨τ'.restrictScalars k, fun x hx => ?_, ?_⟩
  · simpa using τ'.commutes ⟨x, hx⟩
  · have := hτ' ⟨g, hgMem⟩
    simp only [τ, AlgEquiv.ofBijective_apply, hψ] at this
    simpa using this
theorem exists_base_valuation_power [IsAlgClosed Ω] (E : IntermediateField k Ω) {g : Ω} (hg : IsAlgebraic E g) (h0 : g ≠ 0) :
    ∃ (n : ℕ) (g' : Ω), 0 < n ∧ g' ∈ E ∧ g' ≠ 0 ∧ ∀ O : ValuationSubring Ω,
      (∀ φ : Ω ≃ₐ[k] Ω, (∀ x ∈ E, φ x = x) → O.valuation (φ g) = O.valuation g) → O.valuation g' = O.valuation g ^ n := by
  classical
  have hi : IsIntegral E g := hg.isIntegral
  set p := (minpoly E g).map (algebraMap E Ω) with hp
  have hSplits : p.Splits := IsAlgClosed.splits p
  refine ⟨(minpoly E g).natDegree, algebraMap E Ω ((minpoly E g).coeff 0), minpoly.natDegree_pos hi,
    SetLike.coe_mem _, ?_, ?_⟩
  · exact (map_ne_zero_iff _ (algebraMap E Ω).injective).2 (minpoly.coeff_zero_ne_zero hi h0)
  intro O hO
  have hAnnihilated : ∀ r ∈ p.roots, O.valuation r = O.valuation g := by
    intro r hr
    have hr' : Polynomial.aeval r (minpoly E g) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact (Polynomial.mem_roots'.1 hr).2
    obtain ⟨φ, hPhiSpec, hφ⟩ := exists_aut_mapping_to_minpoly_root E hg hr'
    rw [← hφ]
    exact hO φ hPhiSpec
  have hc : algebraMap E Ω ((minpoly E g).coeff 0) = (-1) ^ p.natDegree * p.roots.prod := by
    rw [← Polynomial.coeff_map]
    exact hSplits.coeff_zero_eq_prod_roots_of_monic ((minpoly.monic hi).map _)
  have hcard : Multiset.card p.roots = (minpoly E g).natDegree := by
    rw [← hSplits.natDegree_eq_card_roots, hp, Polynomial.natDegree_map]
  rw [hc, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul, map_multiset_prod,
    Multiset.map_congr rfl hAnnihilated, Multiset.map_const', Multiset.prod_replicate, hcard]

theorem finite_projective_ratios [Finite ι] (y : ι → Ω) : (embed2 y).Finite :=
  (Set.finite_range fun p : ι × ι => y p.1 / y p.2).subset fun _ ⟨i, j, h⟩ => ⟨(i, j), h.symm⟩
theorem projective_ratios_smul (y : ι → Ω) {c : Ω} (hc : c ≠ 0) : embed2 (c • y) = embed2 y := by
  ext a
  simp only [embed2, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]
theorem projective_ratios_map (j : Ω →ₐ[k] K) (y : ι → Ω) : embed2 (j ∘ y) = j '' embed2 y := by
  ext a
  simp only [embed2, Set.mem_ofPred_eq, Set.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨i, i', rfl⟩
    exact ⟨y i / y i', ⟨i, i', rfl⟩, map_div₀ j _ _⟩
  · rintro ⟨b, ⟨i, i', rfl⟩, rfl⟩
    exact ⟨i, i', map_div₀ j _ _⟩
theorem exists_smul_of_fixed_ratios (φ : Ω →ₐ[k] Ω) (y : ι → Ω) (h : ∀ a ∈ embed2 y, φ a = a) :
    ∃ t : Ω, t ≠ 0 ∧ φ ∘ y = t • y := by
  by_cases hy : ∃ j, y j ≠ 0
  · obtain ⟨j, hj⟩ := hy
    have hPhiNe : φ (y j) ≠ 0 := (map_ne_zero φ).mpr hj
    refine ⟨φ (y j) / y j, div_ne_zero hPhiNe hj, ?_⟩
    funext i
    have hi : φ (y i / y j) = y i / y j := h _ ⟨i, j, rfl⟩
    rw [map_div₀] at hi
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_eq_div_iff hPhiNe hj] at hi
    field_simp
    linear_combination hi
  · push Not at hy
    refine ⟨1, one_ne_zero, ?_⟩
    funext i
    simp [hy i]
theorem aeval_eq_zero_of_mem_defect_ideal {L : Type} [Field L] [Algebra k L] {y : σ → L}
    {a : MvPolynomial σ k} (ha : a ∈ defectIdeal k y) : aeval y a = 0 :=
  RingHom.mem_ker.mp ha

theorem quotient_aeval_injective {L : Type} [Field L] [Algebra k L] (y : σ → L) :
    Function.Injective
      (Ideal.Quotient.liftₐ (defectIdeal k y) (aeval y) fun _ => aeval_eq_zero_of_mem_defect_ideal) := by
  refine (injective_iff_map_eq_zero _).mpr fun q hq => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr hq)

theorem quotient_aeval_mk_X {L : Type} [Field L] [Algebra k L] (y : σ → L) (s : σ) :
    Ideal.Quotient.liftₐ (defectIdeal k y) (aeval y) (fun _ => aeval_eq_zero_of_mem_defect_ideal)
      (Ideal.Quotient.mk _ (X s)) = y s :=
  aeval_X y s

theorem exists_common_model_of_defect_ideal_eq {x : σ → Ω} {x' : σ → K} (h : defectIdeal k x = defectIdeal k x') : ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra k K₀)
    (x₀ : σ → K₀) (j : K₀ →ₐ[k] Ω) (j' : K₀ →ₐ[k] K), j ∘ x₀ = x ∧ j' ∘ x₀ = x' := by
  have : (defectIdeal k x).IsPrime := RingHom.ker_isPrime _
  let e := Ideal.quotientEquivAlgOfEq k h
  let g := (Ideal.Quotient.liftₐ (defectIdeal k x') (aeval x')
    fun _ => aeval_eq_zero_of_mem_defect_ideal).comp e.toAlgHom
  have hg : Function.Injective g := by
    rw [AlgHom.coe_comp]
    exact (quotient_aeval_injective x').comp e.injective
  refine ⟨FractionRing (MvPolynomial σ k ⧸ defectIdeal k x), inferInstance, inferInstance,
    fun s => algebraMap (MvPolynomial σ k ⧸ defectIdeal k x) (FractionRing (MvPolynomial σ k ⧸ defectIdeal k x))
      (Ideal.Quotient.mk (defectIdeal k x) (X s)),
    IsFractionRing.liftAlgHom (quotient_aeval_injective x), IsFractionRing.liftAlgHom hg, ?_, ?_⟩
  · funext s
    rw [Function.comp_apply, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    exact quotient_aeval_mk_X x s
  · funext s
    rw [Function.comp_apply, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    change g (Ideal.Quotient.mk (defectIdeal k x) (X s)) = x' s
    simp only [g, e, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.quotientEquivAlgOfEq_mk]
    exact quotient_aeval_mk_X x' s

theorem stageFactor [IsAlgClosed K] {x : σ → Ω} {x' : σ → K} (h : defectIdeal k x ≤ defectIdeal k x') : ∃ (O : ValuationSubring Ω) (hO : Over k O)
    (hx : ∀ s, x s ∈ O) (ξ : O →+* K), (∀ c, ξ ⟨_, hO c⟩ = algebraMap k K c) ∧ (∀ s, ξ ⟨x s, hx s⟩ = x' s) ∧
      ∀ a : O, ξ a = 0 ↔ O.valuation a < 1 := by
  let f : MvPolynomial σ k →+* Ω := (aeval x : MvPolynomial σ k →ₐ[k] Ω).toRingHom
  have hKerLe : RingHom.ker f ≤ RingHom.ker (aeval x' : MvPolynomial σ k →ₐ[k] K).toRingHom := h
  let g : MvPolynomial σ k ⧸ RingHom.ker f →+* K := Ideal.Quotient.lift _ (aeval x').toRingHom hKerLe
  let rangeHom : f.range →+* K := g.comp (RingHom.quotientKerEquivRange f).symm.toRingHom
  have hRangeHomEval : ∀ P, rangeHom ⟨f P, f.mem_range_self P⟩ = aeval x' P := by
    intro P
    have hP : (RingHom.quotientKerEquivRange f).symm ⟨f P, f.mem_range_self P⟩ = Ideal.Quotient.mk _ P := by
      rw [RingEquiv.symm_apply_eq]; rfl
    change g ((RingHom.quotientKerEquivRange f).symm ⟨f P, f.mem_range_self P⟩) = _
    rw [hP]
    rfl
  obtain ⟨O, hR, ξ, hξ, hmax⟩ := exists_valuationSubring_extending_hom f.range rangeHom
  have hO : Over k O := fun c => by
    have := hR (f.mem_range_self (C c))
    simpa [f] using this
  have hx : ∀ s, x s ∈ O := fun s => by
    have := hR (f.mem_range_self (X s))
    simpa [f] using this
  refine ⟨O, hO, hx, ξ, fun c => ?_, fun s => ?_, hmax⟩
  · have := hξ ⟨f (C c), f.mem_range_self (C c)⟩
    rw [hRangeHomEval] at this
    simpa [f] using this
  · have := hξ ⟨f (X s), f.mem_range_self (X s)⟩
    rw [hRangeHomEval] at this
    simpa [f] using this
theorem aeval_mem_valuation2 {O : ValuationSubring Ω} (hO : Over k O) (ξ : O →+* K) (hξ : ∀ c, ξ ⟨_, hO c⟩ = algebraMap k K c)
    {x : σ → Ω} (hx : ∀ s, x s ∈ O) (P : MvPolynomial σ k) :
    ∃ h : aeval x P ∈ O, ξ ⟨_, h⟩ = aeval (fun s => ξ ⟨x s, hx s⟩) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hc : aeval x (C c : MvPolynomial σ k) ∈ O := by rw [aeval_C]; exact hO c
    refine ⟨hc, ?_⟩
    have e : (⟨aeval x (C c : MvPolynomial σ k), hc⟩ : O) = ⟨_, hO c⟩ := Subtype.ext (aeval_C _ _)
    rw [e, hξ, aeval_C]
  | add p q ihp ihq =>
    obtain ⟨hp, f670928⟩ := ihp
    obtain ⟨hq, eq⟩ := ihq
    have hpq : aeval x (p + q) ∈ O := by rw [map_add]; exact add_mem hp hq
    refine ⟨hpq, ?_⟩
    have e : (⟨aeval x (p + q), hpq⟩ : O) = ⟨_, hp⟩ + ⟨_, hq⟩ := Subtype.ext (map_add _ _ _)
    rw [e, map_add, f670928, eq, map_add]
  | mul_X p n ihp =>
    obtain ⟨hp, f670928⟩ := ihp
    have hpn : aeval x (p * X n) ∈ O := by rw [map_mul, aeval_X]; exact mul_mem hp (hx n)
    refine ⟨hpn, ?_⟩
    have e : (⟨aeval x (p * X n), hpn⟩ : O) = ⟨_, hp⟩ * ⟨x n, hx n⟩ := by
      apply Subtype.ext; simp only [map_mul, aeval_X]; rfl
    rw [e, map_mul, f670928, map_mul, aeval_X]
theorem exists_graded_extension_with_bounds (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : Algebra Ω K)
    (_ : IsScalarTower k Ω K) (_ : IsAlgClosed K) (t : Fin 2 → K), AlgebraicIndependent Ω t := by
  let R := MvPolynomial (Fin 2) Ω
  let L := FractionRing R
  refine ⟨AlgebraicClosure L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    IsScalarTower.toAlgHom Ω R (AlgebraicClosure L) ∘ X, ?_⟩
  refine (MvPolynomial.algebraicIndependent_X (R := Ω) (σ := Fin 2)).map' ?_
  have h : (algebraMap R (AlgebraicClosure L) : R → AlgebraicClosure L) =
      algebraMap L (AlgebraicClosure L) ∘ algebraMap R L := by
    rw [IsScalarTower.algebraMap_eq R L (AlgebraicClosure L), RingHom.coe_comp]
  rw [IsScalarTower.coe_toAlgHom', h]
  exact (algebraMap L (AlgebraicClosure L)).injective.comp (IsFractionRing.injective R L)

section val
variable [Fintype ι] [Fintype σ]
theorem sup_norm_smul (O : ValuationSubring Ω) (c : Ω) (y : ι → Ω) : maxValuation2 O (c • y) = O.valuation c * maxValuation2 O y := by
  have hmono : Monotone fun x : O.ValueGroup => O.valuation c * x := fun _ _ h => by
    simp only
    gcongr
  simp only [maxValuation2, Pi.smul_apply, smul_eq_mul, map_mul]
  exact (Finset.apply_sup_eq_sup_comp (fun x : O.ValueGroup => O.valuation c * x)
    (fun _ _ => hmono.map_max) (mul_zero _)).symm
theorem exists_coordinate_attaining_sup_norm (O : ValuationSubring Ω) {y : ι → Ω} (hy : y ≠ 0) : ∃ j, y j ≠ 0 ∧ maxValuation2 O y = O.valuation (y j) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (funext h)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ _⟩
    (fun i => O.valuation (y i))
  refine ⟨j, fun h0 => hi₀ ?_, hj⟩
  have hle : O.valuation (y i₀) ≤ O.valuation (y j) :=
    hj ▸ Finset.le_sup (f := fun i => O.valuation (y i)) (Finset.mem_univ i₀)
  rw [h0, map_zero] at hle
  exact (Valuation.zero_iff _).mp (le_antisymm hle zero_le)
theorem exists_strictMono_valuation_factor {Γ Γ' : Type*} [LinearOrderedCommGroupWithZero Γ]
    [LinearOrderedCommGroupWithZero Γ'] (v : Valuation K Γ) (w : Valuation K Γ')
    (hWitness : Function.Surjective v) (h : ∀ a b, v a ≤ v b ↔ w a ≤ w b) :
    ∃ f : Γ →*₀ Γ', StrictMono f ∧ ∀ a, f (v a) = w a := by
  choose s hs using hWitness
  have hf : ∀ a, w (s (v a)) = w a := fun a =>
    le_antisymm ((h _ _).1 (hs (v a)).le) ((h _ _).1 (hs (v a)).ge)
  refine ⟨{ toFun := fun x => w (s x), map_zero' := ?_, map_one' := ?_, map_mul' := ?_ }, ?_, hf⟩
  · simpa using hf 0
  · simpa using hf 1
  · intro x y
    obtain ⟨a, rfl⟩ : ∃ a, v a = x := ⟨s x, hs x⟩
    obtain ⟨b, rfl⟩ : ∃ b, v b = y := ⟨s y, hs y⟩
    show w (s (v a * v b)) = w (s (v a)) * w (s (v b))
    rw [← map_mul, hf, hf, hf, map_mul]
  · intro x y hxy
    obtain ⟨a, rfl⟩ : ∃ a, v a = x := ⟨s x, hs x⟩
    obtain ⟨b, rfl⟩ : ∃ b, v b = y := ⟨s y, hs y⟩
    show w (s (v a)) < w (s (v b))
    rw [hf, hf]
    exact not_le.1 fun hle => not_le.2 hxy ((h b a).2 hle)

theorem comap_valuation_le_iff10 (j : K →+* Ω) (O : ValuationSubring Ω) (a b : K) :
    (O.comap j).valuation a ≤ (O.comap j).valuation b ↔ O.valuation (j a) ≤ O.valuation (j b) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have hjbNe : j b ≠ 0 := (map_ne_zero j).2 hb
    rw [← div_le_one₀ (((O.comap j).valuation.pos_iff).2 hb), ← div_le_one₀ ((O.valuation.pos_iff).2 hjbNe),
      ← map_div₀, ← map_div₀, ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff,
      ValuationSubring.mem_comap, map_div₀]

theorem exists_strict_mono_comap_value_group (j : K →+* Ω) (O : ValuationSubring Ω) : ∃ f : (O.comap j).ValueGroup →*₀ O.ValueGroup, StrictMono f ∧
    ∀ a, f ((O.comap j).valuation a) = O.valuation (j a) :=
  exists_strictMono_valuation_factor _ (O.valuation.comap j) (O.comap j).valuation_surjective
    (comap_valuation_le_iff10 j O)
theorem map_comap_sup_norm (j : K →+* Ω) (O : ValuationSubring Ω) (f : (O.comap j).ValueGroup →*₀ O.ValueGroup)
    (hf : StrictMono f) (hWitness : ∀ a, f ((O.comap j).valuation a) = O.valuation (j a)) {ν : Type} [Fintype ν] (a : ν → K) :
    f (maxValuation2 (O.comap j) a) = maxValuation2 O (j ∘ a) := by
  have hbot : f ⊥ = ⊥ := by
    have h0 : (⊥ : (O.comap j).ValueGroup) = 0 := le_antisymm bot_le zero_le
    have h1 : (⊥ : O.ValueGroup) = 0 := le_antisymm bot_le zero_le
    rw [h0, h1, map_zero]
  unfold maxValuation2
  rw [Finset.apply_sup_eq_sup_comp f (fun x y => hf.monotone.map_sup x y) hbot]
  exact Finset.sup_congr rfl fun i _ => hWitness (a i)

theorem comap_norm_power_identity_iff (j : K →+* Ω) (O : ValuationSubring Ω) (a : ι → K) (a' : σ → K) (p p' : ℕ) (g : K) :
    maxValuation2 (O.comap j) a' ^ p' = maxValuation2 (O.comap j) a ^ p * (O.comap j).valuation g ↔
      maxValuation2 O (j ∘ a') ^ p' = maxValuation2 O (j ∘ a) ^ p * O.valuation (j g) := by
  obtain ⟨f, hf, hWitness⟩ := exists_strict_mono_comap_value_group j O
  rw [← map_comap_sup_norm j O f hf hWitness a, ← map_comap_sup_norm j O f hf hWitness a', ← hWitness g, ← map_pow, ← map_pow, ← map_mul]
  exact hf.injective.eq_iff.symm
theorem valuation_linear_combination_le2 (O : ValuationSubring Ω) (hO : Over k O) (c : ι → k) (t : ι → Ω) :
    O.valuation (∑ i, c i • t i) ≤ maxValuation2 O t := by
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul]
  calc O.valuation (algebraMap k Ω (c i)) * O.valuation (t i) ≤ 1 * O.valuation (t i) :=
        mul_le_mul_left ((O.valuation_le_one_iff _).2 (hO (c i))) _
    _ = O.valuation (t i) := one_mul _
    _ ≤ maxValuation2 O t := Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i)

theorem sup_norm_le_one_iff (O : ValuationSubring Ω) (y : ι → Ω) : maxValuation2 O y ≤ 1 ↔ ∀ i, y i ∈ O := by
  simp [maxValuation2, Finset.sup_le_iff, ValuationSubring.valuation_le_one_iff]

theorem max_one_sup_norm_pow (O : ValuationSubring Ω) (y : ι → Ω) {d : ℕ} (hd : 0 < d) :
    max 1 (maxValuation2 O fun i => y i ^ d) = max 1 (maxValuation2 O y) ^ d := by
  have hmono : Monotone fun x : O.ValueGroup => x ^ d := fun a b h => pow_le_pow_left' h d
  have hsup : maxValuation2 O (fun i => y i ^ d) = maxValuation2 O y ^ d := by
    unfold maxValuation2
    simp only [map_pow]
    exact (Finset.apply_sup_eq_sup_comp_of_linearOrder (fun x : O.ValueGroup => x ^ d) hmono
      (by simp [bot_eq_zero, zero_pow hd.ne'])).symm
  rw [hsup, hmono.map_max, one_pow]

theorem comap_sup_norm_le_max_one_iff (j : K →+* Ω) (O : ValuationSubring Ω) (a : ι → K) (b : σ → K) :
    maxValuation2 (O.comap j) a ≤ max 1 (maxValuation2 (O.comap j) b) ↔ maxValuation2 O (j ∘ a) ≤ max 1 (maxValuation2 O (j ∘ b)) := by
  obtain ⟨f, hf, hfv⟩ := exists_strict_mono_comap_value_group j O
  have key : ∀ {τ : Type} [Fintype τ] (y : τ → K), f (maxValuation2 (O.comap j) y) = maxValuation2 O (j ∘ y) := by
    intro τ _ y
    unfold maxValuation2
    rw [Finset.apply_sup_eq_sup_comp_of_linearOrder f hf.monotone (by simp [bot_eq_zero])]
    simp [Function.comp_def, hfv]
  rw [← hf.le_iff_le, hf.monotone.map_max, map_one, key, key]

theorem integral_of_sup_norm_implication {v : σ → Ω} {t : ι → Ω} (h : ∀ O : ValuationSubring Ω, Over k O → maxValuation2 O v ≤ 1 →
    maxValuation2 O t ≤ 1) (i : ι) : IsIntegral (Algebra.adjoin k (Set.range v)) (t i) := by
  refine (D.is_integral_iff_mem_all_valuation_rings _ _).2 fun O hO => ?_
  have hk : Over k O := fun c => hO _ (Subalgebra.algebraMap_mem _ c)
  have hWitness : maxValuation2 O v ≤ 1 := (sup_norm_le_one_iff O v).2 fun a => hO _ (Algebra.subset_adjoin ⟨a, rfl⟩)
  exact (sup_norm_le_one_iff O t).1 (h O hk hWitness) i

theorem independent_of_trdeg_eq_card {m : ℕ} (v : Fin m → Ω) (h : translateWitt k (Set.range v) = m) :
    AlgebraicIndependent k v := by
  rw [D.trdeg_eq_of_generators] at h
  let f := Ideal.kerLiftAlg (aeval v : MvPolynomial (Fin m) k →ₐ[k] Ω)
  have hf : Function.Injective f := Ideal.kerLiftAlg_injective _
  let A := MvPolynomial (Fin m) k ⧸ RingHom.ker (aeval v : MvPolynomial (Fin m) k →ₐ[k] Ω)
  have : Nontrivial A := ⟨⟨0, 1, fun h0 => by simpa using congrArg f h0⟩⟩
  have : NoZeroDivisors A := hf.noZeroDivisors f (map_zero f) (map_mul f)
  have : FaithfulSMul k A := (faithfulSMul_iff_algebraMap_injective k A).2 (algebraMap k A).injective
  let x : Fin m → A := fun a => Ideal.Quotient.mk _ (X a)
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) A := by
    refine ⟨fun a => ?_⟩
    have ha : a ∈ Algebra.adjoin k (Set.range x) := by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [Algebra.adjoin_range_eq_range_aeval]
      refine ⟨p, ?_⟩
      have := MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ k (RingHom.ker (aeval v : MvPolynomial (Fin m) k →ₐ[k] Ω)))
      exact (congrArg (fun g : MvPolynomial (Fin m) k →ₐ[k] A => g p) this).symm
    exact isAlgebraic_algebraMap (⟨a, ha⟩ : Algebra.adjoin k (Set.range x))
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k x
    (by rw [show Algebra.trdeg k A = m from h]; simp)
  have hWitness : f ∘ x = v := by
    funext a
    simp [f, x]
  rw [← hWitness]
  exact hb.1.map' hf

theorem trdeg_eq_and_relfinrank_pos {m : ℕ} {v : Fin m → Ω} {t : ι → Ω}
    (hWitness : ∀ a, v a ∈ adjoin k (Set.range t)) (ht : ∀ i, IsIntegral (Algebra.adjoin k (Set.range v)) (t i)) :
    translateWitt k (Set.range v) = translateWitt k (Set.range t) ∧ 0 < (adjoin k (Set.range v)).relfinrank (adjoin k (Set.range t)) := by
  have hle : adjoin k (Set.range v) ≤ adjoin k (Set.range t) := adjoin_le_iff.2 (Set.range_subset_iff.2 hWitness)
  have hsub : Algebra.adjoin k (Set.range v) ≤ (adjoin k (Set.range v)).toSubalgebra :=
    algebra_adjoin_le_adjoin k _
  let : Algebra (Algebra.adjoin k (Set.range v)) (adjoin k (Set.range v)) :=
    (Subalgebra.inclusion hsub).toRingHom.toAlgebra
  have : IsScalarTower (Algebra.adjoin k (Set.range v)) (adjoin k (Set.range v)) Ω :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hint : ∀ i, IsIntegral (adjoin k (Set.range v)) (t i) := fun i => (ht i).tower_top
  refine ⟨le_antisymm (trdeg_le_of_subset_closure ?_) (trdeg_le_of_subset_closure ?_), ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact mem_relative_algebraic_closure_iff2.2 (isAlgebraic_algebraMap (⟨v a, hWitness a⟩ : adjoin k (Set.range t)))
  · rintro _ ⟨i, rfl⟩
    exact mem_relative_algebraic_closure_iff2.2 (hint i).isAlgebraic
  · rw [relfinrank_eq_finrank_of_le hle, extendScalars_adjoin hle]
    have : FiniteDimensional (adjoin k (Set.range v)) (adjoin (adjoin k (Set.range v)) (Set.range t)) :=
      finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact hint i)
    exact Module.finrank_pos

theorem relfinrank_eq_pow_of_norm_identity [Infinite k] (t t' : ι → Ω) (h : defectIdeal k t' = defectIdeal k t) (ht : ∀ i, t' i ∈ adjoin k (Set.range t)) {d M : ℕ}
    (hd : 0 < d) (hM : translateWitt k (Set.range t) = M)
    (hWitness : ∀ O : ValuationSubring Ω, Over k O → max 1 (maxValuation2 O t') = max 1 (maxValuation2 O t) ^ d) :
    (adjoin k (Set.range t')).relfinrank (adjoin k (Set.range t)) = d ^ M := by
  classical
  set E := adjoin k (Set.range t) with hE
  have hAdjoinEq : translateWitt (⊥ : IntermediateField k Ω) (Set.range t) = M := by
    have h0 : translateWitt k (∅ : Set Ω) = 0 := by
      unfold translateWitt
      rw [adjoin_empty]
      exact trdeg_eq_zero
    have := trdeg_union (k := k) (∅ : Set Ω) (Set.range t)
    rwa [Set.empty_union, h0, zero_add, adjoin_empty, hM, eq_comm] at this
  obtain ⟨u, huSpec6, huBound4⟩ := D.exists_linear_sup_bound_of_trdeg_eq ⊥ t hAdjoinEq
  have hu : ∀ O : ValuationSubring Ω, Over k O → maxValuation2 O t ≤ max 1 (maxValuation2 O u) := fun O hO =>
    huBound4 O fun c => by
      obtain ⟨x, hx⟩ := IntermediateField.mem_bot.1 c.2
      change (c : Ω) ∈ O
      rw [← hx]
      exact hO x
  choose c hc using fun a => (Submodule.mem_span_range_iff_exists_fun k).1 (huSpec6 a)
  let u' : Fin M → Ω := fun a => ∑ i, c a i • t' i
  obtain ⟨K₀, _, _, x₀, j, j', hj, hj'⟩ := exists_common_model_of_defect_ideal_eq h.symm
  let u₀ : Fin M → K₀ := fun a => ∑ i, c a i • x₀ i
  have hjComp : ⇑j ∘ u₀ = u := by
    funext a
    simp only [Function.comp_apply, u₀, map_sum, map_smul, ← hc a]
    exact Finset.sum_congr rfl fun i _ => by rw [← hj, Function.comp_apply]
  have hCompU : ⇑j' ∘ u₀ = u' := by
    funext a
    simp only [Function.comp_apply, u₀, u', map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [← hj', Function.comp_apply]
  have hu' : ∀ O : ValuationSubring Ω, Over k O → maxValuation2 O t' ≤ max 1 (maxValuation2 O u') := by
    intro O hO
    let : Algebra K₀ Ω := j.toRingHom.toAlgebra
    obtain ⟨O₁, hOneSpec, -⟩ := exists_valuation_extension_sup_coeff (O.comap j'.toRingHom) (Empty.elim : Empty → Ω)
      algebraicIndependent_empty_type
    have hk : Over k O₁ := fun c => by
      have hc₀ : algebraMap k K₀ c ∈ O.comap j'.toRingHom := by
        change j' (algebraMap k K₀ c) ∈ O
        rw [AlgHom.commutes]
        exact hO c
      rw [← hOneSpec] at hc₀
      change j (algebraMap k K₀ c) ∈ O₁ at hc₀
      rwa [AlgHom.commutes] at hc₀
    have h1 := hu O₁ hk
    rw [← hj, ← hjComp] at h1
    have h2 := (comap_sup_norm_le_max_one_iff (algebraMap K₀ Ω) O₁ x₀ u₀).2 h1
    rw [hOneSpec] at h2
    rw [← hj', ← hCompU]
    exact (comap_sup_norm_le_max_one_iff j'.toRingHom O x₀ u₀).1 h2
  have htMem6 : ∀ i, t i ∈ E := fun i => subset_adjoin k _ ⟨i, rfl⟩
  have huMem : ∀ a, u a ∈ E := fun a => hc a ▸ sum_mem fun i _ => E.toSubalgebra.smul_mem (htMem6 i) _
  have hut : ∀ O : ValuationSubring Ω, Over k O → maxValuation2 O u ≤ 1 → maxValuation2 O t ≤ 1 := fun O hO h1 =>
    (hu O hO).trans (max_le le_rfl h1)
  obtain ⟨hUField, hRelfinrankPos⟩ := trdeg_eq_and_relfinrank_pos huMem (integral_of_sup_norm_implication hut)
  have hui : AlgebraicIndependent k u := independent_of_trdeg_eq_card u (hUField.trans hM)
  let w : Fin M → Ω := fun a => u a ^ d
  have hwMem : ∀ a, w a ∈ E := fun a => pow_mem (huMem a) d
  have hwt : ∀ O : ValuationSubring Ω, Over k O → maxValuation2 O w ≤ 1 → maxValuation2 O t ≤ 1 := fun O hO h1 => by
    refine hut O hO ((sup_norm_le_one_iff O u).2 fun a => ?_)
    have h2 := (sup_norm_le_one_iff O w).1 h1 a
    rw [← O.valuation_le_one_iff] at h2 ⊢
    simp only [w, map_pow] at h2
    exact (pow_le_one_iff hd.ne').1 h2
  obtain ⟨hWField, hRelfinrankPosW⟩ := trdeg_eq_and_relfinrank_pos hwMem (integral_of_sup_norm_implication hwt)
  have hwi : AlgebraicIndependent k w := independent_of_trdeg_eq_card w (hWField.trans hM)
  have huPrimeMem : ∀ a, u' a ∈ E := fun a => sum_mem fun i _ => E.toSubalgebra.smul_mem (ht i) _
  have hUPrimeControlsT : ∀ O : ValuationSubring Ω, Over k O → maxValuation2 O u' ≤ 1 → maxValuation2 O t ≤ 1 := fun O hO h1 => by
    have h2 : max 1 (maxValuation2 O t) ^ d ≤ 1 := by
      rw [← hWitness O hO]
      exact max_le le_rfl ((hu' O hO).trans (max_le le_rfl h1))
    exact (le_max_right _ _).trans ((pow_le_one_iff hd.ne').1 h2)
  obtain ⟨hUPrimeField, hUPrimeAux⟩ := trdeg_eq_and_relfinrank_pos huPrimeMem (integral_of_sup_norm_implication hUPrimeControlsT)
  have hIndepU : AlgebraicIndependent k u' := independent_of_trdeg_eq_card u' (hUPrimeField.trans hM)
  have hValULeT : ∀ O : ValuationSubring Ω, Over k O → maxValuation2 O u ≤ maxValuation2 O t := fun O hO =>
    Finset.sup_le fun a _ => hc a ▸ valuation_linear_combination_le2 O hO (c a) t
  have hValUPrimeLeTPrime : ∀ O : ValuationSubring Ω, Over k O → maxValuation2 O u' ≤ maxValuation2 O t' := fun O hO =>
    Finset.sup_le fun a _ => valuation_linear_combination_le2 O hO (c a) t'
  have hmono : ∀ O : ValuationSubring Ω, Monotone fun x : O.ValueGroup => x ^ d :=
    fun O a b hab => pow_le_pow_left' hab d
  have h1 := D.degree_le3 w u' hwi E hwMem huPrimeMem hRelfinrankPosW fun O hO => calc
      maxValuation2 O u' ≤ max 1 (maxValuation2 O t') := (hValUPrimeLeTPrime O hO).trans (le_max_right _ _)
      _ = max 1 (maxValuation2 O t) ^ d := hWitness O hO
      _ ≤ max 1 (maxValuation2 O u) ^ d := hmono O (max_le (le_max_left _ _) (hu O hO))
      _ = max 1 (maxValuation2 O w) := (max_one_sup_norm_pow O u hd).symm
  have h2 := D.degree_le3 u' w hIndepU E huPrimeMem hwMem hUPrimeAux fun O hO => calc
      maxValuation2 O w ≤ max 1 (maxValuation2 O w) := le_max_right _ _
      _ = max 1 (maxValuation2 O u) ^ d := max_one_sup_norm_pow O u hd
      _ ≤ max 1 (maxValuation2 O t) ^ d := hmono O (max_le_max le_rfl (hValULeT O hO))
      _ = max 1 (maxValuation2 O t') := (hWitness O hO).symm
      _ ≤ max 1 (maxValuation2 O u') := max_le (le_max_left _ _) (hu' O hO)
  have hwu : adjoin k (Set.range w) ≤ adjoin k (Set.range u) :=
    adjoin_le_iff.2 (Set.range_subset_iff.2 fun a => pow_mem (subset_adjoin k (Set.range u) ⟨a, rfl⟩) d)
  have hAdjoinLe : adjoin k (Set.range u) ≤ E := adjoin_le_iff.2 (Set.range_subset_iff.2 huMem)
  have hAdjoinUPrimeLe : adjoin k (Set.range u') ≤ adjoin k (Set.range t') :=
    adjoin_le_iff.2 (Set.range_subset_iff.2 fun a => sum_mem fun i _ =>
      (adjoin k (Set.range t')).toSubalgebra.smul_mem (subset_adjoin k (Set.range t') ⟨i, rfl⟩) _)
  have hAdjoinTPrimeLe : adjoin k (Set.range t') ≤ E := adjoin_le_iff.2 (Set.range_subset_iff.2 ht)
  have taylorTwist := relfinrank_mul_relfinrank hwu hAdjoinLe
  have exists_unit_intertwining_projection := relfinrank_mul_relfinrank hAdjoinUPrimeLe hAdjoinTPrimeLe
  have hiso : (adjoin k (Set.range u')).relfinrank (adjoin k (Set.range t')) =
      (adjoin k (Set.range u)).relfinrank E := by
    have e1 := relfinrank_map_map (adjoin k (Set.range u₀)) (adjoin k (Set.range x₀)) j
    have e2 := relfinrank_map_map (adjoin k (Set.range u₀)) (adjoin k (Set.range x₀)) j'
    simp only [adjoin_map, ← Set.range_comp, hj, hjComp, hj', hCompU] at e1 e2
    rw [e1, e2]
  rw [D.relfinrank_adjoin_powers u hui hd] at taylorTwist
  rw [hiso] at exists_unit_intertwining_projection
  apply Nat.eq_of_mul_eq_mul_left hRelfinrankPos
  rw [exists_unit_intertwining_projection, ← le_antisymm h2 h1, ← taylorTwist, mul_comm]
end val

theorem scaled_pair_ideal_eq_bihom_ideal [Algebra Ω K] [IsScalarTower k Ω K] {t : Fin 2 → K} (ht : AlgebraicIndependent Ω t) (y : σ → Ω) (q : τ → Ω) :
    defectIdeal k (Sum.elim (t 0 • (algebraMap Ω K ∘ y)) (t 1 • (algebraMap Ω K ∘ q))) = bihomogeneousJoinIdeal k y q := by
  ext P
  let φ : MvPolynomial (Fin 2) Ω →ₐ[k] K := (MvPolynomial.aeval t).restrictScalars k
  have hφ : ∀ x, φ x = MvPolynomial.aeval t x := fun _ => rfl
  have hcomp : aeval (Sum.elim (t 0 • (algebraMap Ω K ∘ y)) (t 1 • (algebraMap Ω K ∘ q))) P =
      φ (aeval (Sum.elim (fun i => C (y i) * X 0) (fun j => C (q j) * X 1)) P) := by
    rw [MvPolynomial.comp_aeval_apply]
    refine congrArg (fun g => aeval g P) (funext fun s => ?_)
    rcases s with i | j
    · simp [hφ, mul_comm]
    · simp [hφ, mul_comm]
  simp only [defectIdeal, bihomogeneousJoinIdeal, RingHom.mem_ker, hcomp, hφ]
  exact map_eq_zero_iff _ ht
theorem bihom_ideal_smul (y : σ → Ω) (q : τ → Ω) {a b : Ω} (ha : a ≠ 0) (hb : b ≠ 0) : bihomogeneousJoinIdeal k (a • y) (b • q) = bihomogeneousJoinIdeal k y q := by
  set c : Fin 2 → Ω := ![a, b] with hc
  have hc0 : ∀ i, c i ≠ 0 := fun i => by fin_cases i <;> simp [hc, ha, hb]
  let ψ : MvPolynomial (Fin 2) Ω →ₐ[Ω] MvPolynomial (Fin 2) Ω := aeval fun i => C (c i) * X i
  let ψ' : MvPolynomial (Fin 2) Ω →ₐ[Ω] MvPolynomial (Fin 2) Ω := aeval fun i => C (c i)⁻¹ * X i
  have hinv : ψ'.comp ψ = AlgHom.id Ω _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [ψ, ψ', AlgHom.comp_apply, aeval_X, map_mul, aeval_C, MvPolynomial.algebraMap_eq, AlgHom.id_apply]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (hc0 i), C_1, one_mul]
  have hinj : Function.Injective ψ := by
    intro P P' h
    have := congrArg ψ' h
    simpa [← AlgHom.comp_apply, hinv] using this
  have hcomp : ∀ P : MvPolynomial (σ ⊕ τ) k,
      aeval (Sum.elim (fun i => C ((a • y) i) * X 0) (fun j => C ((b • q) j) * X 1)) P =
        ψ (aeval (Sum.elim (fun i => C (y i) * X 0) (fun j => C (q j) * X 1)) P) := by
    intro P
    have : (aeval (Sum.elim (fun i => C ((a • y) i) * X 0) (fun j => C ((b • q) j) * X 1)) :
          MvPolynomial (σ ⊕ τ) k →ₐ[k] MvPolynomial (Fin 2) Ω) =
        (ψ.restrictScalars k).comp (aeval (Sum.elim (fun i => C (y i) * X 0) (fun j => C (q j) * X 1))) := by
      apply MvPolynomial.algHom_ext
      rintro (i | j) <;>
        simp [ψ, hc, Pi.smul_apply, smul_eq_mul, C_mul, mul_comm, mul_left_comm]
    exact congrArg (fun f => f P) this
  ext P
  simp only [bihomogeneousJoinIdeal, RingHom.mem_ker, hcomp]
  exact map_eq_zero_iff ψ hinj
theorem aeval_biscale_map (j : Ω →ₐ[k] K) (y : σ → Ω) (q : τ → Ω) (P : MvPolynomial (σ ⊕ τ) k) :
    aeval (Sum.elim (fun i => MvPolynomial.C ((j ∘ y) i) * X 0) (fun l => MvPolynomial.C ((j ∘ q) l) * X 1) :
        σ ⊕ τ → MvPolynomial (Fin 2) K) P =
      MvPolynomial.map (j : Ω →+* K)
        (aeval (Sum.elim (fun i => MvPolynomial.C (y i) * X 0) (fun l => MvPolynomial.C (q l) * X 1) :
          σ ⊕ τ → MvPolynomial (Fin 2) Ω) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p p' hp hp' => rw [map_add, map_add, hp, hp', map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, aeval_X, aeval_X]
    cases i <;> simp

theorem bihom_ideal_map (j : Ω →ₐ[k] K) (y : σ → Ω) (q : τ → Ω) : bihomogeneousJoinIdeal k (j ∘ y) (j ∘ q) = bihomogeneousJoinIdeal k y q := by
  ext P
  simp only [bihomogeneousJoinIdeal, RingHom.mem_ker]
  rw [aeval_biscale_map j y q P]
  exact map_eq_zero_iff _ (MvPolynomial.map_injective _ (j : Ω →+* K).injective)
theorem independent_over_subfield_of_range {L υ : Type} [Field L] [Algebra k L] [Algebra Ω L]
    [IsScalarTower k Ω L] {u : υ → L} (hu : AlgebraicIndependent Ω u) (E : IntermediateField k L)
    (hE : E.toSubalgebra ≤ (IsScalarTower.toAlgHom k Ω L).range) : AlgebraicIndependent E u := by
  let e := AlgEquiv.ofInjective (IsScalarTower.toAlgHom k Ω L) (algebraMap Ω L).injective
  let ψ : E →+* Ω := e.symm.toRingHom.comp (Subalgebra.inclusion hE).toRingHom
  let _ : Algebra E Ω := ψ.toAlgebra
  have _ : IsScalarTower E Ω L := IsScalarTower.of_algebraMap_eq fun x => by
    have h : (e (e.symm (Subalgebra.inclusion hE x)) : L) =
        algebraMap Ω L (e.symm (Subalgebra.inclusion hE x)) := AlgEquiv.ofInjective_apply _ _ _
    rw [AlgEquiv.apply_symm_apply] at h
    exact h
  exact hu.restrictScalars ψ.injective

theorem trdeg_range_of_independent {F L υ : Type} [Field F] [Field L] [Algebra F L] {u : υ → L}
    (hu : AlgebraicIndependent F u) : translateWitt F (Set.range u) = Cardinal.mk υ := by
  rw [D.trdeg_eq_of_generators, show defectIdeal F u = ⊥ from (RingHom.injective_iff_ker_eq_bot _).mp hu,
    (AlgEquiv.quotientBot F (MvPolynomial υ F)).trdeg_eq, MvPolynomial.trdeg_of_isDomain,
    Cardinal.lift_id]

theorem trdeg_bihom_quotient_normalized {y : σ → Ω} {q : τ → Ω} {i₀ : σ} {j₀ : τ} (hy : y i₀ = 1)
    (hq : q j₀ = 1) :
    Algebra.trdeg k (MvPolynomial (σ ⊕ τ) k ⧸ bihomogeneousJoinIdeal k y q) = translateWitt k (embed2 y ∪ embed2 q) + 2 := by
  obtain ⟨L, _, _, _, _, _, t, ht⟩ := exists_graded_extension_with_bounds k Ω
  rw [← scaled_pair_ideal_eq_bihom_ideal ht y q, ← D.trdeg_eq_of_generators]
  set f := IsScalarTower.toAlgHom k Ω L with hf
  set z := Sum.elim (t 0 • (algebraMap Ω L ∘ y)) (t 1 • (algebraMap Ω L ∘ q)) with hz
  set A := f '' (embed2 y ∪ embed2 q) with hA
  have h0 : t 0 ≠ 0 := ht.ne_zero 0
  have h1 : t 1 ≠ 0 := ht.ne_zero 1
  have hgen : adjoin k (Set.range z) = adjoin k (A ∪ Set.range t) := by
    apply le_antisymm
    · rw [adjoin_le_iff]
      rintro _ ⟨i | j, rfl⟩
      · have hA' : f (y i) ∈ A := ⟨y i, Or.inl ⟨i, i₀, by rw [hy, div_one]⟩, rfl⟩
        simp only [z, Sum.elim_inl, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
        exact mul_mem (subset_adjoin _ _ (Or.inr ⟨0, rfl⟩)) (subset_adjoin _ _ (Or.inl hA'))
      · have hA' : f (q j) ∈ A := ⟨q j, Or.inr ⟨j, j₀, by rw [hq, div_one]⟩, rfl⟩
        simp only [z, Sum.elim_inr, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
        exact mul_mem (subset_adjoin _ _ (Or.inr ⟨1, rfl⟩)) (subset_adjoin _ _ (Or.inl hA'))
    · rw [adjoin_le_iff]
      rintro _ (⟨a, ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩, rfl⟩ | ⟨m, rfl⟩)
      · have he : f (y i / y j) = z (Sum.inl i) / z (Sum.inl j) := by
          simp [z, f, mul_div_mul_left _ _ h0]
        rw [he]
        exact div_mem (subset_adjoin _ _ ⟨_, rfl⟩) (subset_adjoin _ _ ⟨_, rfl⟩)
      · have he : f (q i / q j) = z (Sum.inr i) / z (Sum.inr j) := by
          simp [z, f, mul_div_mul_left _ _ h1]
        rw [he]
        exact div_mem (subset_adjoin _ _ ⟨_, rfl⟩) (subset_adjoin _ _ ⟨_, rfl⟩)
      · fin_cases m
        · exact subset_adjoin _ _ ⟨Sum.inl i₀, by simp [z, hy]⟩
        · exact subset_adjoin _ _ ⟨Sum.inr j₀, by simp [z, hq]⟩
  have hE : (adjoin k A).toSubalgebra ≤ f.range := by
    rw [← AlgHom.fieldRange_toSubalgebra, toSubalgebra_le_toSubalgebra, adjoin_le_iff]
    rintro _ ⟨a, -, rfl⟩
    exact ⟨a, rfl⟩
  calc translateWitt k (Set.range z) = translateWitt k (A ∪ Set.range t) := by rw [translateWitt, translateWitt, hgen]
    _ = translateWitt k A + translateWitt (adjoin k A) (Set.range t) := trdeg_union _ _
    _ = translateWitt k (embed2 y ∪ embed2 q) + 2 := by
      rw [hA, trdeg_image, trdeg_range_of_independent (independent_over_subfield_of_range                             ht _ hE)]
      simp

theorem trdeg_bihom_quotient {y : σ → Ω} {q : τ → Ω} (hy : y ≠ 0) (hq : q ≠ 0) :
    Algebra.trdeg k (MvPolynomial (σ ⊕ τ) k ⧸ bihomogeneousJoinIdeal k y q) = translateWitt k (embed2 y ∪ embed2 q) + 2 := by
  obtain ⟨i₀, hi⟩ := Function.ne_iff.mp hy
  obtain ⟨j₀, hj⟩ := Function.ne_iff.mp hq
  have hi' : y i₀ ≠ 0 := hi
  have hj' : q j₀ ≠ 0 := hj
  have ha : (y i₀)⁻¹ ≠ 0 := inv_ne_zero hi'
  have hb : (q j₀)⁻¹ ≠ 0 := inv_ne_zero hj'
  rw [← bihom_ideal_smul y q ha hb, ← projective_ratios_smul y ha, ← projective_ratios_smul q hb]
  exact trdeg_bihom_quotient_normalized (i₀ := i₀) (j₀ := j₀) (by simp [inv_mul_cancel₀ hi'])
    (by simp [inv_mul_cancel₀ hj'])

def IsGenericPoint3 (S : Scheme2 k) (y : S.ι → Ω) : Prop := ∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → (P ∈ S.I ↔ aeval y P = 0)
theorem bihom_ideal_comap_swap (y : σ → Ω) (q : τ → Ω) :
    (bihomogeneousJoinIdeal k y q).comap (rename Sum.swap) = bihomogeneousJoinIdeal k q y := by
  set e : MvPolynomial (Fin 2) Ω →ₐ[k] MvPolynomial (Fin 2) Ω :=
    (rename (Equiv.swap (0 : Fin 2) 1)).restrictScalars k with he
  have hinj : Function.Injective e := rename_injective _ (Equiv.injective _)
  ext P
  simp only [Ideal.mem_comap, bihomogeneousJoinIdeal, RingHom.mem_ker]
  rw [aeval_rename]
  have hcomp : aeval ((Sum.elim (fun i => MvPolynomial.C (y i) * X 0)
      (fun j => MvPolynomial.C (q j) * X 1)) ∘ Sum.swap) P =
      e (aeval (Sum.elim (fun j => MvPolynomial.C (q j) * X 0)
        (fun i => MvPolynomial.C (y i) * X 1)) P) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext s
    rcases s with j | i <;> simp [he]
  rw [hcomp, map_eq_zero_iff _ hinj]

theorem bihom_ideal_comap_inl (S : Scheme2 k) {y : S.ι → Ω} (hy : IsGenericPoint3 S y) (q : τ → Ω) : (bihomogeneousJoinIdeal k y q).comap (rename Sum.inl) = S.I := by
  rw [← comap_inr_join_ideal S hy q, ← bihom_ideal_comap_swap y q]
  ext P
  simp only [Ideal.mem_comap, rename_rename]
  rfl
theorem on_of_generic_specialization (S : Scheme2 k) {y : S.ι → Ω} (hy : IsGenericPoint3 S y) {z : S.ι → K} (h : ForAllHomogeneousData k y z) : S.On2 z := by
  intro P hP
  rw [defectIdeal, RingHom.mem_ker]
  rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hm : homogeneousComponent m P ∈ S.I := S.hom P hP m
  exact h m _ (homogeneousComponent_isHomogeneous m P) ((hy m _ (homogeneousComponent_isHomogeneous m P)).1 hm)
theorem aeval_smul_homogeneous_field {P : MvPolynomial σ k} {d : ℕ} (hP : P.IsHomogeneous d) (c : Ω) (y : σ → Ω) :
    aeval (c • y) P = c ^ d * aeval y P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : ∑ i ∈ m.support, m i = d := by
    have h := hP (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hm']
  ring

theorem eval_smul2 (S : Scheme2 k) (c : Ω) (y : S.ι → Ω) : S.map_mem2 (c • y) = c ^ S.d • S.map_mem2 y := by
  funext i
  simp only [PolarizedDynamicalSystem.map_mem2, Pi.smul_apply, smul_eq_mul]
  exact aeval_smul_homogeneous_field (S.mapFilt i) c y
theorem map_comp_alg_hom (S : Scheme2 k) (j : Ω →ₐ[k] K) (y : S.ι → Ω) : S.map_mem2 (j ∘ y) = j ∘ S.map_mem2 y := by
  funext i
  change aeval (fun s => j (y s)) (S.F i) = j (aeval y (S.F i))
  rw [← AlgHom.comp_apply, comp_aeval]
theorem aeval_smul_homogeneous_ring {R L υ : Type} [CommRing R] [CommRing L] [Algebra R L] [Fintype υ]
    {P : MvPolynomial υ R} {m : ℕ} (hP : P.IsHomogeneous m) (c : L) (y : υ → L) :
    aeval (c • y) P = c ^ m * aeval y P := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hw := hP (mem_support_iff.mp hα)
  have hs : ∑ i, α i = m := by
    rw [← hw]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hs]
  ring

theorem on_smul (S : Scheme2 k) {y : S.ι → K} (hy : S.On2 y) (c : K) : S.On2 (c • y) := by
  intro P hP
  rw [defectIdeal, RingHom.mem_ker, ← sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [aeval_smul_homogeneous_ring (homogeneousComponent_isHomogeneous m P),
    RingHom.mem_ker.mp (hy (S.hom P hP m)), mul_zero]

theorem sup_norm_scheme_map [IsAlgClosed k] (S : Scheme2 k) {z : S.ι → Ω} (hz : S.On2 z) (O : ValuationSubring Ω) (hO : Over k O) :
    maxValuation2 O (S.map_mem2 z) = maxValuation2 O z ^ S.d := by
  classical
  have hDPos14 : S.d ≠ 0 := by have := S.two_le; omega
  by_cases hNeZero74 : z = 0
  · subst hNeZero74
    have h0 : S.map_mem2 (0 : S.ι → Ω) = 0 := by simpa [zero_pow hDPos14] using eval_smul2 S 0 (0 : S.ι → Ω)
    have hWitness : maxValuation2 O (0 : S.ι → Ω) = 0 := by simpa using sup_norm_smul O 0 (0 : S.ι → Ω)
    rw [h0, hWitness, zero_pow hDPos14]
  obtain ⟨j, hj0, hj⟩ := exists_coordinate_attaining_sup_norm O hNeZero74
  set z' : S.ι → Ω := (z j)⁻¹ • z with hz'
  have hzMem : ∀ i, z' i ∈ O := by
    intro i
    rw [← O.valuation_le_one_iff]
    have hle : O.valuation (z i) ≤ O.valuation (z j) := by
      rw [← hj]
      exact Finset.le_sup (f := fun i => O.valuation (z i)) (Finset.mem_univ i)
    have hpos : 0 < O.valuation (z j) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hj0)
    simp only [z', Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    rw [← div_eq_inv_mul]
    exact (div_le_one₀ hpos).mpr hle
  obtain ⟨K', iK, iA, ρ, -, hRhoProp, hRhoBound, -⟩ := BoundContext.D.exists_residue_field_map (k := k) O hO
  have hMapZPrimeMem : ∀ i, S.map_mem2 z' i ∈ O := fun i => (aeval_mem_valuation2 hO ρ hRhoProp hzMem (S.F i)).1
  have h1 : maxValuation2 O (S.map_mem2 z') = 1 := by
    refine le_antisymm (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).mpr (hMapZPrimeMem i)) ?_
    by_contra hlt
    replace hlt := not_le.mp hlt
    let zImage : S.ι → K' := fun i => ρ ⟨z' i, hzMem i⟩
    have happ : S.map_mem2 zImage = 0 := by
      funext i
      obtain ⟨h, he⟩ := aeval_mem_valuation2 hO ρ hRhoProp hzMem (S.F i)
      change aeval zImage (S.F i) = 0
      rw [← he, hRhoBound]
      exact lt_of_le_of_lt (Finset.le_sup (f := fun i => O.valuation (S.map_mem2 z' i)) (Finset.mem_univ i)) hlt
    have hon : S.On2 zImage := by
      intro P hP
      obtain ⟨h, he⟩ := aeval_mem_valuation2 hO ρ hRhoProp hzMem P
      rw [defectIdeal, RingHom.mem_ker, ← he]
      have h0 : (⟨aeval z' P, h⟩ : O) = 0 := Subtype.ext (RingHom.mem_ker.mp (on_smul S hz (z j)⁻¹ hP))
      rw [h0, map_zero]
    have hzb : zImage j = 1 := by
      have hzOne : (⟨z' j, hzMem j⟩ : O) = 1 := Subtype.ext (by simp [z', inv_mul_cancel₀ hj0])
      simp only [zImage, hzOne, map_one]
    have hinj : Function.Injective fun c : k => algebraMap k K' c • zImage := by
      intro c c' h
      have := congrFun h j
      simpa [hzb] using this
    refine (Set.infinite_range_of_injective hinj).mono ?_ (PolarizedDynamicalSystem.finite_iterate_fiber2 S.toPolarizedDynamicalSystem 1 (0 : S.ι → K'))
    rintro _ ⟨c, rfl⟩
    refine ⟨on_smul S hon _, ?_⟩
    rw [Function.iterate_one]
    change S.map_mem2 (algebraMap k K' c • zImage) = 0
    rw [eval_smul2, happ, smul_zero]
  have hzSmul : z = z j • z' := by
    funext i
    simp only [z', Pi.smul_apply, smul_eq_mul]
    rw [mul_inv_cancel_left₀ hj0]
  calc maxValuation2 O (S.map_mem2 z) = maxValuation2 O (S.map_mem2 (z j • z')) := by rw [← hzSmul]
    _ = O.valuation (z j) ^ S.d := by rw [eval_smul2, sup_norm_smul,              h1, mul_one, map_pow]
    _ = maxValuation2 O z ^ S.d := by rw [hj]

section pair
variable [IsAlgClosed k] [CharZero k] (S T : Scheme2 k) (hd : T.d = S.d)
include hd
omit hd in
theorem relfinrank_sup_le {F L : Type} [Field F] [Field L] [Algebra F L] {A B : IntermediateField F L}
    (h : A ≤ B) (E : IntermediateField F L) (hB : A.relfinrank B ≠ 0) :
    (A ⊔ E).relfinrank (B ⊔ E) ≤ A.relfinrank B := by
  have hALe18 : A ≤ A ⊔ E := le_sup_left
  have hSupLe : A ⊔ E ≤ B ⊔ E := sup_le_sup_right h E
  let _ : Algebra A (A ⊔ E : IntermediateField F L) := (inclusion hALe18).toRingHom.toAlgebra
  have : IsScalarTower A (A ⊔ E : IntermediateField F L) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional A (extendScalars h) := by
    rw [relfinrank_eq_finrank_of_le h] at hB
    exact Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hB)
  have key := adjoin_rank_le_of_isAlgebraic_right (A ⊔ E : IntermediateField F L) (extendScalars h)
  have hadj : adjoin (A ⊔ E : IntermediateField F L) ((extendScalars h : IntermediateField A L) : Set L) =
      extendScalars hSupLe := by
    apply restrictScalars_injective F
    rw [restrictScalars_adjoin_eq_sup, coe_extendScalars, adjoin_self, extendScalars_restrictScalars,
      sup_comm B E]
    exact le_antisymm (sup_le (sup_le (le_sup_of_le_right h) le_sup_left) le_sup_right)
      (sup_le (le_sup_of_le_left le_sup_right) le_sup_right)
  rw [hadj] at key
  rw [relfinrank_eq_finrank_of_le h, relfinrank_eq_finrank_of_le hSupLe]
  exact Cardinal.toNat_le_toNat key (Module.rank_lt_aleph0 _ _)

omit hd in
theorem sup_norm_sum_elim {L α β : Type} [Field L] [Fintype α] [Fintype β] (O : ValuationSubring L)
    (a : α → L) (b : β → L) : maxValuation2 O (Sum.elim a b) = max (maxValuation2 O a) (maxValuation2 O b) := by
  unfold maxValuation2
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

omit hd in
theorem aeval_mem_intermediate_field5 {F L α : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L) {x : α → L}
    (hx : ∀ i, x i ∈ E) (P : MvPolynomial α F) : aeval x P ∈ E := by
  have hP : aeval x P ∈ Algebra.adjoin F (Set.range x) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  exact (Algebra.adjoin_le (S := E.toSubalgebra) (by rintro _ ⟨i, rfl⟩; exact hx i)) hP

theorem trdeg_and_relfinrank_of_stable_join {Y : S.ι → K} {Q : T.ι → K} (hY : S.GeneralPosition2 Y) (hQ : T.On2 Q) (h0 : Q ≠ 0)
    (hs : defectIdeal k (Sum.elim (S.map_mem2 Y) (T.map_mem2 Q)) = defectIdeal k (Sum.elim Y Q)) (hr : embed2 Q ⊆ adjoin k (embed2 Y ∪ embed2 (T.map_mem2 Q)))
    (hn : (S.n : Cardinal) + 1 ≤ translateWitt k (Set.range (Sum.elim Y Q))) : translateWitt k (Set.range (Sum.elim Y Q)) = S.n + 1 ∧
      (S.kerFixedField (S.map_mem2 Y) ⊔ T.kerFixedField (T.map_mem2 Q)).relfinrank (S.kerFixedField Y ⊔ T.kerFixedField (T.map_mem2 Q)) = S.d ^ S.n := by
  classical
  have hDPos14 : 0 < S.d := by have := S.two_le; omega
  have hYOn2 : S.On2 Y := hY.ge
  obtain ⟨M, hM⟩ := exists_nat_trdeg_of_finite (k := k) (Set.finite_range (Sum.elim Y Q))
  have hWitness : ∀ O : ValuationSubring K, Over k O →
      max 1 (maxValuation2 O (Sum.elim (S.map_mem2 Y) (T.map_mem2 Q))) = max 1 (maxValuation2 O (Sum.elim Y Q)) ^ S.d := by
    intro O hO
    rw [sup_norm_sum_elim, sup_norm_sum_elim, sup_norm_scheme_map S hYOn2 O hO, sup_norm_scheme_map T hQ O hO, hd]
    have hmono : Monotone (fun x : O.ValueGroup => x ^ S.d) := fun a b h => pow_le_pow_left' h _
    generalize maxValuation2 O Y = a
    generalize maxValuation2 O Q = b
    rw [show max 1 (max a b) ^ S.d = max (1 ^ S.d) (max a b ^ S.d) from hmono.map_max,
      show max a b ^ S.d = max (a ^ S.d) (b ^ S.d) from hmono.map_max, one_pow]
  have ht : ∀ i, Sum.elim (S.map_mem2 Y) (T.map_mem2 Q) i ∈ adjoin k (Set.range (Sum.elim Y Q)) := by
    rintro (i | i)
    · exact aeval_mem_intermediate_field5 _ (fun l => subset_adjoin k (Set.range (Sum.elim Y Q)) ⟨Sum.inl l, rfl⟩) _
    · exact aeval_mem_intermediate_field5 _ (fun l => subset_adjoin k (Set.range (Sum.elim Y Q)) ⟨Sum.inr l, rfl⟩) _
  have hIndexWeightEq := relfinrank_eq_pow_of_norm_identity (Sum.elim Y Q) (Sum.elim (S.map_mem2 Y) (T.map_mem2 Q)) hs ht hDPos14 hM hWitness
  rw [Set.Sum.elim_range, adjoin_union] at hIndexWeightEq
  set A := S.kerFixedField (S.map_mem2 Y) ⊔ T.kerFixedField (T.map_mem2 Q)
  set E := S.kerFixedField Y ⊔ T.kerFixedField (T.map_mem2 Q)
  set C := adjoin k (Set.range (Sum.elim Y Q))
  have hYMap : S.kerFixedField (S.map_mem2 Y) ≤ S.kerFixedField Y :=
    adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact aeval_mem_intermediate_field5 _ (fun l => subset_adjoin k (Set.range Y) ⟨l, rfl⟩) _)
  have hALe18 : A ≤ E := sup_le_sup_right hYMap _
  have hELeC : E ≤ C := by
    refine sup_le (adjoin_le_iff.mpr ?_) (adjoin_le_iff.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      exact subset_adjoin k _ ⟨Sum.inl i, rfl⟩
    · rintro _ ⟨i, rfl⟩
      exact aeval_mem_intermediate_field5 _ (fun l => subset_adjoin k (Set.range (Sum.elim Y Q)) ⟨Sum.inr l, rfl⟩) _
  have hmul := relfinrank_mul_relfinrank hALe18 hELeC
  change A.relfinrank C = S.d ^ M at hIndexWeightEq
  have happ := S.adjoin_map_finiteDimensional hY
  have hb : A.relfinrank E ≤ S.d ^ S.n :=
    (relfinrank_sup_le hYMap _ (by rw [happ]; positivity)).trans_eq happ
  obtain ⟨j, hj⟩ : ∃ j, Q j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (funext hc)
  obtain ⟨i, hi⟩ : ∃ i, T.map_mem2 Q i ≠ 0 := by
    by_contra hc
    push Not at hc
    have hX : (X (Sum.inr j) : MvPolynomial (S.ι ⊕ T.ι) k) ∈ defectIdeal k (Sum.elim (S.map_mem2 Y) (T.map_mem2 Q)) := by
      simp [defectIdeal, RingHom.mem_ker, hc]
    rw [hs] at hX
    exact hj (by simpa [defectIdeal, RingHom.mem_ker] using hX)
  have hsub : embed2 Y ∪ embed2 (T.map_mem2 Q) ⊆ (E : Set K) := by
    rintro _ (⟨a, b, rfl⟩ | ⟨a, b, rfl⟩)
    · exact div_mem (le_sup_left (b := T.kerFixedField (T.map_mem2 Q)) (subset_adjoin k _ ⟨a, rfl⟩))
        (le_sup_left (b := T.kerFixedField (T.map_mem2 Q)) (subset_adjoin k _ ⟨b, rfl⟩))
    · exact div_mem (le_sup_right (a := S.kerFixedField Y) (subset_adjoin k _ ⟨a, rfl⟩))
        (le_sup_right (a := S.kerFixedField Y) (subset_adjoin k _ ⟨b, rfl⟩))
  have hCoeffMem : ∀ a ∈ embed2 Q, a ∈ E := fun a ha => adjoin_le_iff.mpr hsub (hr ha)
  have hu : ∀ l, ((Q j)⁻¹ • Q) l ∈ E := fun l => hCoeffMem _ ⟨l, j, by simp [div_eq_mul_inv, mul_comm]⟩
  have hQSmul : Q = Q j • ((Q j)⁻¹ • Q) := by rw [smul_smul, mul_inv_cancel₀ hj, one_smul]
  have hMapQScale : T.map_mem2 Q i = Q j ^ S.d * T.map_mem2 ((Q j)⁻¹ • Q) i := by
    conv_lhs => rw [hQSmul, eval_smul2]
    rw [hd]
    rfl
  have hPowBound8 : Q j ^ S.d ∈ E := by
    have hNonzero : T.map_mem2 ((Q j)⁻¹ • Q) i ≠ 0 := fun h => hi (by rw [hMapQScale, h, mul_zero])
    rw [show Q j ^ S.d = T.map_mem2 Q i / T.map_mem2 ((Q j)⁻¹ • Q) i by rw [hMapQScale, mul_div_assoc, div_self hNonzero, mul_one]]
    exact div_mem (le_sup_right (a := S.kerFixedField Y) (subset_adjoin k _ ⟨i, rfl⟩)) (aeval_mem_intermediate_field5 E hu _)
  have hint : IsIntegral E (Q j) :=
    ⟨Polynomial.X ^ S.d - Polynomial.C ⟨_, hPowBound8⟩, Polynomial.monic_X_pow_sub_C _ hDPos14.ne', by simp⟩
  have := adjoin.finiteDimensional hint
  have hExtLe : extendScalars hELeC ≤ E⟮Q j⟯ := by
    intro x hx
    change x ∈ (E⟮Q j⟯).restrictScalars k
    rw [restrictScalars_adjoin_eq_sup]
    refine (adjoin_le_iff.mpr ?_ : C ≤ E ⊔ adjoin k {Q j}) hx
    rintro _ ⟨l | l, rfl⟩
    · exact le_sup_left (b := adjoin k {Q j}) (le_sup_left (b := T.kerFixedField (T.map_mem2 Q)) (subset_adjoin k _ ⟨l, rfl⟩))
    · have hl : Q l = Q l / Q j * Q j := by field_simp
      change Q l ∈ E ⊔ adjoin k {Q j}
      rw [hl]
      exact mul_mem (le_sup_left (b := adjoin k {Q j}) (hCoeffMem _ ⟨l, j, rfl⟩))
        (le_sup_right (a := E) (mem_adjoin_simple_self k (Q j)))
  have ha : E.relfinrank C ≤ S.d := by
    rw [relfinrank_eq_finrank_of_le hELeC]
    refine (IntermediateField.finrank_le_of_le_right hExtLe).trans ?_
    rw [adjoin.finrank hint]
    refine (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero E (Q j)
      (Polynomial.X_pow_sub_C_ne_zero hDPos14 (⟨_, hPowBound8⟩ : E)) (by simp))).trans ?_
    rw [Polynomial.natDegree_X_pow_sub_C]
  rw [hM] at hn
  norm_cast at hn
  have hM' : M = S.n + 1 := by
    have hle : S.d ^ M ≤ S.d ^ (S.n + 1) := by
      rw [← hIndexWeightEq, ← hmul, pow_succ]
      exact Nat.mul_le_mul hb ha
    have := (Nat.pow_le_pow_iff_right S.two_le).mp hle
    omega
  refine ⟨by rw [hM, hM']; push_cast; rfl, le_antisymm hb ?_⟩
  have hPowLe : S.d ^ S.n * S.d ≤ A.relfinrank E * S.d := by
    rw [← pow_succ, ← hM', ← hIndexWeightEq, ← hmul]
    exact Nat.mul_le_mul_left _ ha
  exact Nat.le_of_mul_le_mul_right hPowLe hDPos14
omit hd in
omit [IsAlgClosed k] [CharZero k] in
theorem image_coordinate_field_le (Y : S.ι → K) : S.kerFixedField (S.map_mem2 Y) ≤ S.kerFixedField Y := by
  rw [PolarizedDynamicalSystem.kerFixedField, adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  refine algebra_adjoin_le_adjoin k _ ?_
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨S.F i, rfl⟩

omit hd [IsAlgClosed k] [CharZero k] in
theorem on_map_endomorphism (φ : K →ₐ[k] K) {Y : S.ι → K} (hY : S.On2 Y) : S.On2 (φ ∘ Y) := by
  intro P hP
  have hP' : aeval Y P = 0 := hY hP
  change aeval (fun i => φ (Y i)) P = 0
  rw [← comp_aeval_apply, hP', map_zero]

omit hd [IsAlgClosed k] [CharZero k] in
theorem scheme_map_comp_endomorphism (φ : K →ₐ[k] K) (Y : S.ι → K) : S.map_mem2 (φ ∘ Y) = φ ∘ S.map_mem2 Y := by
  funext i
  exact (comp_aeval_apply Y φ (S.F i)).symm

omit hd in
theorem exists_fiber_aut_of_full_degree [IsAlgClosed K] {Y Y' : S.ι → K} (hY : S.On2 Y) (E : IntermediateField k K)
    (h : (S.kerFixedField (S.map_mem2 Y) ⊔ E).relfinrank (S.kerFixedField Y ⊔ E) = S.d ^ S.n) (hY' : S.On2 Y') (he : S.map_mem2 Y' = S.map_mem2 Y) :
    ∃ φ : K ≃ₐ[k] K, φ ∘ Y = Y' ∧ ∀ a ∈ E, φ a = a := by
  classical
  set L := S.kerFixedField (S.map_mem2 Y) ⊔ E with hL
  have hle : L ≤ S.kerFixedField Y ⊔ E := sup_le_sup_right (image_coordinate_field_le S Y) E
  have hadj : adjoin L (Set.range Y) = extendScalars hle := by
    apply restrictScalars_injective k
    rw [restrictScalars_adjoin_eq_sup, extendScalars_restrictScalars, hL]
    change S.kerFixedField (S.map_mem2 Y) ⊔ E ⊔ S.kerFixedField Y = S.kerFixedField Y ⊔ E
    rw [sup_right_comm, sup_eq_right.2 (image_coordinate_field_le S Y)]
  have hfin : Module.finrank L (adjoin L (Set.range Y)) = S.d ^ S.n := by
    rw [hadj, ← relfinrank_eq_finrank_of_le]
    exact h
  have hpos : 0 < S.d ^ S.n := pow_pos (by have := S.two_le; omega) _
  have : FiniteDimensional L (adjoin L (Set.range Y)) := FiniteDimensional.of_finrank_pos (hfin ▸ hpos)
  have hsep : ∀ i, IsSeparable L (Y i) := fun i => by
    have hi : IsIntegral L (Y i) :=
      (isIntegral_iff (x := (⟨Y i, subset_adjoin L _ ⟨i, rfl⟩⟩ : adjoin L (Set.range Y)))).1 (.of_finite L _)
    exact (minpoly.irreducible hi).separable
  have hcard := BoundContext.D.ncard_separable_orbit_eq_finrank (k := L) Y hsep
  rw [hfin] at hcard
  have hsub : {y' | ∃ τ : K ≃ₐ[L] K, y' = τ ∘ Y} ⊆ {y | S.On2 y ∧ S.map_mem2^[1] y = S.map_mem2 Y} := by
    rintro _ ⟨τ, rfl⟩
    refine ⟨on_map_endomorphism S ((τ : K →ₐ[L] K).restrictScalars k) hY, ?_⟩
    rw [Function.iterate_one]
    refine (scheme_map_comp_endomorphism S ((τ : K →ₐ[L] K).restrictScalars k) Y).trans ?_
    funext i
    exact τ.commutes ⟨S.map_mem2 Y i, le_sup_left (b := E) (subset_adjoin k _ ⟨i, rfl⟩)⟩
  have heq := Set.eq_of_subset_of_ncard_le hsub
    (by rw [hcard]; simpa using S.fiber_card_le_degree2 1 (S.map_mem2 Y)) (S.finite_iterate_fiber2 1 (S.map_mem2 Y))
  obtain ⟨τ, hτ⟩ : Y' ∈ {y' | ∃ τ : K ≃ₐ[L] K, y' = τ ∘ Y} := heq ▸ ⟨hY', by simpa using he⟩
  exact ⟨τ.restrictScalars k, hτ.symm, fun a ha => τ.commutes ⟨a, le_sup_right (a := S.kerFixedField (S.map_mem2 Y)) ha⟩⟩
omit hd in
omit [IsAlgClosed k] [CharZero k] in
theorem exists_preimage_of_monic_root [IsAlgClosed K] {O : ValuationSubring K} (ξ : O →+* Ω) {p : Polynomial O}
    (hp : p.Monic) {c : Ω} (hc : (p.map ξ).IsRoot c) : ∃ b, ξ b = c := by
  induction h : p.natDegree generalizing p with
  | zero =>
    obtain rfl := Polynomial.eq_one_of_monic_natDegree_zero hp h
    simp at hc
  | succ n ih =>
    have hIndexWeightEq : (p.map (algebraMap O K)).natDegree = n + 1 := by
      rw [Polynomial.Monic.natDegree_map hp, h]
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (p.map (algebraMap O K)) fun h0 => by
      rw [Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le] at hIndexWeightEq
      omega
    have hrIntegral : IsIntegral O r := ⟨p, hp, by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hr⟩
    obtain ⟨r', rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hrIntegral
    have hAnnihilated : p.IsRoot r' := by
      apply Subtype.val_injective
      rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply] at hr
      simpa using hr
    have hfac := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hAnnihilated
    have hm : (p /ₘ (Polynomial.X - Polynomial.C r')).Monic :=
      (Polynomial.monic_X_sub_C r').of_mul_monic_left (hfac.symm ▸ hp)
    have hn : (p /ₘ (Polynomial.X - Polynomial.C r')).natDegree = n := by
      have := congrArg Polynomial.natDegree hfac
      rw [(Polynomial.monic_X_sub_C r').natDegree_mul hm, Polynomial.natDegree_X_sub_C, h] at this
      omega
    rw [← hfac, Polynomial.IsRoot, Polynomial.map_mul, Polynomial.eval_mul, mul_eq_zero] at hc
    rcases hc with hc | hc
    · simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at hc
      exact ⟨r', hc.symm⟩
    · exact ih hm hc hn

omit [IsAlgClosed k] [CharZero k] [Algebra k K] hd in
theorem mem_specialization_range_of_integral [IsAlgClosed K] {O : ValuationSubring K} (ξ : O →+* Ω)
    {A : Subalgebra k Ω} (hA : ∀ a ∈ A, a ∈ ξ.range) {c : Ω} (hc : IsIntegral A c) : c ∈ ξ.range := by
  obtain ⟨p, hp, hpc⟩ := hc
  have hl : p.map (algebraMap A Ω) ∈ Polynomial.lifts ξ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact RingHom.mem_range.mp (hA _ (p.coeff n).2)
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (hp.map _)
  obtain ⟨b, hb⟩ := exists_preimage_of_monic_root ξ hqm (c := c) (by
    rw [hq, Polynomial.IsRoot, Polynomial.eval_map]
    exact hpc)
  exact ⟨b, hb⟩

omit [IsAlgClosed k] [CharZero k] hd in
theorem mem_valuation_subring_of_integral2 {O : ValuationSubring K} {A : Subalgebra k K} (hA : ∀ a ∈ A, a ∈ O) {c : K}
    (hc : IsIntegral A c) : c ∈ O := by
  obtain ⟨p, hp, hpc⟩ := hc
  let f : A →+* O := (algebraMap A K).codRestrict O fun a => hA _ a.2
  have hint : IsIntegral O c := ⟨p.map f, hp.map f, by
    rw [Polynomial.eval₂_map]
    exact hpc⟩
  obtain ⟨b, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact b.2

omit hd in
theorem lift_pair_specialization_of_fiber_aut [IsAlgClosed K] [IsAlgClosed Ω] {Y : S.ι → K} {Q : T.ι → K} (hY : S.GeneralPosition2 Y) (hQ : T.On2 Q)
    (ht : ∀ Y', S.On2 Y' → S.map_mem2 Y' = S.map_mem2 Y → ∃ φ : K ≃ₐ[k] K, φ ∘ Y = Y' ∧ φ ∘ T.map_mem2 Q = T.map_mem2 Q)
    {y : S.ι → Ω} {q : T.ι → Ω} (hy : S.On2 y) (h : defectIdeal k (Sum.elim (S.map_mem2 Y) (T.map_mem2 Q)) ≤ defectIdeal k (Sum.elim (S.map_mem2 y) q)) :
    ∃ q', defectIdeal k (Sum.elim Y Q) ≤ defectIdeal k (Sum.elim y q') ∧ T.map_mem2 q' = q := by
  classical
  obtain ⟨O, hO, hx, ξ, hNormalized, hCoordEq, hXiNeZero⟩ := stageFactor (Ω := K) (K := Ω) h
  have hYMap : ∀ i, S.map_mem2 Y i ∈ O := fun i => hx (Sum.inl i)
  have hQMem : ∀ j, T.map_mem2 Q j ∈ O := fun j => hx (Sum.inr j)
  have hXiMapY : ∀ i, ξ ⟨_, hYMap i⟩ = S.map_mem2 y i := fun i => hCoordEq (Sum.inl i)
  have hXiMapQ : ∀ j, ξ ⟨_, hQMem j⟩ = q j := fun j => hCoordEq (Sum.inr j)
  have hcong : ∀ a b : O, ξ a = ξ b → O.valuation ((a : K) - b) < 1 := fun a b hab =>
    (hXiNeZero (a - b)).mp (by rw [map_sub, hab, sub_self])
  have hXiLocal : ∀ a b : O, O.valuation ((a : K) - b) < 1 → ξ a = ξ b := fun a b hab =>
    sub_eq_zero.mp (by rw [← map_sub]; exact (hXiNeZero (a - b)).mpr hab)
  have hyr : ∀ i, y i ∈ ξ.range := fun i => by
    refine mem_specialization_range_of_integral ξ (fun a ha => ?_) (S.coord_isIntegral_on hy i)
    refine Algebra.adjoin_le (S := { ξ.range with
      algebraMap_mem' := fun c => ⟨⟨_, hO c⟩, hNormalized c⟩ }) ?_ ha
    rintro _ ⟨j, rfl⟩
    exact ⟨_, hXiMapY j⟩
  choose z hz using fun i => RingHom.mem_range.mp (hyr i)
  obtain ⟨Y', hYPrimeOn, hYPrimeMap, hYPrimeClose⟩ := S.exists_gp_preimage_iterate 1 ((S.generalPosition_map hY.ge).mpr hY) O hO (fun i => (z i : K))
    (fun i => (z i).2) (fun P hP => by
      obtain ⟨hm, he⟩ := aeval_mem_valuation2 hO ξ hNormalized (fun i => (z i).2) P
      refine (hXiNeZero ⟨_, hm⟩).mp ?_
      rw [he]
      simp only [Subtype.coe_eta, hz]
      exact RingHom.mem_ker.mp (hy hP))
    (fun i => by
      obtain ⟨hm, he⟩ := aeval_mem_valuation2 hO ξ hNormalized (fun i => (z i).2) (S.F i)
      refine hcong ⟨_, hm⟩ ⟨_, hYMap i⟩ ?_
      rw [he, hXiMapY]
      simp only [Subtype.coe_eta, hz]
      rfl)
  rw [Function.iterate_one] at hYPrimeMap
  have hYPrimeMem2 : ∀ i, Y' i ∈ O := fun i => by
    have := O.add_mem _ _ (O.mem_of_valuation_le_one _ (hYPrimeClose i).le) (z i).2
    rwa [sub_add_cancel] at this
  have hXiYPrime : ∀ i, ξ ⟨_, hYPrimeMem2 i⟩ = y i := fun i => by
    rw [← hz i]
    exact hXiLocal _ _ (hYPrimeClose i)
  obtain ⟨φ, hPhiMem, hPhiEq⟩ := ht Y' hYPrimeOn hYPrimeMap
  have hPhiQOn : T.On2 (φ ∘ Q) := by
    intro P hP
    show aeval (fun j => (φ : K →ₐ[k] K) (Q j)) P = 0
    rw [← MvPolynomial.comp_aeval_apply, RingHom.mem_ker.mp (hQ hP), map_zero]
  have hMapPhiQ : T.map_mem2 (φ ∘ Q) = T.map_mem2 Q := by
    have := map_comp_alg_hom T (φ : K →ₐ[k] K) Q
    rw [AlgEquiv.coe_toAlgHom] at this
    rw [this, hPhiEq]
  have hPhiQMem : ∀ j, φ (Q j) ∈ O := fun j => by
    have hi := T.coord_isIntegral_on hPhiQOn j
    rw [hMapPhiQ] at hi
    refine mem_valuation_subring_of_integral2 (fun a ha => ?_) hi
    refine Algebra.adjoin_le (S := { O.toSubring with algebraMap_mem' := hO }) ?_ ha
    rintro _ ⟨j, rfl⟩
    exact hQMem j
  refine ⟨fun j => ξ ⟨_, hPhiQMem j⟩, fun P hP => ?_, funext fun j => ?_⟩
  · have hx' : ∀ s, Sum.elim Y' (φ ∘ Q) s ∈ O := fun s => by
      cases s with
      | inl i => exact hYPrimeMem2 i
      | inr j => exact hPhiQMem j
    obtain ⟨hm, he⟩ := aeval_mem_valuation2 hO ξ hNormalized hx' P
    have hElimEq : (fun s => ξ ⟨Sum.elim Y' (φ ∘ Q) s, hx' s⟩) = Sum.elim y fun j => ξ ⟨_, hPhiQMem j⟩ := by
      funext s
      cases s with
      | inl i => exact hXiYPrime i
      | inr j => rfl
    have h0 : aeval (Sum.elim Y' (φ ∘ Q)) P = 0 := by
      have e : Sum.elim Y' (φ ∘ Q) = fun s => (φ : K →ₐ[k] K) (Sum.elim Y Q s) := by
        rw [← hPhiMem]
        funext s
        cases s <;> rfl
      rw [e, ← MvPolynomial.comp_aeval_apply, RingHom.mem_ker.mp hP, map_zero]
    show aeval _ P = 0
    rw [← hElimEq, ← he, show (⟨_, hm⟩ : O) = 0 from Subtype.ext h0, map_zero]
  · obtain ⟨hm, he⟩ := aeval_mem_valuation2 hO ξ hNormalized (x := fun j => φ (Q j)) hPhiQMem (T.F j)
    show aeval _ (T.F j) = q j
    rw [← he, ← hXiMapQ j]
    exact congrArg ξ (Subtype.ext (congrFun hMapPhiQ j))
omit [IsAlgClosed k] [CharZero k] hd in
theorem algebraicIndependent_pow [Algebra Ω K] {t : ι → K} (ht : AlgebraicIndependent Ω t) {n : ℕ}
    (hn : 0 < n) : AlgebraicIndependent Ω fun i => t i ^ n := by
  rw [algebraicIndependent_iff_injective_aeval] at ht ⊢
  have he : (aeval fun i => t i ^ n : MvPolynomial ι Ω →ₐ[Ω] K) = (aeval t).comp (expand n) := by
    ext i
    simp
  rw [he, AlgHom.coe_comp]
  exact ht.comp (expand_injective hn)
omit [IsAlgClosed k] [CharZero k] hd in
theorem image_pair_ideal_eq_of_ideal_eq {y : S.ι → Ω} {q : T.ι → Ω} {y' : S.ι → K} {q' : T.ι → K}
    (h : defectIdeal k (Sum.elim y q) = defectIdeal k (Sum.elim y' q')) :
    defectIdeal k (Sum.elim (S.map_mem2 y) (T.map_mem2 q)) = defectIdeal k (Sum.elim (S.map_mem2 y') (T.map_mem2 q')) := by
  have key : ∀ {M : Type} [Field M] [Algebra k M] (a : S.ι → M) (b : T.ι → M),
      defectIdeal k (Sum.elim (S.map_mem2 a) (T.map_mem2 b)) = (defectIdeal k (Sum.elim a b)).comap
        (bind₁ (Sum.elim (fun i => rename Sum.inl (S.F i)) (fun j => rename Sum.inr (T.F j)))) := by
    intro M _ _ a b
    ext P
    simp only [defectIdeal, RingHom.mem_ker, Ideal.mem_comap, aeval_bind₁]
    congr! 2
    ext (i | j) <;> simp [PolarizedDynamicalSystem.map_mem2, aeval_rename]
  rw [key, key, h]
omit [IsAlgClosed k] [CharZero k] hd in
theorem ratio_field_inclusion_map_iff (j : Ω →ₐ[k] K) (y : σ → Ω) (q : T.ι → Ω) :
    embed2 (j ∘ q) ⊆ adjoin k (embed2 (j ∘ y) ∪ embed2 (T.map_mem2 (j ∘ q))) ↔ embed2 q ⊆ adjoin k (embed2 y ∪ embed2 (T.map_mem2 q)) := by
  have hj : Function.Injective j := (j : Ω →+* K).injective
  rw [projective_ratios_map, projective_ratios_map, map_comp_alg_hom, projective_ratios_map, ← Set.image_union, ← IntermediateField.adjoin_map,
    IntermediateField.coe_map, Set.image_subset_image_iff hj]
theorem join_stability_and_ratio_inclusion_of_generic {y : S.ι → Ω} {q : T.ι → Ω} (hs : bihomogeneousJoinIdeal k (S.map_mem2 y) (T.map_mem2 q) = bihomogeneousJoinIdeal k y q)
    (hr : embed2 q ⊆ adjoin k (embed2 y ∪ embed2 (T.map_mem2 q))) {y' : S.ι → K} {q' : T.ι → K} (h : defectIdeal k (Sum.elim y' q') = bihomogeneousJoinIdeal k y q) :
    defectIdeal k (Sum.elim (S.map_mem2 y') (T.map_mem2 q')) = bihomogeneousJoinIdeal k y q ∧ embed2 q' ⊆ adjoin k (embed2 y' ∪ embed2 (T.map_mem2 q')) := by
  obtain ⟨L, _, _, _, _, _, t, ht⟩ := exists_graded_extension_with_bounds k Ω
  have hS : 0 < S.d := by have := S.two_le; omega
  have hNonzero : ∀ i, t i ≠ 0 := ht.ne_zero
  have hx : defectIdeal k (Sum.elim (t 0 • (algebraMap Ω L ∘ y)) (t 1 • (algebraMap Ω L ∘ q))) = bihomogeneousJoinIdeal k y q := scaled_pair_ideal_eq_bihom_ideal ht y q
  have hMapSBaseChange : ∀ (c : L) (w : S.ι → Ω), S.map_mem2 (c • (algebraMap Ω L ∘ w)) = c ^ S.d • (algebraMap Ω L ∘ S.map_mem2 w) := by
    intro c w
    rw [eval_smul2]
    exact congrArg _ (map_comp_alg_hom S (IsScalarTower.toAlgHom k Ω L) w)
  have hMapTBaseChange : ∀ (c : L) (w : T.ι → Ω), T.map_mem2 (c • (algebraMap Ω L ∘ w)) = c ^ S.d • (algebraMap Ω L ∘ T.map_mem2 w) := by
    intro c w
    rw [eval_smul2, hd]
    exact congrArg _ (map_comp_alg_hom T (IsScalarTower.toAlgHom k Ω L) w)
  have hPowBound8 : defectIdeal k (Sum.elim (t 0 ^ S.d • (algebraMap Ω L ∘ S.map_mem2 y)) (t 1 ^ S.d • (algebraMap Ω L ∘ T.map_mem2 q))) =
      bihomogeneousJoinIdeal k (S.map_mem2 y) (T.map_mem2 q) := scaled_pair_ideal_eq_bihom_ideal (algebraicIndependent_pow ht hS) (S.map_mem2 y) (T.map_mem2 q)
  refine ⟨?_, ?_⟩
  · rw [← image_pair_ideal_eq_of_ideal_eq S T (hx.trans h.symm), hMapSBaseChange, hMapTBaseChange, hPowBound8, hs]
  · obtain ⟨K₀, _, _, x₀, j, j', hj, hj'⟩ := exists_common_model_of_defect_ideal_eq (hx.trans h.symm)
    have hy' : y' = j' ∘ (x₀ ∘ Sum.inl) := by rw [← Function.comp_assoc, hj']; rfl
    have hq' : q' = j' ∘ (x₀ ∘ Sum.inr) := by rw [← Function.comp_assoc, hj']; rfl
    have hy₁ : j ∘ (x₀ ∘ Sum.inl) = t 0 • (algebraMap Ω L ∘ y) := by rw [← Function.comp_assoc, hj]; rfl
    have hq₁ : j ∘ (x₀ ∘ Sum.inr) = t 1 • (algebraMap Ω L ∘ q) := by rw [← Function.comp_assoc, hj]; rfl
    rw [hy', hq', ratio_field_inclusion_map_iff, ← ratio_field_inclusion_map_iff T j, hy₁, hq₁, hMapTBaseChange, projective_ratios_smul _ (hNonzero 0),
      projective_ratios_smul _ (hNonzero 1), projective_ratios_smul _ (pow_ne_zero _ (hNonzero 1))]
    have hr' := (ratio_field_inclusion_map_iff T (IsScalarTower.toAlgHom k Ω L) y q).2 hr
    rw [map_comp_alg_hom] at hr'
    exact hr'
end pair

end
end BoundContext.ProjectiveIncidence
