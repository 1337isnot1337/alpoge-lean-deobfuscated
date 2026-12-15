/- Reading edition
Combines formal smoothness of the generic and closed fibers with finiteness of integral
closure to establish smoothness for a parameter and its inverse.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace SmoothClosuresOfGoodReduction

open NumberField Module IntermediateField TensorProduct

theorem formallySmooth_tensor_of_ringHom {R S k k' A : Type} [CommRing R] [CommRing S] [Algebra R S] [Field k]
    [Algebra R k] [Field k'] [CommRing A] [Algebra k' A] [Algebra.FormallySmooth k' A]
    (e : k ≃+* k') (β : S →+* A)
    (hc : ∀ r, β (algebraMap R S r) = algebraMap k' A (e (algebraMap R k r)))
    (T : Submonoid R) (hT : ∀ x : k, ∃ a, ∃ s ∈ T, x * algebraMap R k s = algebraMap R k a)
    (hNonzero : ∀ s ∈ T, algebraMap R k s ≠ 0)
    (hsurj : ∀ y : A, ∃ b, ∃ s ∈ T, y * β (algebraMap R S s) = β b)
    (hKer : ∀ b, β b = 0 → (1 : k) ⊗ₜ[R] b = 0) :
    Algebra.FormallySmooth k (k ⊗[R] S) := by
  let : Algebra k k' := e.toRingHom.toAlgebra
  let : Algebra k A := ((algebraMap k' A).comp e.toRingHom).toAlgebra
  let : Algebra R A := ((algebraMap k A).comp (algebraMap R k)).toAlgebra
  have : IsScalarTower k k' A := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R k A := .of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallySmooth k k' :=
    .of_equiv (AlgEquiv.ofRingEquiv (f := e) fun _ => rfl : k ≃ₐ[k] k')
  have : Algebra.FormallySmooth k A := .comp k k' A
  let betaMap : S →ₐ[R] A := { β with commutes' := fun r => hc r }
  let HasCompatibleGaloisLift : k ⊗[R] S →ₐ[k] A :=
    Algebra.TensorProduct.lift (Algebra.ofId k A) betaMap fun _ _ => Commute.all _ _
  have hL : ∀ x b, HasCompatibleGaloisLift (x ⊗ₜ b) = algebraMap k A x * β b := fun x b => by
    rw [Algebra.TensorProduct.lift_tmul]; rfl
  have hBetaAux19 : ∀ s, β (algebraMap R S s) = algebraMap k A (algebraMap R k s) := fun s => hc s
  have rescaleUnit : ∀ z : k ⊗[R] S, ∃ b, ∃ s ∈ T, z = (algebraMap R k s)⁻¹ ⊗ₜ b := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul x b =>
      obtain ⟨a, s, hs, h⟩ := hT x
      refine ⟨a • b, s, hs, ?_⟩
      have hx : x = (algebraMap R k s)⁻¹ * algebraMap R k a := by
        rw [← h, mul_comm x, ← mul_assoc, inv_mul_cancel₀ (hNonzero s hs), one_mul]
      rw [hx, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_comm]
    | add x y hx hy =>
      obtain ⟨b, s, hs, rfl⟩ := hx
      obtain ⟨b', s', hs', rfl⟩ := hy
      refine ⟨s' • b + s • b', s * s', T.mul_mem hs hs', ?_⟩
      have h1 : (algebraMap R k s)⁻¹ = algebraMap R k s' * (algebraMap R k (s * s'))⁻¹ := by
        rw [map_mul]; field_simp [hNonzero s hs, hNonzero s' hs']
      have h2 : (algebraMap R k s')⁻¹ = algebraMap R k s * (algebraMap R k (s * s'))⁻¹ := by
        rw [map_mul]; field_simp [hNonzero s hs, hNonzero s' hs']
      rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', Algebra.smul_def, Algebra.smul_def,
        ← h1, ← h2]
  have bij : Function.Bijective HasCompatibleGaloisLift := by
    refine ⟨(injective_iff_map_eq_zero HasCompatibleGaloisLift).2 fun z hz => ?_, fun y => ?_⟩
    · obtain ⟨b, s, hs, rfl⟩ := rescaleUnit z
      rw [hL] at hz
      have hb : β b = 0 := by
        have h2 := congrArg (algebraMap k A (algebraMap R k s) * ·) hz
        simpa [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hNonzero s hs)] using h2
      have h1 := hKer b hb
      rw [show (algebraMap R k s)⁻¹ ⊗ₜ[R] b = (algebraMap R k s)⁻¹ • ((1 : k) ⊗ₜ[R] b) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], h1, smul_zero]
    · obtain ⟨b, s, hs, h⟩ := hsurj y
      refine ⟨(algebraMap R k s)⁻¹ ⊗ₜ b, ?_⟩
      rw [hL, ← h, hBetaAux19, mul_comm y, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hNonzero s hs), map_one,
        one_mul]
  exact .of_equiv (AlgEquiv.ofBijective HasCompatibleGaloisLift bij).symm

end SmoothClosuresOfGoodReduction

namespace SmoothClosuresOfGoodReduction

open NumberField Module IntermediateField TensorProduct

theorem finiteType_closure_of_finite {R K : Type} [CommRing R] [Field K] [Algebra R K] (t : K)
    (h : Module.Finite (Algebra.adjoin R {t}) (integralClosure (Algebra.adjoin R {t}) K)) :
    Algebra.FiniteType R (integralClosureAdjoin R t) := by
  have h1 : Algebra.FiniteType R (Algebra.adjoin R {t}) :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton t)
  have h2 : Algebra.FiniteType R (integralClosure (Algebra.adjoin R {t}) K) :=
    h1.trans inferInstance
  let e : integralClosure (Algebra.adjoin R {t}) K ≃ₐ[R] integralClosureAdjoin R t :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl,
      commutes' := fun _ => rfl }
  exact h2.equiv e

end SmoothClosuresOfGoodReduction

namespace SmoothClosuresOfGoodReduction

open NumberField Module IntermediateField TensorProduct

theorem wittForm (hc : Field.IntegralClosureProperties) {k K : Type} [Field k] [PerfectField k] [Field K] [Algebra k K]
    (t : K) (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) :
    IsAffineDedekindModel (integralClosureAdjoin k t) := by
  obtain ⟨h1, h2, h3, -⟩ := hc k K t ht hfin
  refine ⟨finiteType_closure_of_finite t h1, h2, ?_⟩
  have : FaithfulSMul (integralClosureAdjoin k t) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  refine .of_field _ _ fun z => ?_
  obtain ⟨c, hc, hc0, hcz⟩ := h3 z
  refine ⟨⟨c * z, hcz⟩, ⟨c, isIntegral_algebraMap (x := (⟨c, hc⟩ : Algebra.adjoin k {t}))⟩, ?_⟩
  change z = c * z / c
  rw [mul_div_cancel_left₀ _ hc0]

theorem contDiff_mollify (hc : Field.IntegralClosureProperties) (hs : AffineDedekindModelSmoothness) {k K : Type} [Field k] [PerfectField k]
    [Field K] [Algebra k K] (t : K) (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) :
    Algebra.FormallySmooth k (integralClosureAdjoin k t) :=
  (hs k K ⟨t, ht, hfin⟩ _ (wittForm hc t ht hfin)).1.formallySmooth

end SmoothClosuresOfGoodReduction

namespace SmoothClosuresOfGoodReduction

open NumberField Module IntermediateField TensorProduct

section IndexSet
variable {F : Type} [Field F] [NumberField F] {w : FinitePlace F} {O : Subring F}

theorem eq_finitePlace_valuation_integer (h : ∀ a, a ∈ O ↔ w a ≤ 1) : O = (w.maximalIdeal.valuation F).integer := by
  ext a
  rw [h, Valuation.mem_integer_iff, ← w.norm_embedding_eq, FinitePlace.norm_embedding',
    ← NNReal.coe_one, NNReal.coe_le_coe,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]

theorem is_discrete_valuation_ring_of_finite_place2 (h : ∀ a, a ∈ O ↔ w a ≤ 1) : IsDiscreteValuationRing O := by
  obtain rfl := eq_finitePlace_valuation_integer h
  infer_instance

theorem is_fraction_ring_of_finite_place (h : ∀ a, a ∈ O ↔ w a ≤ 1) : IsFractionRing O F := by
  obtain rfl := eq_finitePlace_valuation_integer h
  infer_instance

theorem prime_eq_bot_or_maximalIdeal {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (I : Ideal R) [I.IsPrime] : I = ⊥ ∨ I = IsLocalRing.maximalIdeal R := by
  by_cases hI : I = ⊥
  · exact Or.inl hI
  · exact Or.inr (IsLocalRing.eq_maximalIdeal (Ideal.IsPrime.isMaximal inferInstance hI))

end IndexSet

section Red
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}
  (D : Field.FrobeniusPointReduction F K g)

theorem rho_eq_zero_iff_valuation_lt_one (f : D.V) : D.ρ f = 0 ↔ D.V.valuation f.1 < 1 := by
  rw [← ValuationSubring.valuation_lt_one_iff,
    ← IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective D.ρ D.surjective_to_field), RingHom.mem_ker]

theorem algebra_map_mem_iff (a : F) : algebraMap F K a ∈ D.V ↔ a ∈ D.O := (D.mem a).2.trans (D.mem a).1.symm

theorem rho_constant_mem_range (f : D.V) (hf : f.1 ∈ (algebraMap F K).range) :
    D.ρ f ∈ (algebraMap D.κ D.L).range := by
  have h : D.ρ f ∈ D.ρ '' {f | f.1 ∈ (algebraMap F K).range} := ⟨f, hf, rfl⟩
  rwa [D.constants] at h

theorem exists_surjective_constant_reduction : ∃ τ : D.O →+* D.κ, Function.Surjective τ ∧
    ∀ (a : D.O) (f : D.V), f.1 = algebraMap F K a → D.ρ f = algebraMap D.κ D.L (τ a) := by
  let c : D.O →+* D.V :=
    ((algebraMap F K).comp D.O.subtype).codRestrict D.V fun a => (algebra_map_mem_iff D a).2 a.2
  have inj := (algebraMap D.κ D.L).injective
  choose t ht using fun a : D.O => rho_constant_mem_range D (c a) ⟨a, rfl⟩
  refine ⟨⟨⟨⟨t, inj ?_⟩, fun a b => inj ?_⟩, inj ?_, fun a b => inj ?_⟩, fun x => ?_,
    fun a f hf => ?_⟩
  · simp only [ht, map_one]
  · simp only [ht, map_mul]
  · simp only [ht, map_zero]
  · simp only [ht, map_add]
  · obtain ⟨f, ⟨a, ha⟩, hf⟩ : algebraMap D.κ D.L x ∈ D.ρ '' {f | f.1 ∈ (algebraMap F K).range} := by
      rw [D.constants]; exact ⟨x, rfl⟩
    refine ⟨⟨a, (algebra_map_mem_iff D a).1 (ha ▸ f.2)⟩, inj ((ht _).trans ?_)⟩
    rw [← hf]
    exact congrArg D.ρ (Subtype.ext ha)
  · exact (congrArg D.ρ (Subtype.ext hf)).trans (ht a).symm

theorem rho_parameter_ne_zero : D.ρ D.φ ≠ 0 := fun h => D.regular.1 (h ▸ zero_mem _)

theorem valuation_parameter_eq_one : D.V.valuation D.φ.1 = 1 :=
  (D.V.valuation_le_one D.φ).antisymm
    (not_lt.1 fun h => rho_parameter_ne_zero D ((rho_eq_zero_iff_valuation_lt_one D _).2 h))

theorem parameter_transcendental_and_finite : Transcendental F D.φ.1 ∧ FiniteDimensional F⟮D.φ.1⟯ K :=
  (D.genus2.1.2 _ fun h => D.regular.1 (rho_constant_mem_range D _ h)).imp_right And.left

theorem reduced_parameter_trans_and_finite :
    Transcendental D.κ (D.ρ D.φ) ∧ FiniteDimensional D.κ⟮D.ρ D.φ⟯ D.L :=
  (D.genus2.2.2 _ D.regular.1).imp_right And.left

theorem mem_valuation_subring_of_mem_adjoin {f : K} (hf : f ∈ Algebra.adjoin D.O {D.φ.1}) : f ∈ D.V := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hx ▸ D.φ.2
  | algebraMap a => exact (algebra_map_mem_iff D a).2 a.2
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem rho_mem_adjoin (f : D.V) (hf : f.1 ∈ Algebra.adjoin D.O {D.φ.1}) :
    D.ρ f ∈ Algebra.adjoin D.κ {D.ρ D.φ} := by
  obtain ⟨f, hV⟩ := f
  change f ∈ _ at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin (congrArg D.ρ (Subtype.ext hx))
  | algebraMap a =>
    obtain ⟨b, hb⟩ := rho_constant_mem_range D ⟨_, hV⟩ ⟨a, rfl⟩
    exact hb ▸ Subalgebra.algebraMap_mem _ b
  | add x y hx' hy' hx hy =>
    exact (map_add D.ρ ⟨x, mem_valuation_subring_of_mem_adjoin D hx'⟩ ⟨y, mem_valuation_subring_of_mem_adjoin D hy'⟩).symm ▸
      add_mem (hx _) (hy _)
  | mul x y hx' hy' hx hy =>
    exact (map_mul D.ρ ⟨x, mem_valuation_subring_of_mem_adjoin D hx'⟩ ⟨y, mem_valuation_subring_of_mem_adjoin D hy'⟩).symm ▸
      mul_mem (hx _) (hy _)

def adjoinToValuationRing : Algebra.adjoin D.O {D.φ.1} →+* D.V :=
  (Algebra.adjoin D.O {D.φ.1}).val.toRingHom.codRestrict D.V fun f => mem_valuation_subring_of_mem_adjoin D f.2

theorem mem_valuation_subring_of_is_integral5 {f : K} (hf : IsIntegral (Algebra.adjoin D.O {D.φ.1}) f) : f ∈ D.V := by
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (hf.map_of_comp_eq (adjoinToValuationRing D) (RingHom.id K) (RingHom.ext fun _ => rfl) : IsIntegral D.V f)
  exact (show y.1 = f from hy) ▸ y.2

theorem isIntegral_rho_of_isIntegral (f : D.V) (hf : IsIntegral (Algebra.adjoin D.O {D.φ.1}) f.1) :
    IsIntegral (Algebra.adjoin D.κ {D.ρ D.φ}) (D.ρ f) := by
  let := (adjoinToValuationRing D).toAlgebra
  have : IsScalarTower (Algebra.adjoin D.O {D.φ.1}) D.V K := .of_algebraMap_eq fun _ => rfl
  have h : IsIntegral (Algebra.adjoin D.O {D.φ.1}) f :=
    (isIntegral_algebraMap_iff (B := K)).1 hf
  exact h.map_of_comp_eq ((D.ρ.comp (adjoinToValuationRing D)).codRestrict (Algebra.adjoin D.κ {D.ρ D.φ})
    fun x => rho_mem_adjoin D _ x.2) D.ρ (RingHom.ext fun _ => rfl)

def inv2 : D.V :=
  ⟨D.φ.1⁻¹, (D.V.valuation_le_one_iff _).1 (by rw [map_inv₀, valuation_parameter_eq_one, inv_one])⟩

theorem reduction_inv_parameter : D.ρ (inv2 D) = (D.ρ D.φ)⁻¹ := by
  have h : D.φ.1 ≠ 0 := fun h => by simpa [h] using valuation_parameter_eq_one D
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← map_mul, ← map_one D.ρ]
  exact congrArg D.ρ (Subtype.ext (inv_mul_cancel₀ h))

theorem adjoin_simple_inv_eq3 {k E : Type} [Field k] [Field E] [Algebra k E] (x : E) : k⟮x⁻¹⟯ = k⟮x⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k x)))
    (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k x⁻¹)))

def swap : Field.FrobeniusPointReduction F K g := { D with
  φ := inv2 D
  regular := by
    rw [reduction_inv_parameter, adjoin_simple_inv_eq3, show (inv2 D).1 = D.φ.1⁻¹ from rfl, adjoin_simple_inv_eq3]
    exact ⟨fun ⟨a, ha⟩ => D.regular.1 ⟨a⁻¹, by rw [map_inv₀, ha, inv_inv]⟩, D.regular.2⟩ }

end Red

end SmoothClosuresOfGoodReduction

namespace SmoothClosuresOfGoodReduction

open NumberField Module IntermediateField TensorProduct

section Main
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}

theorem exists_inclusion_of_subset {R k L : Type} [CommRing R] [CommRing k] [CommRing L] [Algebra R L] [Algebra k L]
    (S : Subalgebra R L) (A : Subalgebra k L) (h : ∀ x ∈ S, x ∈ A) : ∃ β : S →+* A, ∀ x, (β x : L) = x :=
  ⟨S.val.toRingHom.codRestrict A fun x => h x.1 x.2, fun _ => rfl⟩

theorem transcendental_image {R S k A : Type} [CommRing R] [IsDomain R] [CommRing S] [Algebra R S] [Field k] [Algebra R k]
    [IsFractionRing R k] [CommRing A] [Algebra k A] [Algebra.FormallySmooth k A] (β : S →+* A)
    (hc : ∀ r, β (algebraMap R S r) = algebraMap k A (algebraMap R k r))
    (hs : ∀ y, ∃ b, ∃ s ∈ nonZeroDivisors R, y * β (algebraMap R S s) = β b) (hz : ∀ b, β b = 0 → b = 0) :
    Algebra.FormallySmooth (⊥ : Ideal R).ResidueField ((⊥ : Ideal R).Fiber S) := by
  refine formallySmooth_tensor_of_ringHom (IsLocalization.algEquiv (nonZeroDivisors R) (⊥ : Ideal R).ResidueField k).toRingEquiv β
    (fun r => (hc r).trans (congrArg _ (AlgEquiv.commutes _ r).symm)) (nonZeroDivisors R) (fun x => ?_)
    (fun s hs => ?_) hs (fun b hb => ?_)
  · obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) x
    exact ⟨a, s, s.2, h⟩
  · exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  · rw [hz b hb, TensorProduct.tmul_zero]

theorem clear_generic_closure_denominator (E : FieldArithmeticInputs) (D : Field.FrobeniusPointReduction F K g)
    (β : integralClosureAdjoin D.O D.φ.1 →+* integralClosureAdjoin F D.φ.1) (h : ∀ x, (β x : K) = x)
    (y : integralClosureAdjoin F D.φ.1) : ∃ b, ∃ s ∈ nonZeroDivisors D.O,
      y * β (algebraMap D.O _ s) = β b := by
  obtain ⟨-, -, hVal2, hClosed4⟩ := E.regular F K g D
  obtain ⟨-, hClosed4⟩ := hClosed4 D.φ.1 (Set.mem_insert _ _)
  obtain ⟨a, ha⟩ := hVal2 y.1
  by_cases hy : y.1 ∈ D.V
  · refine ⟨⟨y.1, (hClosed4 y.1).2 ⟨hy, y.2⟩⟩, 1, one_mem _, Subtype.ext ?_⟩
    rw [map_one, map_one, mul_one, h]
  · have hy' : 1 < D.V.valuation y.1 := not_le.1 fun h => hy ((D.V.valuation_le_one_iff _).1 h)
    have ha0 : a ≠ 0 := fun h => by simp [h] at ha; simp [ha] at hy'
    have hinv : algebraMap F K a⁻¹ ∈ D.V := by
      rw [← D.V.valuation_le_one_iff, map_inv₀, map_inv₀, ← ha]
      exact (inv_lt_one_of_one_lt₀ hy').le
    have hs : a⁻¹ ∈ D.O := (algebra_map_mem_iff D _).1 hinv
    have hb : algebraMap F K a⁻¹ * y.1 ∈ D.V := by
      rw [← D.V.valuation_le_one_iff, map_mul, ha, ← map_mul D.V.valuation,
        ← map_mul (algebraMap F K), inv_mul_cancel₀ ha0, map_one, map_one]
    refine ⟨⟨_, (hClosed4 _).2 ⟨hb, (integralClosureAdjoin F D.φ.1).mul_mem (Subalgebra.algebraMap_mem _ a⁻¹) y.2⟩⟩,
      ⟨a⁻¹, hs⟩, mem_nonZeroDivisors_of_ne_zero fun h' => ?_, Subtype.ext ?_⟩
    · exact inv_ne_zero ha0 ((Subtype.ext_iff.1 h').trans (ZeroMemClass.coe_zero _))
    · rw [MulMemClass.coe_mul, h, h, Subalgebra.coe_algebraMap,
        IsScalarTower.algebraMap_apply D.O F K, mul_comm]
      rfl

theorem closure_inclusion_eq_zero (D : Field.FrobeniusPointReduction F K g)
    (β : integralClosureAdjoin D.O D.φ.1 →+* integralClosureAdjoin F D.φ.1) (h : ∀ x, (β x : K) = x)
    (b : integralClosureAdjoin D.O D.φ.1) (hb : β b = 0) : b = 0 := by
  apply Subtype.ext
  rw [← h, hb, ZeroMemClass.coe_zero, ZeroMemClass.coe_zero]

theorem generic2 (E : FieldArithmeticInputs) (hs : AffineDedekindModelSmoothness) (D : Field.FrobeniusPointReduction F K g) [IsFractionRing D.O F] :
    Algebra.FormallySmooth (⊥ : Ideal D.O).ResidueField
      ((⊥ : Ideal D.O).Fiber (integralClosureAdjoin D.O D.φ.1)) := by
  obtain ⟨β, h⟩ := exists_inclusion_of_subset (integralClosureAdjoin D.O D.φ.1) (integralClosureAdjoin F D.φ.1)
    fun f hf => (((E.regular F K g D).2.2.2 D.φ.1 (Set.mem_insert _ _)).2 f |>.1 hf).2
  obtain ⟨hStepError, hfin⟩ := parameter_transcendental_and_finite D
  have := contDiff_mollify E.closure hs D.φ.1 hStepError hfin
  refine transcendental_image (k := F) β (fun r => Subtype.ext ?_) (clear_generic_closure_denominator E D β h) (closure_inclusion_eq_zero D β h)
  rw [h, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap, ← IsScalarTower.algebraMap_apply]

theorem formally_smooth_special_fiber (E : FieldArithmeticInputs) (hs : AffineDedekindModelSmoothness) (D : Field.FrobeniusPointReduction F K g)
    [IsLocalRing D.O] :
    Algebra.FormallySmooth (IsLocalRing.maximalIdeal D.O).ResidueField
      ((IsLocalRing.maximalIdeal D.O).Fiber (integralClosureAdjoin D.O D.φ.1)) := by
  obtain ⟨hκ, -, hVal2, hClosed4⟩ := E.regular F K g D
  obtain ⟨-, hClosed4⟩ := hClosed4 D.φ.1 (Set.mem_insert _ _)
  have hSmallDist := E.surjective_to_field F K g D
  obtain ⟨hStepError, hfin⟩ := reduced_parameter_trans_and_finite D
  have := contDiff_mollify E.closure hs (D.ρ D.φ) hStepError hfin
  obtain ⟨τ, hτ, hTauRho⟩ := exists_surjective_constant_reduction D
  let m := IsLocalRing.maximalIdeal D.O
  let k := m.ResidueField
  have hKer : m ≤ RingHom.ker τ := (IsLocalRing.ker_eq_maximalIdeal τ hτ).ge
  have hunit : m.primeCompl ≤ (IsUnit.submonoid D.κ).comap τ := fun x hx => by
    have hu : IsUnit x := by
      by_contra h
      exact hx ((IsLocalRing.mem_maximalIdeal x).2 h)
    exact (IsUnit.mem_submonoid_iff _).2 (hu.map τ)
  let ℓ := Ideal.ResidueField.lift m τ hKer hunit
  have hℓ : ∀ r, ℓ (algebraMap D.O k r) = τ r := Ideal.ResidueField.lift_algebraMap _ _ _ hunit
  let e : k ≃+* D.κ := RingEquiv.ofBijective ℓ ⟨ℓ.injective, fun y => by
    obtain ⟨r, hr⟩ := hτ y
    exact ⟨algebraMap D.O k r, (hℓ r).trans hr⟩⟩
  let ι : integralClosureAdjoin D.O D.φ.1 →+* D.V :=
    (integralClosureAdjoin D.O D.φ.1).val.toRingHom.codRestrict D.V fun x => mem_valuation_subring_of_is_integral5 D x.2
  let β : integralClosureAdjoin D.O D.φ.1 →+* integralClosureAdjoin D.κ (D.ρ D.φ) :=
    (D.ρ.comp ι).codRestrict (integralClosureAdjoin D.κ (D.ρ D.φ)) fun x => isIntegral_rho_of_isIntegral D (ι x) x.2
  refine formallySmooth_tensor_of_ringHom e β (fun r => Subtype.ext ?_) ⊥ (fun x => ?_) (fun s hs => ?_) (fun y => ?_)
    (fun b hb => ?_)
  · show D.ρ (ι (algebraMap D.O _ r)) =
      ((algebraMap D.κ (integralClosureAdjoin D.κ (D.ρ D.φ)) (ℓ (algebraMap D.O k r)) :
        integralClosureAdjoin D.κ (D.ρ D.φ)) : D.L)
    rw [Subalgebra.coe_algebraMap, hℓ]
    refine hTauRho r _ ?_
    show ((algebraMap D.O (integralClosureAdjoin D.O D.φ.1) r : integralClosureAdjoin D.O D.φ.1) : K) = _
    rw [Subalgebra.coe_algebraMap, IsScalarTower.algebraMap_apply D.O F K]
    rfl
  · obtain ⟨a, ha⟩ := Ideal.algebraMap_residueField_surjective m x
    exact ⟨a, 1, one_mem _, by rw [map_one, mul_one, ha]⟩
  · rw [Submonoid.mem_bot.1 hs, map_one]
    exact one_ne_zero
  · obtain ⟨f, hf, hfy⟩ := (hSmallDist y.1).1 y.2
    refine ⟨⟨f.1, hf⟩, 1, one_mem _, ?_⟩
    rw [map_one, map_one, mul_one]
    exact Subtype.ext hfy.symm
  · have hNonneg6 : D.ρ (ι b) = 0 := by
      have := congrArg Subtype.val hb
      rwa [ZeroMemClass.coe_zero] at this
    have hWitness : D.V.valuation b.1 < 1 := (rho_eq_zero_iff_valuation_lt_one D _).1 hNonneg6
    by_cases hz : b.1 = 0
    · rw [show b = 0 from Subtype.ext hz, TensorProduct.tmul_zero]
    obtain ⟨a, ha⟩ := hVal2 b.1
    have hvb : D.V.valuation b.1 ≠ 0 := by simpa using hz
    have ha0 : a ≠ 0 := fun h => hvb (by rw [ha, h, map_zero, map_zero])
    have haMemV : algebraMap F K a ∈ D.V := by
      rw [← D.V.valuation_le_one_iff, ← ha]; exact hWitness.le
    let a' : D.O := ⟨a, (algebra_map_mem_iff D a).1 haMemV⟩
    have ham : a' ∈ m := by
      change a' ∈ IsLocalRing.maximalIdeal D.O
      rw [← IsLocalRing.ker_eq_maximalIdeal τ hτ, RingHom.mem_ker]
      have h1 := hTauRho a' ⟨_, haMemV⟩ rfl
      rw [(rho_eq_zero_iff_valuation_lt_one D _).2 (by rw [← ha]; exact hWitness)] at h1
      exact (algebraMap D.κ D.L).injective (h1.symm.trans (map_zero _).symm)
    have hV' : algebraMap F K a⁻¹ * b.1 ∈ D.V := by
      rw [← D.V.valuation_le_one_iff, map_mul, ha, ← map_mul D.V.valuation,
        ← map_mul (algebraMap F K), inv_mul_cancel₀ ha0, map_one, map_one]
    let b' : integralClosureAdjoin D.O D.φ.1 := ⟨_, (hClosed4 _).2 ⟨hV', (integralClosureAdjoin F D.φ.1).mul_mem
      (Subalgebra.algebraMap_mem _ a⁻¹) ((hClosed4 b.1).1 b.2).2⟩⟩
    have hbSq : b = a' • b' := Subtype.ext (by
      rw [SetLike.val_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply D.O F K]
      show b.1 = algebraMap F K a * (algebraMap F K a⁻¹ * b.1)
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha0, map_one, one_mul])
    rw [hbSq, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
      (Ideal.algebraMap_residueField_eq_zero).2 ham, TensorProduct.zero_tmul]

theorem smooth_and_finite_closure (E : FieldArithmeticInputs) (hs : AffineDedekindModelSmoothness) (D : Field.FrobeniusPointReduction F K g) :
    Algebra.Smooth D.O (integralClosureAdjoin D.O D.φ.1) ∧
      Module.Finite (Algebra.adjoin D.O {D.φ.1})
        (integralClosure (Algebra.adjoin D.O {D.φ.1}) K) := by
  have hmem : ∀ a, a ∈ D.O ↔ D.w a ≤ 1 := fun a => (D.mem a).1
  have := is_discrete_valuation_ring_of_finite_place2 hmem
  have := is_fraction_ring_of_finite_place hmem
  obtain ⟨-, -, -, hClosed4⟩ := E.regular F K g D
  obtain ⟨hCongr3, -⟩ := hClosed4 D.φ.1 (Set.mem_insert _ _)
  refine ⟨?_, hCongr3⟩
  have : Algebra.FinitePresentation D.O (integralClosureAdjoin D.O D.φ.1) :=
    Algebra.FinitePresentation.of_finiteType.1 (finiteType_closure_of_finite _ hCongr3)
  have : Module.Flat D.O (integralClosureAdjoin D.O D.φ.1) := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
    rintro b ⟨⟨r, hr⟩, h⟩
    have h2 : (r • b : integralClosureAdjoin D.O D.φ.1) = 0 := h
    have h' : algebraMap D.O K r * b.1 = 0 := by
      have := congrArg Subtype.val h2
      rwa [SetLike.val_smul, ZeroMemClass.coe_zero, Algebra.smul_def] at this
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact absurd (Subtype.ext ((algebraMap F K).injective (h0.trans (map_zero _).symm)))
        (nonZeroDivisors.ne_zero hr)
    · exact (Submodule.mem_bot _).2 (Subtype.ext h0)
  refine Algebra.Smooth.of_formallySmooth_fiber fun I _ => ?_
  rcases prime_eq_bot_or_maximalIdeal I with rfl | rfl
  · exact generic2 E hs D
  · exact formally_smooth_special_fiber E hs D

end Main

end SmoothClosuresOfGoodReduction


theorem smooth_finite_parameter_closures : SmoothClosuresOfChartSmoothness := by
  intro E _ _ hs F K _ _ _ _ w O g hO hF hReductionBound
  obtain ⟨V, κ, L, _, _, _, ρ, φ, hV, hρ, hconst, hgen, hφ, hdeg⟩ := hReductionBound
  let D : Field.FrobeniusPointReduction F K g :=
    { w := w, O := O.toSubring, V := V, κ := κ, L := L, ρ := ρ, φ := φ
      mem := fun a => ⟨hO a, hV a⟩, surjective_to_field := hρ, constants := hconst, genus2 := ⟨hF, hgen⟩
      regular := ⟨hφ, hdeg⟩ }
  refine ⟨φ.1, (SmoothClosuresOfGoodReduction.parameter_transcendental_and_finite D).1, ?_⟩
  rintro ψ (rfl | rfl)
  · exact SmoothClosuresOfGoodReduction.smooth_and_finite_closure E hs D
  · exact SmoothClosuresOfGoodReduction.smooth_and_finite_closure E hs (SmoothClosuresOfGoodReduction.swap D)

end ArithmeticCore.SmoothCurveData
