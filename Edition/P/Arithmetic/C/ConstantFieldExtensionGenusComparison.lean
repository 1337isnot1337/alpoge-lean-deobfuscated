/- Reading edition
Lifts places and divisors along a constant field extension with unique places above each
base place, shows degrees and section spaces are preserved or enlarged, and deduces the
genus cannot decrease.
-/

import P.Arithmetic.F.FrameDerivationAtUniformizer
import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical TensorProduct

namespace ConstantFieldExtension

variable {k F k' F' : Type} [Field k] [Field F] [Field k'] [Field F'] [Algebra k F]
  [Algebra k' F'] [Algebra F F']

private noncomputable def placeAbove2
    (h : ∀ P : Place5 k F, ∃! P' : Place5 k' F', P'.R.comap (algebraMap F F') = P.R)
    (P : Place5 k F) : Place5 k' F' :=
  (h P).exists.choose

variable (h : ∀ P : Place5 k F, ∃! P' : Place5 k' F', P'.R.comap (algebraMap F F') = P.R)

private theorem liftPlace_comap (P : Place5 k F) :
    (placeAbove2 h P).R.comap (algebraMap F F') = P.R :=
  (h P).exists.choose_spec

private theorem eq_liftPlace_of_comap {P : Place5 k F} {P' : Place5 k' F'}
    (hP : P'.R.comap (algebraMap F F') = P.R) : P' = placeAbove2 h P :=
  (h P).unique hP (liftPlace_comap h P)

private theorem liftPlace_injective [IsCurveFunctionField k F] : Function.Injective (placeAbove2 h) := by
  intro P Q hPQ
  apply Place5.ext_of_valuation_subring_eq
  rw [← liftPlace_comap h P, ← liftPlace_comap h Q, hPQ]

private noncomputable def liftDivisor (E : Divisor2 k F) : Divisor2 k' F' :=
  E.mapDomain (placeAbove2 h)

private theorem liftDivisor_apply_liftPlace [IsCurveFunctionField k F] (E : Divisor2 k F) (P : Place5 k F) :
    liftDivisor h E (placeAbove2 h P) = E P :=
  Finsupp.mapDomain_apply_of_injective (liftPlace_injective h) E P

private theorem liftDivisor_apply_of_not_over (E : Divisor2 k F) {P' : Place5 k' F'}
    (hP' : ∀ P : Place5 k F, P'.R.comap (algebraMap F F') ≠ P.R) : liftDivisor h E P' = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨P, rfl⟩
  exact hP' P (liftPlace_comap h P)

private theorem eq_liftDivisor_of_coeffs [IsCurveFunctionField k F] (E : Divisor2 k F) (E' : Divisor2 k' F')
    (h1 : ∀ (P : Place5 k F) (P' : Place5 k' F'), P'.R.comap (algebraMap F F') = P.R → E' P' = E P)
    (h2 : ∀ P' : Place5 k' F', (∀ P : Place5 k F, P'.R.comap (algebraMap F F') ≠ P.R) →
      E' P' = 0) :
    E' = liftDivisor h E := by
  ext P'
  by_cases hex : ∃ P : Place5 k F, P'.R.comap (algebraMap F F') = P.R
  · obtain ⟨P, hP⟩ := hex
    rw [h1 P P' hP, eq_liftPlace_of_comap h hP, liftDivisor_apply_liftPlace]
  · simp only [not_exists] at hex
    rw [h2 P' hex, liftDivisor_apply_of_not_over h E hex]

private theorem degree_liftDivisor (E : Divisor2 k F) : (liftDivisor h E).indexWeight = E.indexWeight := by
  unfold liftDivisor Divisor2.indexWeight
  exact Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)

private theorem liftDivisor_add_single (E : Divisor2 k F) (P : Place5 k F) (n : ℤ) :
    liftDivisor h (E + Finsupp.single P n) = liftDivisor h E + Finsupp.single (placeAbove2 h P) n := by
  unfold liftDivisor
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]

private theorem degree_single8 (P : Place5 k F) (n : ℤ) :
    Divisor2.indexWeight (Finsupp.single P n : Divisor2 k F) = n := by
  unfold Divisor2.indexWeight
  exact Finsupp.sum_single_index rfl

private theorem degree_nonneg5 {D : Divisor2 k F} (hD : 0 ≤ D) : 0 ≤ D.indexWeight :=
  Finsupp.sum_nonneg fun P _ => hD P

variable [Algebra k k'] [Algebra k F'] [IsScalarTower k k' F'] [IsScalarTower k F F']
  [IsCurveFunctionField k F] [IsCurveFunctionField k' F']

private theorem ord_algebraMap_of_comap_eq (hPl : placesBaseExtension) (hR : memRingIffUpperTail) (hc : isBaseExtension k F k' F')
    {P : Place5 k F} {P' : Place5 k' F'} (hP : P'.R.comap (algebraMap F F') = P.R) (f : F) :
    P'.order3 (algebraMap F F' f) = P.order3 f := by
  rcases (hPl k F k' F' ‹_› ‹_› hc).1 P' with ⟨Q, hQ, hValEq⟩ | hreg
  · have hQP : Q = P := Place5.ext_of_valuation_subring_eq (hQ.symm.trans hP)
    subst hQP
    exact hValEq f
  · exfalso
    apply P.ne_top
    rw [eq_top_iff]
    intro a _
    rw [← hP, ValuationSubring.mem_comap]
    exact (hR k' F' P' _).2 (hreg a)

private theorem lift_orderAtLeast_iff (hPl : placesBaseExtension) (hR : memRingIffUpperTail) (hc : isBaseExtension k F k' F')
    {P : Place5 k F} {P' : Place5 k' F'} (hP : P'.R.comap (algebraMap F F') = P.R) (n : ℤ)
    (f : F) : P'.OrderAtLeast3 n (algebraMap F F' f) ↔ P.OrderAtLeast3 n f := by
  unfold Place5.OrderAtLeast3
  rw [ord_algebraMap_of_comap_eq hPl hR hc hP f, map_eq_zero_iff _ (algebraMap F F').injective]

private theorem orderNonneg_of_not_over (hPl : placesBaseExtension) (hc : isBaseExtension k F k' F')
    {P' : Place5 k' F'} (hP' : ∀ P : Place5 k F, P'.R.comap (algebraMap F F') ≠ P.R) (f : F) :
    P'.OrderAtLeast3 0 (algebraMap F F' f) := by
  rcases (hPl k F k' F' ‹_› ‹_› hc).1 P' with ⟨Q, hQ, _⟩ | hreg
  · exact absurd hQ (hP' Q)
  · exact hreg f

private theorem algebraMap_mem_sections_iff (hPl : placesBaseExtension) (hR : memRingIffUpperTail) (hc : isBaseExtension k F k' F')
    (hI : memRRSpaceIff) (E : Divisor2 k F) (f : F) :
    algebraMap F F' f ∈ riemannRochSpace2 k' (liftDivisor h E) ↔ f ∈ riemannRochSpace2 k E := by
  rw [hI k' F', hI k F]
  constructor
  · intro hf P
    have hP := hf (placeAbove2 h P)
    rwa [liftDivisor_apply_liftPlace, lift_orderAtLeast_iff hPl hR hc (liftPlace_comap h P)] at hP
  · intro hf P'
    by_cases hex : ∃ P : Place5 k F, P'.R.comap (algebraMap F F') = P.R
    · obtain ⟨P, hP⟩ := hex
      rw [eq_liftPlace_of_comap h hP, liftDivisor_apply_liftPlace,
        lift_orderAtLeast_iff hPl hR hc (liftPlace_comap h P)]
      exact hf P
    · simp only [not_exists] at hex
      rw [liftDivisor_apply_of_not_over h E hex, neg_zero]
      exact orderNonneg_of_not_over hPl hc hex f


private theorem finrank_sections_le_lift (hPl : placesBaseExtension) (hR : memRingIffUpperTail) (hc : isBaseExtension k F k' F')
    (hI : memRRSpaceIff) (hRRFinite : rrSpaceFiniteDim) (E : Divisor2 k F) :
    Module.finrank k (riemannRochSpace2 k E) ≤ Module.finrank k' (riemannRochSpace2 k' (liftDivisor h E)) := by
  have := hRRFinite k F E
  have := hRRFinite k' F' (liftDivisor h E)
  let φ : k' ⊗[k] F →ₐ[k'] F' :=
    Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId k' F') (IsScalarTower.toAlgHom k F F')
  have hφ : Function.Injective φ := by
    have heq : ∀ x, φ x = Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k k' F')
        (IsScalarTower.toAlgHom k F F') x := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul a b => simp [φ]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    intro x y hxy
    apply hc.2
    rw [← heq, ← heq, hxy]
  let ψ : k' ⊗[k] riemannRochSpace2 k E →ₗ[k'] F' := φ.toLinearMap ∘ₗ (riemannRochSpace2 k E).subtype.baseChange k'
  have hψ : Function.Injective ψ := by
    apply hφ.comp
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have hrange : ∀ x, ψ x ∈ riemannRochSpace2 k' (liftDivisor h E) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      have hb : algebraMap F F' b ∈ riemannRochSpace2 k' (liftDivisor h E) :=
        (algebraMap_mem_sections_iff h hPl hR hc hI E b).2 b.2
      have hab := (riemannRochSpace2 k' (liftDivisor h E)).smul_mem a hb
      simpa [ψ, φ, Algebra.smul_def] using hab
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := LinearMap.codRestrict (riemannRochSpace2 k' (liftDivisor h E)) ψ hrange)
    (fun x y hxy => hψ (congrArg Subtype.val hxy))
  rwa [Module.finrank_baseChange] at hle

private theorem finrank_increment_le_lift (hPl : placesBaseExtension) (hR : memRingIffUpperTail)
    (hc : isBaseExtension k F k' F') (hI : memRRSpaceIff) (hRRFinite : rrSpaceFiniteDim) (hS : SectionsGrowthBound) (E : Divisor2 k F)
    (P : Place5 k F) :
    (Module.finrank k (riemannRochSpace2 k (E + Finsupp.single P 1)) : ℤ) - Module.finrank k (riemannRochSpace2 k E) ≤
      (Module.finrank k' (riemannRochSpace2 k' (liftDivisor h (E + Finsupp.single P 1))) : ℤ) -
        Module.finrank k' (riemannRochSpace2 k' (liftDivisor h E)) := by
  have := hRRFinite k F (E + Finsupp.single P 1)
  have := hRRFinite k' F' (liftDivisor h (E + Finsupp.single P 1))
  have hle : E ≤ E + Finsupp.single P 1 :=
    le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one)
  have hle' : liftDivisor h E ≤ liftDivisor h (E + Finsupp.single P 1) := by
    rw [liftDivisor_add_single]
    exact le_add_of_nonneg_right (Finsupp.single_nonneg.2 zero_le_one)
  have hSInst := hS k F E _ hle
  rw [add_sub_cancel_left, degree_single8] at hSInst
  have hFinrankLe := Submodule.finrank_mono (riemann_roch_space_mono hI hle')
  by_cases hlt : riemannRochSpace2 k E < riemannRochSpace2 k (E + Finsupp.single P 1)
  · obtain ⟨f, hf, hfE⟩ := SetLike.exists_of_lt hlt
    have hlt' : riemannRochSpace2 k' (liftDivisor h E) < riemannRochSpace2 k' (liftDivisor h (E + Finsupp.single P 1)) :=
      SetLike.lt_iff_le_and_exists.2 ⟨riemann_roch_space_mono hI hle', algebraMap F F' f,
        (algebraMap_mem_sections_iff h hPl hR hc hI _ f).2 hf,
        fun hf' => hfE ((algebraMap_mem_sections_iff h hPl hR hc hI _ f).1 hf')⟩
    have := Submodule.finrank_lt_finrank_of_lt hlt'
    omega
  · have heq : riemannRochSpace2 k E = riemannRochSpace2 k (E + Finsupp.single P 1) :=
      eq_of_le_of_not_lt (riemann_roch_space_mono hI hle) hlt
    rw [← heq]
    omega

private theorem genus_le_of_constantExtension (hPl : placesBaseExtension) (hR : memRingIffUpperTail) (hc : isBaseExtension k F k' F')
    (hD : derivationsExtendBase) (hK : canonicalOrderUniformizer) (hO : derivationUnique) (hM : OrderMul) (hC : orderConstZero)
    (hP : existsUniformizer)
    (hE : ExistsDerivationOfNonconstant) (hX : derivationLaurentCoeffs) (hGenusInput : canonicalDegree) :
    genus2 k F ≤ genus2 k' F' := by
  have h := (hPl k F k' F' ‹_› ‹_› hc).2
  obtain ⟨x, hxt, -⟩ := (‹IsCurveFunctionField k F›).exists_transcendental5
  have hxc : ∀ c : k, x ≠ algebraMap k F c := fun c hx =>
    hxt (by rw [hx]; exact isAlgebraic_algebraMap c)
  obtain ⟨D, hDx⟩ := hE k F x hxc
  obtain ⟨D', hD'⟩ := (hD k F k' F' ‹_› ‹_› hc).1 D
  let Φ : Frame k F := ⟨x, D, hDx⟩
  let Φ' : Frame k' F' := ⟨algebraMap F F' x, D', by rw [hD', hDx, map_one]⟩
  have hK1 : ∀ P : Place5 k F, Φ'.K (placeAbove2 h P) = Φ.K P := by
    intro P
    obtain ⟨z, hz⟩ := hP k F P
    have hz' : (placeAbove2 h P).order3 (algebraMap F F' z) = 1 := by
      rw [ord_algebraMap_of_comap_eq hPl hR hc (liftPlace_comap h P)]
      exact hz
    rw [hK k' F' Φ' _ _ hz', hK k F Φ P z hz]
    change -((placeAbove2 h P).order3 (D' (algebraMap F F' z))) = -(P.order3 (D z))
    rw [hD', ord_algebraMap_of_comap_eq hPl hR hc (liftPlace_comap h P)]
  have hK2 : ∀ P' : Place5 k' F', (∀ P : Place5 k F, P'.R.comap (algebraMap F F') ≠ P.R) →
      0 ≤ Φ'.K P' := by
    intro P' hP'
    obtain ⟨t, ht⟩ := hP k' F' P'
    have htc : ∀ c : k', t ≠ algebraMap k' F' c := by
      intro c htc
      by_cases hc0 : c = 0
      · rw [htc, hc0, map_zero, Place5.valuation_order_zero] at ht
        exact absurd ht (by norm_num)
      · rw [htc, hC k' F' P' c hc0] at ht
        exact absurd ht (by norm_num)
    obtain ⟨derivT, hDt⟩ := hE k' F' t htc
    have hx1 : D' t * derivT (algebraMap F F' x) = 1 := by
      have h1 := congrArg (fun δ : Derivation k' F' F' => δ (algebraMap F F' x))
        (hO k' F' derivT D' t hDt)
      simp only [Derivation.smul_apply, smul_eq_mul] at h1
      rw [← h1]
      exact Φ'.hD
    have hreg : derivT (algebraMap F F' x) ∈ P'.R := by
      have hX' := (hX k' F' P' t (derivT.restrictScalars ℤ) 0 ht (by intro c; simp)).1
      have hXSpec := hX'.2 (by simp [hDt])
      exact hXSpec _ ((hR k' F' P' _).2 (orderNonneg_of_not_over hPl hc hP' x))
    have hDtXNe : derivT (algebraMap F F' x) ≠ 0 := right_ne_zero_of_mul_eq_one hx1
    have hValEq := hM k' F' P' _ _ (left_ne_zero_of_mul_eq_one hx1) hDtXNe
    rw [hx1, Place5.order_one13 P' hM] at hValEq
    rcases (hR k' F' P' _).1 hreg with h0 | h0
    · exact absurd h0 hDtXNe
    rw [hK k' F' Φ' P' t ht]
    change 0 ≤ -P'.order3 (D' t)
    omega
  have hdiff : 0 ≤ Φ'.K - liftDivisor h Φ.K := by
    intro P'
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply, sub_nonneg]
    by_cases hex : ∃ P : Place5 k F, P'.R.comap (algebraMap F F') = P.R
    · obtain ⟨P, hP⟩ := hex
      rw [eq_liftPlace_of_comap h hP, liftDivisor_apply_liftPlace, hK1]
    · simp only [not_exists] at hex
      rw [liftDivisor_apply_of_not_over h _ hex]
      exact hK2 P' hex
  have hDiffEq := degree_nonneg5 hdiff
  rw [Divisor2.degree_sub, degree_liftDivisor, hGenusInput k F Φ, hGenusInput k' F' Φ'] at hDiffEq
  omega

end ConstantFieldExtension

open ConstantFieldExtension in
theorem genus_mono_constant_extension : derivationsExtendBase → canonicalOrderUniformizer → derivationUnique → memRingIffUpperTail → OrderMul → upperTailAdd → orderConstZero → existsUniformizer → subValUpperTailOne → infinitePlaces2 → DifferentialFiniteSupport → laurentLeadingCoeff → derivationLaurentCoeffs → laurentEmbedding → CanonicalEmbeddingStep := by
  intro hD hK hO hR hM _ hC hP _ hFieldInput _ _ hX _ hPl hI hRRFinite _ hGenusInput hRiemannRoch hS hE k F k' F'
    _ _ _ _ _ _ _ _ _ _ _ hF hF' hc E E' h1 h2
  have h := (hPl k F k' F' hF hF' hc).2
  rw [eq_liftDivisor_of_coeffs h E E' h1 h2]
  have hg := genus_le_of_constantExtension hPl hR hc hD hK hO hM hC hP hE hX hGenusInput
  have : Nonempty (Place5 k F) := (hFieldInput k F).nonempty
  obtain ⟨P₀⟩ := this
  have hFinrankGrowth : ∀ n : ℕ,
      (Module.finrank k' (riemannRochSpace2 k' (liftDivisor h E)) : ℤ) - Module.finrank k (riemannRochSpace2 k E) ≤
        (Module.finrank k' (riemannRochSpace2 k' (liftDivisor h (E + Finsupp.single P₀ (n : ℤ)))) : ℤ) -
          Module.finrank k (riemannRochSpace2 k (E + Finsupp.single P₀ (n : ℤ))) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, Finsupp.single_zero, add_zero]
    | succ n ih =>
      have hsplit : E + Finsupp.single P₀ ((n + 1 : ℕ) : ℤ) =
          (E + Finsupp.single P₀ (n : ℤ)) + Finsupp.single P₀ 1 := by
        rw [add_assoc, ← Finsupp.single_add]
        push_cast
        rfl
      have hSInst := finrank_increment_le_lift h hPl hR hc hI hRRFinite hS
        (E + Finsupp.single P₀ (n : ℤ)) P₀
      rw [hsplit]
      omega
  set n : ℕ := 2 * genus2 k F + 2 * genus2 k' F' + E.indexWeight.natAbs with hn
  set B := E + Finsupp.single P₀ (n : ℤ) with hB
  have hDegB : B.indexWeight = E.indexWeight + n := by rw [hB, Divisor2.degree_add3, degree_single8]
  have hDegLarge : 2 * (genus2 k F : ℤ) - 2 < B.indexWeight := by omega
  have hDegLiftLarge : 2 * (genus2 k' F' : ℤ) - 2 < (liftDivisor h B).indexWeight := by
    rw [degree_liftDivisor]
    omega
  have hB1 := hRiemannRoch k F B hDegLarge
  have hRRLift := hRiemannRoch k' F' (liftDivisor h B) hDegLiftLarge
  rw [degree_liftDivisor] at hRRLift
  have hLiftE := finrank_sections_le_lift h hPl hR hc hI hRRFinite E
  have hStepN := hFinrankGrowth n
  rw [← hB] at hStepN
  omega

end ArithmeticCore.ValuedFunctionFields
