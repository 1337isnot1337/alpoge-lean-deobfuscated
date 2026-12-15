/- Reading edition
Shows the integral closure of k[x] is Dedekind and finitely generated, and writes each
element of a place's valuation ring as a quotient of integral elements to identify it as a
localization.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical
open IntermediateField.algebraAdjoinAdjoin

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem integralClosure_isDedekind {x : F} (hx : Transcendental k x)
    [FiniteDimensional (IntermediateField.adjoin k {x}) F] :
    IsDedekindDomain (integralClosure (Algebra.adjoin k {x}) F) := by
  have : CharZero k := IsCurveFunctionField.charZero3 (k := k) (F := F)
  have : IsPrincipalIdealRing (Algebra.adjoin k {x}) :=
    IsPrincipalIdealRing.of_surjective (Polynomial.algEquivOfTranscendental k x hx).toRingHom
      (Polynomial.algEquivOfTranscendental k x hx).surjective
  have : CharZero (IntermediateField.adjoin k {x}) :=
    charZero_of_injective_algebraMap (algebraMap k (IntermediateField.adjoin k {x})).injective
  exact integralClosure.isDedekindDomain (Algebra.adjoin k {x}) (IntermediateField.adjoin k {x}) F

private theorem localization_mem_fraction {A : Subring F} (p : Ideal A) [p.IsPrime]
    {b : F} (hb : b ∈ (LocalSubring.ofPrime A p).toSubring) :
    ∃ g s : A, s ∉ p ∧ b = (g : F) * (s : F)⁻¹ := by
  obtain ⟨z, rfl⟩ := hb
  obtain ⟨⟨g, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
  refine ⟨g, s, s.2, ?_⟩
  simp [IsLocalization.lift_mk', IsUnit.coe_liftRight]


private theorem exists_integral_fraction_at_place (hI : integralClosureIff) (hX : NonconstantFiniteExtension)
    (hM : OrderMul) (hA : upperTailAdd) (hC : orderConstZero) (hR : memRingIffUpperTail) (hV : subValUpperTailOne)
    (P : Place5 k F) {x : F} (hnc : ∀ c : k, x ≠ algebraMap k F c) (hxP : P.OrderAtLeast3 0 x)
    {f : F} (hf : f ∈ P.R) :
    ∃ g ∈ integralClosure (Algebra.adjoin k {x}) F, ∃ h ∈ integralClosure (Algebra.adjoin k {x}) F,
      h ≠ 0 ∧ h⁻¹ ∈ P.R ∧ f = g * h⁻¹ := by
  obtain ⟨hx, hfin⟩ := hX k F x hnc
  have := hfin
  have hIntClosure := integralClosure_isDedekind (k := k) hx
  have hFracRing : IsFractionRing (integralClosure (Algebra.adjoin k {x}) F) F :=
    integralClosure.isFractionRing_of_finite_extension (A := Algebra.adjoin k {x})
      (IntermediateField.adjoin k {x}) F
  have hIntegralMem : ∀ g ∈ integralClosure (Algebra.adjoin k {x}) F, g ∈ P.R := fun g hg =>
    (hR k F P g).2 (((hI k F x g hnc).1 hg) P hxP)
  let closureSubring : Subring F := (integralClosure (Algebra.adjoin k {x}) F).toSubring
  have : IsDedekindDomain closureSubring := hIntClosure
  have : IsFractionRing closureSubring F := hFracRing
  let ψ : closureSubring →+* P.R := (closureSubring.subtype).codRestrict P.R (fun g => hIntegralMem g.1 g.2)
  let p : Ideal closureSubring := (IsLocalRing.maximalIdeal P.R).comap ψ
  have hinv : ∀ g : closureSubring, g ∉ p → (g : F)⁻¹ ∈ P.R := by
    intro g hg
    have hu : IsUnit (ψ g) := by
      by_contra h
      exact hg ((IsLocalRing.mem_maximalIdeal _).2 h)
    obtain ⟨v, hInvMul⟩ := isUnit_iff_exists_inv.mp hu
    have hv' : (g : F) * (v : F) = 1 := congrArg Subtype.val hInvMul
    rw [inv_eq_of_mul_eq_one_right hv']
    exact v.2
  have hpne : p ≠ ⊥ := by
    set y : F := x - algebraMap k F (P.val x) with hy
    have hBounded : y ∈ closureSubring := (hI k F x y hnc).2 fun Q hQ => Q.bounded_sub8 hM hA hQ (Q.ordGe_zero_algebraMap hC _)
    have hy0 : y ≠ 0 := fun h => hnc (P.val x) (sub_eq_zero.mp h)
    have hy1 : 1 ≤ P.order3 y := (P.upperTail_iff_of_ne_zero hy0).1 (P.sub_val_upperTail hV hxP)
    intro hbot
    have hyp : (⟨y, hBounded⟩ : closureSubring) ∉ p := by
      rw [hbot, Ideal.mem_bot]
      exact fun h => hy0 (congrArg Subtype.val h)
    have hyi := hinv _ hyp
    have hInvNeZero : (y⁻¹ : F) ≠ 0 := inv_ne_zero hy0
    have h1 := hM k F P y y⁻¹ hy0 hInvNeZero
    rw [mul_inv_cancel₀ hy0, P.order_one13 hM] at h1
    have h2 : 0 ≤ P.order3 y⁻¹ := (P.upperTail_iff_of_ne_zero hInvNeZero).1 ((hR k F P _).1 hyi)
    omega
  let B := LocalSubring.ofPrime closureSubring p
  have hDVR : IsDiscreteValuationRing B.toSubring :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain closureSubring hpne B.toSubring
  by_cases hDenNe13 : f = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp, by simp [hDenNe13]⟩
  obtain ⟨numerator, h0, hLow9, hfe⟩ := IsFractionRing.div_surjective (A := closureSubring) f
  have hDenomNeZero : (h0 : F) ≠ 0 := fun h => nonZeroDivisors.coe_ne_zero ⟨h0, hLow9⟩ (Subtype.ext h)
  have hFracEq : f = (numerator : F) / (h0 : F) := hfe.symm
  have hNumNeZero : (numerator : F) ≠ 0 := fun h => hDenNe13 (by rw [hFracEq, h, zero_div])
  have hle := LocalSubring.le_ofPrime closureSubring p
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond (⟨numerator, hle numerator.2⟩ : B.toSubring) ⟨h0, hle h0.2⟩
  ·
    have hc' : (numerator : F) * (c : F) = h0 := congrArg Subtype.val hc
    obtain ⟨g', s', hs', hcs⟩ := localization_mem_fraction p c.2
    have hcf : (c : F) = f⁻¹ := by
      rw [hFracEq, inv_div]; field_simp; linear_combination hc'
    have hGNeZero : (g' : F) ≠ 0 := by
      intro h; rw [h, zero_mul, hcf] at hcs; exact inv_ne_zero hDenNe13 hcs
    have hsNe9 : (s' : F) ≠ 0 := fun h => hs' (by
      have : s' = 0 := Subtype.ext h
      rw [this]; exact p.zero_mem)
    have hfg : f = (s' : F) * (g' : F)⁻¹ := by
      rw [← inv_inv f, ← hcf, hcs, mul_inv, inv_inv, mul_comm]
    by_cases hgMemPrime : g' ∈ p
    · exfalso
      apply hs'
      have : ψ s' = ⟨f, hf⟩ * ψ g' := by
        apply Subtype.ext
        change (s' : F) = f * (g' : F)
        rw [hfg]; field_simp
      change ψ s' ∈ IsLocalRing.maximalIdeal P.R
      rw [this]
      exact Ideal.mul_mem_left _ _ hgMemPrime
    · exact ⟨s', s'.2, g', g'.2, hGNeZero, hinv g' hgMemPrime, hfg⟩
  ·
    have hc' : (h0 : F) * (c : F) = numerator := congrArg Subtype.val hc
    obtain ⟨g', s', hs', hcs⟩ := localization_mem_fraction p c.2
    have hcf : (c : F) = f := by
      rw [hFracEq]; field_simp; linear_combination hc'
    have hsNe9 : (s' : F) ≠ 0 := fun h => hs' (by
      have : s' = 0 := Subtype.ext h
      rw [this]; exact p.zero_mem)
    exact ⟨g', g'.2, s', s'.2, hsNe9, hinv s' hs', by rw [← hcf, hcs]⟩

private theorem integralClosure_finite_generators (hX : NonconstantFiniteExtension) {x : F}
    (hnc : ∀ c : k, x ≠ algebraMap k F c) :
    ∃ s : Finset F, (∀ g ∈ s, g ∈ integralClosure (Algebra.adjoin k {x}) F) ∧
      ∀ g ∈ integralClosure (Algebra.adjoin k {x}) F, g ∈ Algebra.adjoin k (insert x (s : Set F)) := by
  obtain ⟨hx, hfin⟩ := hX k F x hnc
  have := hfin
  have : CharZero k := IsCurveFunctionField.charZero3 (k := k) (F := F)
  have : IsPrincipalIdealRing (Algebra.adjoin k {x}) :=
    IsPrincipalIdealRing.of_surjective (Polynomial.algEquivOfTranscendental k x hx).toRingHom
      (Polynomial.algEquivOfTranscendental k x hx).surjective
  have : CharZero (IntermediateField.adjoin k {x}) :=
    charZero_of_injective_algebraMap (algebraMap k (IntermediateField.adjoin k {x})).injective
  have hModFinite : Module.Finite (Algebra.adjoin k {x}) (integralClosure (Algebra.adjoin k {x}) F) :=
    IsIntegralClosure.finite (Algebra.adjoin k {x}) (IntermediateField.adjoin k {x}) F _
  obtain ⟨t, ht⟩ := hModFinite.fg_top
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro g hg
    obtain ⟨g', -, rfl⟩ := Finset.mem_image.mp hg
    exact g'.2
  · intro g hg
    have hmem : (⟨g, hg⟩ : integralClosure (Algebra.adjoin k {x}) F) ∈
        Submodule.span (Algebra.adjoin k {x}) (t : Set _) := by
      rw [ht]; trivial
    refine Submodule.span_induction
      (p := fun (y : integralClosure (Algebra.adjoin k {x}) F) _ => (y : F) ∈ Algebra.adjoin k (insert x ((t.image Subtype.val : Finset F) : Set F)))
      ?_ ?_ ?_ ?_ hmem
    · intro y hy
      apply Algebra.subset_adjoin
      apply Set.mem_insert_of_mem
      simp only [Finset.coe_image]
      exact ⟨y, hy, rfl⟩
    · simp
    · intro y z _ _ hy hz
      simpa using add_mem hy hz
    · intro r y _ hy
      change (r : F) * (y : F) ∈ _
      exact mul_mem (Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) r.2) hy

theorem place_ring_localization : DerivationPoleBoundStep := by
  intro hI hX _ hM hA hC hR hV _ k F _ _ _ _ P a b hab
  obtain ⟨x0, hx0, -⟩ := IsCurveFunctionField.exists_transcendental5 (k := k) (F := F)
  have hNotConst : ∀ c : k, x0 ≠ algebraMap k F c := fun c h => hx0 (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨x, hnc, hxP⟩ : ∃ x : F, (∀ c : k, x ≠ algebraMap k F c) ∧ P.OrderAtLeast3 0 x := by
    rcases P.R.mem_or_inv_mem x0 with h | h
    · exact ⟨x0, hNotConst, (hR k F P x0).1 h⟩
    · refine ⟨x0⁻¹, fun c hc => ?_, (hR k F P _).1 h⟩
      apply hNotConst c⁻¹
      rw [map_inv₀, ← hc, inv_inv]
  obtain ⟨s, hsC, hCs⟩ := integralClosure_finite_generators hX hnc
  set c0 : ℤ := (((insert x s).sup fun y => (-(P.order3 (a y))).toNat : ℕ) : ℤ) with hcDef9
  have hc0 : 0 ≤ c0 := Int.natCast_nonneg _
  have hgen : ∀ y ∈ insert x s, P.OrderAtLeast3 (-c0) (a y) := by
    intro y hy
    by_cases h0 : a y = 0
    · exact Or.inl h0
    · right
      have h1 := Finset.le_sup (f := fun y => (-(P.order3 (a y))).toNat) hy
      have h2 : (-(P.order3 (a y))) ≤ ((-(P.order3 (a y))).toNat : ℤ) := Int.self_le_toNat _
      have h3 : (((-(P.order3 (a y))).toNat : ℕ) : ℤ) ≤ c0 := by rw [hcDef9]; exact_mod_cast h1
      omega
  let T : Subalgebra k F :=
    { carrier := {g | P.OrderAtLeast3 0 g ∧ P.OrderAtLeast3 (-c0) (a g)}
      mul_mem' := by
        rintro g h ⟨hg0, hg1⟩ ⟨hLow9, hHigh5⟩
        refine ⟨by simpa using P.bounded_mul67 hM hg0 hLow9, ?_⟩
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        refine hA k F P _ _ _ ?_ ?_
        · simpa using P.bounded_mul67 hM hg0 hHigh5
        · simpa using P.bounded_mul67 hM hLow9 hg1
      add_mem' := by
        rintro g h ⟨hg0, hg1⟩ ⟨hLow9, hHigh5⟩
        exact ⟨hA k F P _ _ _ hg0 hLow9, by rw [map_add]; exact hA k F P _ _ _ hg1 hHigh5⟩
      algebraMap_mem' := by
        intro c
        refine ⟨P.ordGe_zero_algebraMap hC c, ?_⟩
        show P.OrderAtLeast3 (-c0) (a (algebraMap k F c))
        rw [hab c]
        exact P.bounded_mono232 (by omega) (P.ordGe_zero_algebraMap hC (b c)) }
  have hadj : Algebra.adjoin k (insert x (s : Set F)) ≤ T := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    refine ⟨?_, hgen y (by simpa using hy)⟩
    rcases hy with rfl | hy
    · exact hxP
    · exact (hI k F x y hnc).1 (hsC y hy) P hxP
  have hBoundBelow : ∀ g ∈ integralClosure (Algebra.adjoin k {x}) F, P.OrderAtLeast3 (-c0) (a g) :=
    fun g hg => (hadj (hCs g hg)).2
  refine ⟨c0, fun f hf => ?_⟩
  obtain ⟨g, hg, h, hh, hLow9, hhi, rfl⟩ :=
    exists_integral_fraction_at_place hI hX hM hA hC hR hV P hnc hxP ((hR k F P f).2 hf)
  have hQuotientRule : a (g * h⁻¹) = (a g - g * h⁻¹ * a h) * h⁻¹ := by
    have h1 : a (g * h⁻¹ * h) = a g := by rw [inv_mul_cancel_right₀ hLow9]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    have h2 : h * a (g * h⁻¹) = a g - g * h⁻¹ * a h := by linear_combination h1
    calc a (g * h⁻¹) = h⁻¹ * (h * a (g * h⁻¹)) := by rw [← mul_assoc, inv_mul_cancel₀ hLow9, one_mul]
      _ = (a g - g * h⁻¹ * a h) * h⁻¹ := by rw [h2, mul_comm]
  rw [hQuotientRule]
  have hInvBound : P.OrderAtLeast3 0 h⁻¹ := (hR k F P _).1 hhi
  simpa using P.bounded_mul67 hM (P.bounded_sub8 hM hA (hBoundBelow g hg) (by simpa using P.bounded_mul67 hM hf (hBoundBelow h hh))) hInvBound

end ArithmeticCore.ValuedFunctionFields
