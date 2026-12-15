/- Reading edition
Transports Laurent series along a complex embedding coefficientwise, proving injectivity
and compatibility with constants, derivatives, order, monic poles and subalgebra
membership, to derive the twisted form coefficient bound.
-/

import P.Curves.B.BoundedDegreeParameterFramework
import P.GeometricBounds.S.ScalarExtensionOfLaurentSubalgebras

noncomputable section
namespace ArithmeticCore.SmoothCurveData.ShiftChainCondition
open MilnorWood2 NumberField IntermediateField
open Genus2 (IsMonicPole SupportedIn)
open Approximation3 (IsGenusGapAlgebra IsPlaneModelPair)
open Approximation3.ScalarExtension2
open LaurentSeries (derivative)
open scoped LaurentSeries

section
variable {E : Type} [Field E]

private def complexLaurentMap (σ : E →+* ℂ) : E⸨X⸩ →+* ℂ⸨X⸩ where
  toFun f := f.map σ
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' f f' := by
    ext n
    exact congrArg (fun x : ℂ⸨X⸩ => x.coeff n) (HahnSeries.map_mul (x := f) (y := f') σ.toNonUnitalRingHom)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private lemma coeff_complex_laurent_map (σ : E →+* ℂ) (f : E⸨X⸩) (n : ℤ) : (complexLaurentMap σ f).coeff n = σ (f.coeff n) := rfl

private lemma mapLaurent_injective (σ : E →+* ℂ) : Function.Injective (complexLaurentMap σ) := by
  intro f f' h
  ext n
  exact σ.injective (by simpa [coeff_complex_laurent_map] using congrArg (fun x : ℂ⸨X⸩ => x.coeff n) h)

private lemma mapLaurent_algebraMap (σ : E →+* ℂ) (e : E) :
    complexLaurentMap σ (algebraMap E E⸨X⸩ e) = algebraMap ℂ ℂ⸨X⸩ (σ e) := by
  rw [LaurentSeries.algebraMap_apply, LaurentSeries.algebraMap_apply]
  ext n
  by_cases h : n = 0 <;> simp [h, HahnSeries.C_apply, coeff_complex_laurent_map]

private lemma algebra_map_laurent_tower {F : Type} [Field F] [Algebra F E] (c : F) :
    algebraMap F E⸨X⸩ c = algebraMap E E⸨X⸩ (algebraMap F E c) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    LaurentSeries.algebraMap_apply]

private lemma mapLaurent_derivative (σ : E →+* ℂ) (f : E⸨X⸩) :
    LaurentSeries.derivative ℂ (complexLaurentMap σ f) = complexLaurentMap σ (LaurentSeries.derivative E f) := by
  ext n
  simp [LaurentSeries.derivative_apply, coeff_complex_laurent_map]

private lemma isMonicPole_mapLaurent (σ : E →+* ℂ) {k : ℕ} {y : E⸨X⸩} (hy : IsMonicPole k y) : IsMonicPole k (complexLaurentMap σ y) :=
  ⟨by simp [coeff_complex_laurent_map, hy.1], fun n hn => by simp [coeff_complex_laurent_map, hy.2 n hn]⟩

private lemma mapLaurent_adjoin_mem (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩) {S : Set E⸨X⸩}
    (hS : ∀ x ∈ S, complexLaurentMap σ x ∈ B) {f : E⸨X⸩} (hf : f ∈ Algebra.adjoin E S) : complexLaurentMap σ f ∈ B := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap e => rw [mapLaurent_algebraMap]; exact B.algebraMap_mem _
  | add x x' _ _ hx hx' => rw [map_add]; exact B.add_mem hx hx'
  | mul x x' _ _ hx hx' => rw [map_mul]; exact B.mul_mem hx hx'

private lemma mapLaurent_mem_of_bounded_presentation (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩)
    (hUnitBall : ∀ f, SupportedIn {a | ‖a‖ ≤ 1} f → f ∈ B)
    (hIntClosed3 : ∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B)
    {R : Subalgebra E E⸨X⸩} {k : ℕ} {y z : E⸨X⸩} (hp : IsPlaneModelPair R {a | ‖σ a‖ ≤ 1} k y z) {f : E⸨X⸩}
    (hf : f ∈ R) : complexLaurentMap σ f ∈ B := by
  obtain ⟨-, -, -, -, hBounded37, hyBound2, hint⟩ := hp
  have hy : complexLaurentMap σ y ∈ B := hUnitBall _ fun n => hBounded37 n
  have hz : complexLaurentMap σ z ∈ B := hUnitBall _ fun n => hyBound2 n
  have hAdjoinY : ∀ x ∈ Algebra.adjoin E {y}, complexLaurentMap σ x ∈ B := fun x hx =>
    mapLaurent_adjoin_mem σ B (fun x' hx' => by rw [Set.mem_singleton_iff.mp hx']; exact hy) hx
  have hAdjoinYZ : ∀ x ∈ Algebra.adjoin E {y, z}, complexLaurentMap σ x ∈ B := fun x hx =>
    mapLaurent_adjoin_mem σ B (by rintro _ (rfl | rfl); exacts [hy, hz]) hx
  obtain ⟨hfi, c, hc, hc0, hcf⟩ := hint f hf
  refine hIntClosed3 _ ?_ ⟨complexLaurentMap σ c, hAdjoinY c hc,
    fun h0 => hc0 (mapLaurent_injective σ (h0.trans (map_zero _).symm)), by rw [← map_mul]; exact hAdjoinYZ _ hcf⟩
  exact IsIntegral.map_of_comp_eq
    (RingHom.codRestrict ((complexLaurentMap σ).comp (Algebra.adjoin E {y}).val.toRingHom) B (fun x => hAdjoinY x.1 x.2))
    (complexLaurentMap σ) (by ext x; rfl) hfi

private lemma mapLaurent_derivative_power_mem {F : Type} [Field F] [Algebra F E] {A : Subalgebra F F⸨X⸩} (σ : E →+* ℂ)
    (B : Subalgebra ℂ ℂ⸨X⸩) (hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B) (ι : A →ₐ[F] E⸨X⸩)
    (hR : ∀ f ∈ Algebra.adjoin E (Set.range ι), complexLaurentMap σ f ∈ B) (Ψ : F⸨X⸩ →+* E⸨X⸩) (J : E⸨X⸩)
    (hΨ : ∀ a : A, Ψ a.1 = ι a)
    (hchain : ∀ f, LaurentSeries.derivative E (Ψ f) = Ψ (LaurentSeries.derivative F f) * J) (m : ℕ) {x : E⸨X⸩}
    (hx : x ∈ Submodule.span (Algebra.adjoin E (Set.range ι))
      (Set.range fun a : Fin m → A => ∏ i, Ψ (LaurentSeries.derivative F (a i).1))) :
    complexLaurentMap σ (x * J ^ m) ∈ B := by
  have hι : ∀ a : A, complexLaurentMap σ (ι a) ∈ B := fun a => hR _ (Algebra.subset_adjoin ⟨a, rfl⟩)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have hPowProd : J ^ m = ∏ _i : Fin m, J := by simp
    rw [hPowProd, ← Finset.prod_mul_distrib, map_prod]
    refine prod_mem fun i _ => ?_
    rw [← hchain, hΨ, ← mapLaurent_derivative]
    exact hderiv _ (hι _)
  | zero => simp
  | add x x' _ _ hx hx' =>
    rw [add_mul, map_add]
    exact B.add_mem hx hx'
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc, map_mul]
    exact B.mul_mem (hR r r.2) hx


private lemma mapLaurent_order (σ : E →+* ℂ) (f : E⸨X⸩) : (complexLaurentMap σ f).order = f.order := by
  by_cases hf : f = 0
  · subst hf; simp
  refine (order_and_leadingCoeff_of_first_nonzero ?_ fun m hm => ?_).1
  · rw [coeff_complex_laurent_map, map_ne_zero]
    rw [← HahnSeries.leadingCoeff_eq]
    exact mt HahnSeries.leadingCoeff_eq_zero.1 hf
  · rw [coeff_complex_laurent_map, HahnSeries.coeff_eq_zero_of_lt_order hm, map_zero]

end

private lemma order_nonpos_of_adjoin_image {F : Type} [Field F] {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    (ρ : F →+* ℂ) (Φ : F⸨X⸩ →+* ℂ⸨X⸩) (hc : ∀ c, Φ (algebraMap F _ c) = algebraMap ℂ _ (ρ c))
    (ho : ∀ a ∈ A, (Φ a).order = a.order) {f : ℂ⸨X⸩} (hf : f ∈ Algebra.adjoin ℂ (Φ '' A)) : f.order ≤ 0 := by
  set V := Submodule.span ℂ ((fun k => Φ (normalizedPoleElement A k)) '' {k | HasPoleOfOrder A k}) with hV
  have h1 : ∀ a ∈ A, Φ a ∈ V := by
    intro a ha
    have := mem_span_normalizedPoleElements hA ha
    clear ha
    induction this using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      exact Submodule.subset_span ⟨k, hk, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact V.add_mem hx hy
    | smul c x _ hx =>
      rw [smul_eq_algebraMap_mul, map_mul, hc, ← smul_eq_algebraMap_mul]
      exact V.smul_mem _ hx
  have h2 : ∀ v ∈ V, f * v ∈ V := by
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      intro v hWitness
      induction hWitness using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, hk, rfl⟩ := hx
        rw [← map_mul]
        exact h1 _ (A.mul_mem ha (normalizedPoleElement_mem A k))
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact V.add_mem hx hy
      | smul c x _ hx =>
        rw [smul_eq_algebraMap_mul, mul_left_comm, ← smul_eq_algebraMap_mul]
        exact V.smul_mem _ hx
    | algebraMap c =>
      intro v hWitness
      rw [← smul_eq_algebraMap_mul]
      exact V.smul_mem _ hWitness
    | add x y _ _ hx hy => intro v hWitness; rw [add_mul]; exact V.add_mem (hx v hWitness) (hy v hWitness)
    | mul x y _ _ hx hy => intro v hWitness; rw [mul_assoc]; exact hx _ (hy v hWitness)
  have h3 : f ∈ V := by simpa using h2 _ (h1 1 A.one_mem)
  by_cases hfNe18 : f = 0
  · simp [hfNe18]
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 h3
  have hlNe : l ≠ 0 := by rintro rfl; exact hfNe18 (by simp)
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.2 hlNe
  have hb : ∀ k ∈ l.support, Φ (normalizedPoleElement A k) ≠ 0 ∧ (Φ (normalizedPoleElement A k)).order = -k := fun k hk => by
    have hm := ne_zero_and_order_of_isMonicPole (normalizedPoleElement_isMonicPole (hl hk))
    exact ⟨(map_ne_zero Φ).2 hm.1, (ho _ (normalizedPoleElement_mem A k)).trans hm.2⟩
  rw [(order_linearCombination_distinct_orders _ l hb (l.support.max'_mem hs) (fun k hk => l.support.le_max' k hk)).1]
  omega

theorem twisted_form_step_proof : TwistedFormStep := by
  intro hG pull convergent clear hClear g m M N hg
  obtain ⟨c, hc1, hc⟩ := hClear (2 * g) m M N (by omega)
  refine ⟨c, hc1, ?_⟩
  intro F K _ _ _ _ hF E _ _ j n periodPoints σ ι μ s τ hτ hData hdisc hMemClosure hModelBound
  have hgen := ((hG.hArithmeticData2 F K).1 _).2 ⟨hF, rfl⟩
  obtain ⟨hA, -⟩ := hG.place_properties F K _ j hgen ⟨τ, hτ⟩
  obtain ⟨-, -, hfr⟩ := hG.order_nonpos_and_gap_encard_eq F K _ j hgen ⟨τ, hτ⟩
  have hWitness : ∀ x, (InfinitePlace.mk σ).1 x = ‖σ x‖ := fun x => InfinitePlace.apply σ x
  obtain ⟨hDiscStep, y, a, e, hyBound, hBounded37, ha, hEBound⟩ := clear F E g n m _ periodPoints (InfinitePlace.mk σ).1 ι μ _ hdisc hMemClosure
  obtain ⟨Ψ, J, y₀, z₀, hΨ, hchain, hSign, hZSpec⟩ := pull F E g _ (InfinitePlace.mk σ).1 ι μ hg hData hDiscStep
  obtain ⟨B, ev, hconv⟩ := exists_convergent_model convergent
  obtain ⟨hUnitBall, hIntClosed3, hB⟩ := id hconv
  have hPlaceSetEq : {x | (InfinitePlace.mk σ).1 x ≤ 1} = {x | ‖σ x‖ ≤ 1} := by
    ext x
    exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (hWitness x))
  rw [hPlaceSetEq] at hZSpec hBounded37
  have hR : ∀ f ∈ Algebra.adjoin E (Set.range ι), complexLaurentMap σ f ∈ B :=
    fun f hf => mapLaurent_mem_of_bounded_presentation σ B hUnitBall hIntClosed3 hZSpec hf
  have hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B := by
    intro f hf
    obtain ⟨f', hf', -⟩ := (hB ⟨f, hf⟩).2.1
    exact hf' ▸ f'.2
  let Φ : F⸨X⸩ →+* ℂ⸨X⸩ := (complexLaurentMap σ).comp Ψ
  let Θ : K →+* ℂ⸨X⸩ := Φ.comp (j : K →+* F⸨X⸩)
  have hΘ : ∀ f, Θ f = complexLaurentMap σ (Ψ (j f)) := fun _ => rfl
  have hPhiAlg : ∀ c, Φ (algebraMap F _ c) = algebraMap ℂ _ (σ.comp (algebraMap F E) c) := by
    intro c
    have := hΨ (algebraMap F _ c)
    rw [AlgHom.commutes, algebra_map_laurent_tower] at this
    change complexLaurentMap σ (Ψ (algebraMap F _ c)) = _
    rw [show Ψ (algebraMap F _ c) = _ from this, mapLaurent_algebraMap]
    rfl
  have hη : Θ s * derivative ℂ (Θ τ) ^ m = complexLaurentMap σ (Ψ (j s * derivative F (j τ) ^ m) * J ^ m) := by
    rw [hΘ, hΘ, mapLaurent_derivative, hchain]
    simp only [map_mul, map_pow, mul_pow, mul_assoc]
  obtain ⟨hAlg, hHNonneg⟩ := hSign m _ hMemClosure.1
  have hTransTau : Transcendental F τ := by
    intro halg
    obtain ⟨b, rfl⟩ := hF.2 τ halg
    have := hData.1 _ ((regularOff2 j).algebraMap_mem b)
    rw [AlgHom.commutes] at hτ
    omega
  have hU : ∀ {k : ℕ} {w : E⸨X⸩}, IsMonicPole k w → SupportedIn {x | ‖σ x‖ ≤ 1} w → IsNormalizedPole k (complexLaurentMap σ w) :=
    fun h1 h2 => ⟨isMonicPole_mapLaurent σ h1, fun n => h2 n⟩
  have key := hc F K hF B ev (σ.comp (algebraMap F E)) Θ (complexLaurentMap σ y₀) (complexLaurentMap σ z₀) s τ hconv
    (RingHom.ext fun b => by
      change Φ (j (algebraMap F K b)) = _
      rw [AlgHom.commutes, hPhiAlg]; rfl)
    (hU hZSpec.2.2.1 hZSpec.2.2.2.2.1) (hU hZSpec.2.2.2.1 hZSpec.2.2.2.2.2.1) ?_ ?_ hTransTau ?_ hModelBound
  · rwa [hη, coeff_complex_laurent_map, hHNonneg] at key
  · intro f hf
    refine order_nonpos_of_adjoin_image hData.1 _ Φ hPhiAlg (fun a ha => ?_) (Algebra.adjoin_le ?_ hf)
    · change (complexLaurentMap σ (Ψ a)).order = _
      rw [mapLaurent_order, hΨ ⟨a, ha⟩, (hDiscStep.2.1 _).1]
    · have h : ∀ w ∈ Algebra.adjoin E (Set.range ι), complexLaurentMap σ w ∈ Algebra.adjoin ℂ (Φ '' regularOff2 j) :=
        fun w hw => mapLaurent_adjoin_mem σ _ (by
          rintro _ ⟨b, rfl⟩
          exact Algebra.subset_adjoin ⟨b.1, b.2, congrArg (complexLaurentMap σ) (hΨ b)⟩) hw
      rintro _ (rfl | rfl)
      exacts [h _ hZSpec.1, h _ hZSpec.2.1]
  · apply le_antisymm
    · have hyz : ∀ w ∈ Algebra.adjoin E {y₀, z₀}, complexLaurentMap σ w ∈ ℂ⟮complexLaurentMap σ y₀, complexLaurentMap σ z₀⟯ :=
        fun w hw => mapLaurent_adjoin_mem σ (ℂ⟮complexLaurentMap σ y₀, complexLaurentMap σ z₀⟯).toSubalgebra (by
          rintro _ (rfl | rfl)
          exacts [subset_adjoin ℂ _ (Or.inl rfl), subset_adjoin ℂ _ (Or.inr rfl)]) hw
      have hoff : ∀ f, j f ∈ regularOff2 j → Θ f ∈ ℂ⟮complexLaurentMap σ y₀, complexLaurentMap σ z₀⟯ := by
        intro f hf
        obtain ⟨-, d, hd, hdMem9, hdfMem2⟩ := hZSpec.2.2.2.2.2.2 (ι ⟨_, hf⟩) (Algebra.subset_adjoin ⟨_, rfl⟩)
        have h1 := hyz _ hdfMem2
        have h2 := hyz d (Algebra.adjoin_mono (by simp) hd)
        have h3 : Θ f = complexLaurentMap σ (d * ι ⟨_, hf⟩) / complexLaurentMap σ d := by
          rw [map_mul, mul_div_cancel_left₀ _ ((map_ne_zero _).2 hdMem9), ← hΨ, hΘ]
        rw [h3]
        exact div_mem h1 h2
      rw [adjoin_le_iff]
      rintro _ ⟨f, rfl⟩
      obtain ⟨d, hdMem9, hd, hdfMem2⟩ := hfr f
      have h3 : Θ f = Θ (d * f) / Θ d := by
        rw [map_mul, mul_div_cancel_left₀ _ ((map_ne_zero _).2 hdMem9)]
      rw [h3]
      exact div_mem (hoff _ ((hA _).2 ⟨_, hdfMem2, rfl⟩)) (hoff _ ((hA _).2 ⟨_, hd, rfl⟩))
    · have h : ∀ w ∈ Algebra.adjoin E (Set.range ι), complexLaurentMap σ w ∈ adjoin ℂ (Set.range Θ) :=
        fun w hw => mapLaurent_adjoin_mem σ (adjoin ℂ (Set.range Θ)).toSubalgebra (by
          rintro _ ⟨b, rfl⟩
          obtain ⟨f, -, hf⟩ := (hA b.1).1 b.2
          exact subset_adjoin ℂ _ ⟨f, by rw [hΘ, hf, hΨ]⟩) hw
      rw [adjoin_le_iff]
      rintro _ (rfl | rfl)
      exacts [h _ hZSpec.1, h _ hZSpec.2.1]
  · rw [hη]
    refine ⟨fun k hk => by rw [coeff_complex_laurent_map, hAlg k hk, map_zero], complexLaurentMap σ y, n, e, fun i => σ (a i),
      hU hyBound hBounded37, fun i => hWitness (a i) ▸ ha i, ?_⟩
    have := mapLaurent_derivative_power_mem σ B hderiv ι hR Ψ J hΨ hchain m (hEBound Ψ hΨ)
    simpa only [map_mul, map_pow, map_prod, map_sub, mapLaurent_algebraMap, mul_assoc] using this

end ArithmeticCore.SmoothCurveData.ShiftChainCondition
