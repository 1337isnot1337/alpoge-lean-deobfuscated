/- Reading edition
Shows integral closures over a generator lie in valuation rings containing it, finds prime
centers of valuations on subalgebras, and combines these into the local reduction of
integral charts.
-/

import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace local_reduction_integral_charts

open Polynomial

theorem mem_of_mem_closure {R K : Type} [CommRing R] [Field K] [Algebra R K] (W : ValuationSubring K)
    (hR : ∀ r, algebraMap R K r ∈ W) {φ : K} (hφ : φ ∈ W) {f : K} (hf : f ∈ integralClosureAdjoin R φ) :
    f ∈ W := by
  have hS' : ∀ s ∈ Algebra.adjoin R {φ}, s ∈ W := by
    intro s hs
    induction hs using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact hφ
    | algebraMap r => exact hR r
    | add x y _ _ hx hy => exact W.add_mem _ _ hx hy
    | mul x y _ _ hx hy => exact W.mul_mem _ _ hx hy
  have hS : ∀ s : Algebra.adjoin R {φ}, (s : K) ∈ W := fun s => hS' s.1 s.2
  have hint : IsIntegral (Algebra.adjoin R {φ}) f := hf
  obtain ⟨p, hp, hpZero⟩ := hint
  let g : Algebra.adjoin R {φ} →+* W :=
    { toFun := fun s => ⟨s, hS s⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hW : IsIntegral W f := by
    refine ⟨p.map g, hp.map g, ?_⟩
    rw [eval₂_map]
    exact hpZero
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hW
  rw [← hy]
  exact y.2

theorem self_mem_closure6 {R K : Type} [CommRing R] [Field K] [Algebra R K] (t : K) : t ∈ integralClosureAdjoin R t := by
  show IsIntegral (Algebra.adjoin R {t}) t
  have : t = algebraMap (Algebra.adjoin R {t}) K ⟨t, Algebra.subset_adjoin rfl⟩ := rfl
  rw [this]
  exact isIntegral_algebraMap

theorem valuation_lt_one_iff_zero_or_inv {K : Type} [Field K] (W : ValuationSubring K) {f : K} (hf : f ≠ 0) :
    W.valuation f < 1 ↔ f⁻¹ ∉ W := by
  rw [← W.valuation_le_one_iff, map_inv₀, not_le]
  have h0 : 0 < W.valuation f := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hf)
  rw [one_lt_inv₀ h0]

theorem valuation_eq_one_of_unit2 {K : Type} [Field K] (W : ValuationSubring K) {f : K} (hf : f ≠ 0)
    (h1 : f ∈ W) (h2 : f⁻¹ ∈ W) : W.valuation f = 1 := by
  refine le_antisymm ((W.valuation_le_one_iff f).mpr h1) ?_
  have h := (W.valuation_le_one_iff _).mpr h2
  rw [map_inv₀] at h
  have h0 : 0 < W.valuation f := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hf)
  exact (inv_le_one₀ h0).mp h

theorem exists_prime_center {R K : Type} [CommRing R] [Field K] [Algebra R K] (A : Subalgebra R K)
    (W : ValuationSubring K) (h : ∀ f ∈ A, f ∈ W) :
    ∃ p : PrimeSpectrum A, ∀ f : A, f ∈ p.asIdeal ↔ W.valuation f.1 < 1 := by
  let g : A →+* W :=
    { toFun := fun f => ⟨f.1, h f.1 f.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨⟨Ideal.comap g (IsLocalRing.maximalIdeal W), inferInstance⟩, fun f => ?_⟩
  exact W.valuation_lt_one_iff (g f)

theorem order_inv3 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] LaurentSeries k)
    {f : K} (hf : f ≠ 0) : (j f⁻¹).order = -(j f).order := by
  have h1 : j f ≠ 0 := (map_ne_zero j).mpr hf
  have h2 : j f⁻¹ ≠ 0 := (map_ne_zero j).mpr (inv_ne_zero hf)
  have h := HahnSeries.order_mul h1 h2
  rw [← map_mul, mul_inv_cancel₀ hf, map_one, HahnSeries.order_one] at h
  omega

end local_reduction_integral_charts

open local_reduction_integral_charts in
theorem local_reduction_integral_charts : LocalReductionOfIntegralCharts := by
  intro hB hPoleHyp hRingHyp hGenHyp hV hCurveHyp hExtHyp hGE F _ _ P w O j hO hj hW
  obtain ⟨V, φ, hfoc, J, hJ, hfin, hunr⟩ := hW
  obtain ⟨hPhiMem, hoff, hOrderStrict⟩ := hfoc
  have hWords := hB.words' F P.C
  have hgen : HasRiemannRochGenus F P.C.field P.C.genus2 := hWords.2.2.1
  have ht : ∃ t, (j t).order = 1 := hj.1
  have hPhiNeZero : (φ : P.C.field) ≠ 0 := by
    intro h; rw [h, map_zero, HahnSeries.order_zero] at hOrderStrict; exact lt_irrefl _ hOrderStrict
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (j φ).order = -(n : ℤ) := ⟨(-(j φ).order).toNat, by omega⟩
  obtain ⟨poleElem, -, hStepSpec4⟩ := hPoleHyp F P.C.field P.C.genus2 j hgen ht φ n hoff hn (by omega)
  obtain ⟨G⟩ := hB.hGlobalMatrixApproximationBound (↥O) P.C.field φ hPhiNeZero
  have hRingSpec := hRingHyp F P.C.field P.C.genus2 w O j hO hgen ht V φ hPhiMem
  obtain ⟨hpr, hPull⟩ := hB.hGlobalInput4 (↥O) P.C.field φ G hPhiNeZero
  have hPrApplied := hpr fun ψ h => (hRingSpec ψ h).2
  have hPullApplied := hPull fun ψ h => (hRingSpec ψ h).1
  obtain ⟨i, hpb, hgi⟩ := hCurveHyp F P.C O φ G poleElem
  obtain ⟨hWordBound, -, hSpanSpec, s, hs⟩ :=
    hGenHyp F P.C.field P.C.genus2 w O j hO hgen ht V φ ⟨hPhiMem, hoff, hOrderStrict⟩
  obtain ⟨hLocSpec, e, he⟩ := hB.hKernelInput F P.C
  have hValSubringEq : ∀ (y : P.C.X) (W : ValuationSubring P.C.field), W.toSubring = localRing2 y →
      W = (e y).1 := fun y W h => ValuationSubring.toSubring_injective (h.trans (he y).1.symm)
  have hSmulEqMul : ∀ (a : O) (f : P.C.field), (a • f : P.C.field) = algebraMap F P.C.field a * f :=
    fun a f => rfl
  have hvc : ∀ (y : P.C.X) (a : F), a ≠ 0 → (e y).1.valuation (algebraMap F P.C.field a) = 1 :=
    fun y a ha => valuation_eq_one_of_unit2 _ ((map_ne_zero _).mpr ha) ((e y).2 a)
      (by rw [← map_inv₀]; exact (e y).2 _)
  have het : Algebra.Etale O (integralClosureAdjoin O (φ : P.C.field) ⧸ J) := by
    have hTorsionBot : Submodule.torsion O (integralClosureAdjoin O (φ : P.C.field) ⧸ J) = ⊥ := by
      rw [eq_bot_iff]
      rintro m ⟨⟨a, ha⟩, hm⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective m
      rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, hJ]
      have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
      have hab : a • b ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]; exact hm
      rw [hJ] at hab
      intro Q hQ
      have h := hab Q hQ
      obtain ⟨y, -, hy⟩ := hQ
      rw [hValSubringEq y Q hy] at h ⊢
      have h2 : ((a • b : integralClosureAdjoin O (φ : P.C.field)) : P.C.field) = algebraMap F P.C.field a * b :=
        rfl
      rw [h2, map_mul, hvc y a (by simpa using ha0), one_mul] at h
      exact h
    have : Module.Flat O (integralClosureAdjoin O (φ : P.C.field) ⧸ J) :=
      Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr hTorsionBot
    have : Module.Free O (integralClosureAdjoin O (φ : P.C.field) ⧸ J) := Module.free_of_flat_of_isLocalRing
    have : Module.FinitePresentation O (integralClosureAdjoin O (φ : P.C.field) ⧸ J) :=
      Module.finitePresentation_of_projective _ _
    exact Algebra.Etale.of_formallyUnramified_of_flat
  have hs0 : ∀ b : integralClosureAdjoin O (φ : P.C.field)⁻¹, b.1 = (φ : P.C.field)⁻¹ → s b = 0 := by
    intro b hb
    have h0 : (j (φ : P.C.field)⁻¹).coeff 0 = 0 := by
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [order_inv3 j hPhiNeZero]
      omega
    apply Subtype.ext
    rw [(hs b).2, hb, h0]
    rfl
  obtain ⟨Z, z, hz, hzt, hzSpec⟩ := hGE O P.C.field φ G J s hPhiNeZero hfin het hs0
  refine ⟨G.X, Z, G.t, i, z, hPullApplied, hPrApplied, hpb, hz, hzt, ?_⟩
  set K := P.C.field with hKDef
  have hx : ∀ f, f ∈ (e P.x.centre2).1 ↔ 0 ≤ (j f).order := fun f =>
    ((hj.2 f).trans (by rw [← (he P.x.centre2).1]; exact Iff.rfl)).symm
  have hAlgebraMapMem : ∀ (y : P.C.X) (r : O), algebraMap O K r ∈ (e y).1 := fun y r => (e y).2 (r : F)
  have hOrderSpec := hB.place_properties F K P.C.genus2 j hgen ht
  have hEqCenter : ∀ y : P.C.X, (∀ f ∈ (e y).1, 0 ≤ (j f).order) → y = P.x.centre2 := by
    intro y hy
    apply e.injective
    apply Subtype.ext
    apply le_antisymm
    · intro f hf; exact (hx f).mpr (hy f hf)
    · intro f hf; exact hOrderSpec.2 (e y).1 (e y).2 hy f ((hx f).mp hf)
  have hPhiMemOffCenter : ∀ y : P.C.X, y ≠ P.x.centre2 → (φ : K) ∈ (e y).1 := by
    intro y hy
    apply hoff (e y).1 (e y).2
    by_contra hc
    exact hy (hEqCenter y fun f hf => not_lt.mp fun h => hc ⟨f, hf, h⟩)
  ext y
  simp only [Set.mem_preimage, Set.mem_insert_iff, Finset.mem_coe]
  rw [hzSpec]
  have hgp := hExtHyp F P.C O φ G i hpb.w hgi y (e y).1 (he y).1
  constructor
  · rintro (⟨p, hpLe2, hyp⟩ | ⟨p, hpMem17, hyp⟩)
    · right
      obtain ⟨hyNonzero2, hpW⟩ := (hgp.1 p).mp hyp
      have hq : ∀ y' ∈ P.Δ, ∃ q : Ideal (integralClosureAdjoin O (φ : K)),
          ∀ f, f ∈ q ↔ (e y').1.valuation f.1 < 1 := by
        intro y' hy'
        obtain ⟨q, hq⟩ := exists_prime_center _ _
          (fun f hf => mem_of_mem_closure _ (hAlgebraMapMem y') (hPhiMemOffCenter y' (fun h => P.off (h ▸ hy'))) hf)
        exact ⟨q.asIdeal, hq⟩
      choose! q hq using hq
      have hinf : P.Δ.inf q ≤ p.asIdeal := by
        refine le_trans ?_ hpLe2
        intro f hf
        rw [Submodule.mem_finsetInf] at hf
        rw [hJ]
        rintro Q ⟨y', hy', hQ⟩
        rw [hValSubringEq y' Q hQ]
        exact (hq y' hy' f).mp (hf y' hy')
      obtain ⟨y', hy', hqp⟩ := (Ideal.IsPrime.inf_le' p.isPrime).mp hinf
      have hne' : y' ≠ P.x.centre2 := fun h => P.off (h ▸ hy')
      have hφ' := hPhiMemOffCenter y' hne'
      have hfd := (hB.hExtension12 F K hLocSpec).1 φ poleElem
      obtain ⟨-, hClosureSpec, hden, -, -⟩ := hB.closure F K φ poleElem hfd
      have hClosureDedekind : IsDedekindDomain (integralClosureAdjoin F (φ : K)).toSubring := hClosureSpec
      have hIsFracRing : IsFractionRing (integralClosureAdjoin F (φ : K)).toSubring K := by
        refine IsFractionRing.of_field _ K fun z => ?_
        obtain ⟨c, hc, hc0, hcz⟩ := hden z
        have hcMemClosure : c ∈ integralClosureAdjoin F (φ : K) := by
          show IsIntegral (Algebra.adjoin F {(φ : K)}) c
          have : c = algebraMap (Algebra.adjoin F {(φ : K)}) K ⟨c, hc⟩ := rfl
          rw [this]
          exact isIntegral_algebraMap
        refine ⟨⟨c * z, hcz⟩, ⟨c, hcMemClosure⟩, ?_⟩
        show z = c * z / c
        exact (mul_div_cancel_left₀ z hc0).symm
      have hClosureProp := (hB.hNormalize4 K (integralClosureAdjoin F (φ : K)).toSubring hClosureDedekind hIsFracRing).2.2
      have hClosureSubset : ((integralClosureAdjoin F (φ : K)).toSubring : Set K) ⊆ (e y).1 :=
        fun f hf => mem_of_mem_closure _ (e y).2 hyNonzero2 hf
      have hClosureSubset4 : ((integralClosureAdjoin F (φ : K)).toSubring : Set K) ⊆ (e y').1 :=
        fun f hf => mem_of_mem_closure _ (e y').2 hφ' hf
      have hle : (e y).1 ≤ (e y').1 := by
        intro f hf
        obtain ⟨t, htA, htVal, htf⟩ := (hClosureProp (e y).1 hClosureSubset).1 f hf
        obtain ⟨a, ha0, hat⟩ := hSpanSpec t htA
        have haNeZero : (a : F) ≠ 0 := by simpa using ha0
        have hnot : ¬ (e y').1.valuation (a • t) < 1 := by
          intro hlt
          have h3 := (hpW _).mp (hqp ((hq y' hy' ⟨_, hat⟩).mpr hlt))
          change (e y).1.valuation (a • t) < 1 at h3
          rw [hSmulEqMul, map_mul, hvc y _ haNeZero, one_mul, htVal] at h3
          exact lt_irrefl _ h3
        rw [hSmulEqMul, map_mul, hvc y' _ haNeZero, one_mul] at hnot
        have htNeZero : t ≠ 0 := by rintro rfl; simp at htVal
        have htMem : t ∈ (e y').1 := hClosureSubset4 htA
        have htValEqOne : (e y').1.valuation t = 1 :=
          le_antisymm (((e y').1.valuation_le_one_iff _).mpr htMem) (not_lt.mp hnot)
        have hf' : f = t⁻¹ * (t * f) := by field_simp
        show f ∈ (e y').1
        rw [← ValuationSubring.valuation_le_one_iff, hf', map_mul, map_inv₀, htValEqOne, inv_one,
          one_mul, ValuationSubring.valuation_le_one_iff]
        exact hClosureSubset4 htf
      have hValuationNeTop : (e y').1 ≠ ⊤ := ((hV F P.C y' (e y').1 (he y').1).2.1).mp (P.closed y' hy')
      have hValRingNeTop : (e y).1 ≠ ⊤ := fun h => hValuationNeTop (top_le_iff.mp (h ▸ hle))
      have hValRingMax := ((hClosureProp (e y).1 hClosureSubset).2 hValRingNeTop).2
      have hValRingEq : (e y).1 = (e y').1 := by
        by_contra hneq
        exact hValuationNeTop (hValRingMax.2 _ (lt_of_le_of_ne hle hneq))
      rw [e.injective (Subtype.ext hValRingEq)]
      exact hy'
    · left
      obtain ⟨hyNonzero2, hpW⟩ := (hgp.2 p).mp hyp
      by_contra hNonzero
      have hb : (φ : K)⁻¹ ∈ integralClosureAdjoin O (φ : K)⁻¹ := self_mem_closure6 _
      have h1 := (hpW ⟨_, hb⟩).mp (hpMem17 (hs0 ⟨_, hb⟩ rfl))
      rw [valuation_lt_one_iff_zero_or_inv _ (inv_ne_zero hPhiNeZero), inv_inv] at h1
      exact h1 (hPhiMemOffCenter y hNonzero)
  · rintro (rfl | hy)
    · right
      have hinv : (φ : K)⁻¹ ∈ (e P.x.centre2).1 := by
        rw [hx, order_inv3 j hPhiNeZero]; omega
      obtain ⟨p, hp⟩ := exists_prime_center _ _ (fun f hf => mem_of_mem_closure _ (hAlgebraMapMem _) hinv hf)
      refine ⟨p, ?_, (hgp.2 p).mpr ⟨hinv, hp⟩⟩
      intro b hb
      rw [hp]
      rw [RingHom.mem_ker] at hb
      have h0 := (hs b).2
      rw [hb] at h0
      by_cases hbZero7 : (b : K) = 0
      · rw [hbZero7, map_zero]; exact zero_lt_one
      rw [valuation_lt_one_iff_zero_or_inv _ hbZero7, hx, order_inv3 j hbZero7, not_le, neg_lt_zero]
      rcases (hs b).1.lt_or_eq with h | h
      · exact h
      · exfalso
        have hjbNeZero : j b ≠ 0 := (map_ne_zero j).mpr hbZero7
        apply hjbNeZero
        rw [← HahnSeries.coeff_order_eq_zero, ← h, ← h0]
        rfl
    · left
      have hNonzero : y ≠ P.x.centre2 := fun h => P.off (h ▸ hy)
      have hyNonzero2 := hPhiMemOffCenter y hNonzero
      obtain ⟨p, hp⟩ := exists_prime_center _ _ (fun f hf => mem_of_mem_closure _ (hAlgebraMapMem y) hyNonzero2 hf)
      refine ⟨p, ?_, (hgp.1 p).mpr ⟨hyNonzero2, hp⟩⟩
      intro f hf
      rw [hp]
      exact (hJ f).mp hf _ ⟨y, hy, (he y).1⟩


end ArithmeticCore.SmoothCurveData
