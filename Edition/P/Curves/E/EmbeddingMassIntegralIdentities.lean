/- Reading edition
Shows the mass of the zero function vanishes and almost every complex number is
transcendental over a number field. Integrals over embeddings of regular Laurent
subalgebras then equal the mass of the corresponding quotient.
-/

import P.Curves.S.SectionHeightDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData



section Auxiliary20

open MilnorWood2 NumberField MeasureTheory KaehlerDifferential Polynomial
open LaurentSeries (derivative)
open scoped LaurentSeries ENNReal IntermediateField

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem mass_zero_eq_zero (σ : F →+* ℂ) {m : ℕ} (hm : 0 < m) (t : K) :
    embeddingMass σ m (0 : K) t = 0 := by
  have h : (0 : ℝ) < 2 / m := div_pos two_pos (Nat.cast_pos.mpr hm)
  simp [embeddingMass, ENNReal.zero_rpow_of_pos h]

theorem ae_transcendental_over_numberField [NumberField F] (σ : F →+* ℂ) :
    ∀ᵐ T : ℂ, ∀ p : F[X], p.eval₂ σ T = 0 → p = 0 := by
  letI : Algebra F ℂ := σ.toAlgebra
  haveI : Countable F :=
    Function.Injective.countable (Module.finBasis ℚ F).equivFun.injective
  have hc := Algebraic.countable F ℂ
  refine ae_iff.2 (Set.Countable.measure_zero (hc.mono ?_) _)
  intro T hT
  simp only [Set.mem_ofPred_eq, not_forall] at hT
  obtain ⟨p, hp, hNonzero⟩ := hT
  exact ⟨p, hNonzero, by rw [aeval_def]; exact hp⟩

theorem algebraMap_order_not_neg (c : F) : ¬ (algebraMap F F⸨X⸩ c).order < 0 := by
  by_cases hc : c = 0
  · simp [hc]
  · simp [HahnSeries.algebraMap_apply', HahnSeries.order_single hc]

theorem lintegral_regular_eq_mass [NumberField F] (σ : F →+* ℂ) (m : ℕ) (j : K →ₐ[F] F⸨X⸩)
    (hA : ∀ y, y ∈ regularOff2 j ↔ ∃ f, Field.IsRegularAwayFromCenter j f ∧ j f = y)
    (hfr : ∀ f : K, ∃ c ≠ 0, Field.IsRegularAwayFromCenter j c ∧ Field.IsRegularAwayFromCenter j (c * f)) (φ₀ a₀ b₀ : K)
    (halg : Algebra.IsAlgebraic F⟮φ₀⟯ K) (φ a b : regularOff2 j)
    (hPhiEq3 : j φ₀ = φ) (hae : j a₀ = a) (hbe : j b₀ = b) :
    ∫⁻ T : ℂ, ∑' x : {x : regularOff2 j →+* ℂ //
        x.comp (algebraMap F (regularOff2 j)) = σ ∧ x φ = T},
      ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) = embeddingMass σ m (a₀ / b₀) φ₀ := by
  classical
  have hj : Function.Injective j := j.toRingHom.injective
  have hle : regularOff2 j ≤ j.range := fun y hy => by
    obtain ⟨f, -, rfl⟩ := (hA y).1 hy
    exact ⟨f, rfl⟩
  let r : regularOff2 j →ₐ[F] K :=
    (AlgEquiv.ofInjective j hj).symm.toAlgHom.comp (Subalgebra.inclusion hle)
  have hr : ∀ y : regularOff2 j, j (r y) = y := fun y => by
    rw [← AlgEquiv.ofInjective_apply j hj]
    simp [r]
  have hrj : ∀ (f : K) (hf : j f ∈ regularOff2 j), r ⟨j f, hf⟩ = f := fun f hf => hj (hr _)
  let B : Subalgebra F K := (regularOff2 j).comap j
  have hPreserved2 : ∀ f, Field.IsRegularAwayFromCenter j f → f ∈ B := fun f hf => (hA _).2 ⟨f, hf, rfl⟩
  haveI : IsFractionRing B K := IsFractionRing.of_field B K fun z => by
    obtain ⟨c, hc, hc1, hcBound3⟩ := hfr z
    exact ⟨⟨c * z, hPreserved2 _ hcBound3⟩, ⟨c, hPreserved2 _ hc1⟩, (mul_div_cancel_left₀ z hc).symm⟩
  let ι : B →ₐ[F] regularOff2 j := (j.comp B.val).codRestrict (regularOff2 j) fun f => f.2
  have hIota7 : ∀ f : B, r (ι f) = f := fun f => hrj f.1 f.2
  have hLiftEq17 : φ₀ ∈ B := show j φ₀ ∈ regularOff2 j by rw [hPhiEq3]; exact φ.2
  have hInclusionEq : ι ⟨φ₀, hLiftEq17⟩ = φ := Subtype.ext hPhiEq3
  have hContPair : r φ = φ₀ := by rw [← hInclusionEq, hIota7]
  have hra : r a = a₀ := hj (by rw [hr, hae])
  have computable_bound_principle : r b = b₀ := hj (by rw [hr, hbe])
  have hinj : ∀ x : regularOff2 j →+* ℂ, x.comp (algebraMap F (regularOff2 j)) = σ →
      (∀ p : F[X], p.eval₂ σ (x φ) = 0 → p = 0) →
        Function.Injective (x.comp ι.toRingHom) := by
    intro x hSigmaX hT
    rw [injective_iff_map_eq_zero]
    intro b' hb'
    by_contra hNonzero
    let R := Algebra.adjoin F {φ₀}
    have hRRestrict : R ≤ B := Algebra.adjoin_le (Set.singleton_subset_iff.2 hLiftEq17)
    letI : Algebra R B := (Subalgebra.inclusion hRRestrict).toRingHom.toAlgebra
    obtain ⟨p, hp0, hpb⟩ : IsAlgebraic R (b' : K) :=
      IntermediateField.isAlgebraic_adjoin_iff.1 (halg.isAlgebraic _)
    have hExtensionRel : p.eval₂ (algebraMap R B) b' = 0 := by
      apply Subtype.val_injective
      have h1 := hom_eval₂ p (algebraMap R B) (B.val : B →+* K) b'
      refine h1.trans ?_
      rw [ZeroMemClass.coe_zero, ← hpb, aeval_def]
      rfl
    obtain ⟨i, hi, hmem⟩ :=
      Ideal.exists_coeff_ne_zero_mem_comap_of_root_mem hNonzero (RingHom.mem_ker.2 hb') hp0 hExtensionRel
    have hc : (p.coeff i : K) ∈ Algebra.adjoin F {φ₀} := (p.coeff i).2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hc
    obtain ⟨q, hq⟩ := hc
    replace hq : aeval φ₀ q = (p.coeff i : K) := hq
    have hMapC3 : ι (algebraMap R B (p.coeff i)) = aeval φ q := by
      apply Subtype.ext
      rw [aeval_subalgebra_coe, ← hPhiEq3, aeval_algHom_apply, hq]
      rfl
    have hx0 : q.eval₂ σ (x φ) = 0 := by
      have h2 : x (aeval φ q) = 0 := by
        rw [← hMapC3]; exact RingHom.mem_ker.1 (Ideal.mem_comap.1 hmem)
      rw [aeval_def, hom_eval₂, hSigmaX] at h2
      exact h2
    have hqPos2 := hT q hx0
    apply hi
    apply Subtype.val_injective
    rw [← hq, hqPos2, map_zero]
    rfl
  have hsum : ∀ T : ℂ, (∀ p : F[X], p.eval₂ σ T = 0 → p = 0) →
      ∑' x : {x : regularOff2 j →+* ℂ // x.comp (algebraMap F (regularOff2 j)) = σ ∧ x φ = T},
        ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) =
      ∑' χ : {χ : embeddingsOver K σ // χ.1 φ₀ = T}, ‖χ.1.1 (a₀ / b₀)‖ₑ ^ (2 / m : ℝ) := by
    intro T hT
    let e : {χ : embeddingsOver K σ // χ.1 φ₀ = T} → {x : regularOff2 j →+* ℂ //
        x.comp (algebraMap F (regularOff2 j)) = σ ∧ x φ = T} := fun χ =>
      ⟨χ.1.1.comp r.toRingHom, RingHom.ext fun c => by
          show χ.1.1 (r (algebraMap F (regularOff2 j) c)) = σ c
          rw [r.commutes]
          exact RingHom.congr_fun χ.1.2 c,
        by show χ.1.1 (r φ) = T; rw [hContPair]; exact χ.2⟩
    have he : Function.Bijective e := by
      constructor
      · intro χ₁ χ₂ h
        have h' : χ₁.1.1.comp r.toRingHom = χ₂.1.1.comp r.toRingHom := congrArg Subtype.val h
        have : χ₁.1.1 = χ₂.1.1 :=
          IsLocalization.ringHom_ext (nonZeroDivisors B) <| RingHom.ext fun f => by
            have := RingHom.congr_fun h' (ι f)
            simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, hIota7] at this
            exact this
        exact Subtype.ext (Subtype.ext this)
      · rintro ⟨x, hSigmaX, hxScale⟩
        have hi := hinj x hSigmaX (hxScale ▸ hT)
        let χ : K →+* ℂ := IsFractionRing.lift hi
        have hχ : ∀ f : B, χ (f : K) = x (ι f) := fun f => IsFractionRing.lift_algebraMap hi f
        refine ⟨⟨⟨χ, RingHom.ext fun c => ?_⟩, ?_⟩, Subtype.ext (RingHom.ext fun y => ?_)⟩
        · show χ (algebraMap F K c) = σ c
          exact (hχ (algebraMap F B c)).trans
            ((congrArg x (ι.commutes c)).trans (RingHom.congr_fun hSigmaX c))
        · show χ φ₀ = T
          exact (hχ ⟨φ₀, hLiftEq17⟩).trans ((congrArg x hInclusionEq).trans hxScale)
        · show χ (r y) = x y
          have hy : r y ∈ B := show j (r y) ∈ regularOff2 j by rw [hr]; exact y.2
          have hIotaY : ι ⟨r y, hy⟩ = y := Subtype.ext (hr y)
          exact (hχ ⟨r y, hy⟩).trans (congrArg x hIotaY)
    refine (Equiv.tsum_eq (Equiv.ofBijective e he)
      (fun x : {x : regularOff2 j →+* ℂ // x.comp (algebraMap F (regularOff2 j)) = σ ∧ x φ = T} =>
        ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ))).symm.trans (tsum_congr fun χ => ?_)
    show ‖χ.1.1 (r a) / χ.1.1 (r b)‖ₑ ^ (2 / m : ℝ) = _
    rw [hra, computable_bound_principle, map_div₀]
  unfold embeddingMass
  exact lintegral_congr_ae ((ae_transcendental_over_numberField σ).mono hsum)

end Auxiliary20

theorem mass_identity : IntegralComparisonOfDerivativeBounds := by
  intro hG hMainBound2 hCBound F K _ _ _ _ hF3 j t m hz ht hm σ s
  open MilnorWood2 KaehlerDifferential in
  · haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨hfin, -, hbij⟩ := hG.hExtension12 F K hF3.1
    have halg : ∀ u : K, Transcendental F u →
        Algebra.IsAlgebraic (IntermediateField.adjoin F {u}) K := fun u hu => by
      haveI := hfin u hu
      exact Algebra.IsAlgebraic.of_finite _ _
    have hsep : ∀ u : K, Transcendental F u → IsSeparatingTranscendental F u := fun u hu => by
      haveI := hfin u hu
      exact ⟨hu, inferInstance⟩
    have hgen := ((hG.hArithmeticData2 F K).1 _).2 ⟨hF3, rfl⟩
    obtain ⟨hA, -⟩ := hG.place_properties F K _ j hgen hz
    obtain ⟨y₀, hy₀, hyZeroAux⟩ := hG.closureBound F K _ j hgen hz
    obtain ⟨-, -, hfr⟩ := hG.order_nonpos_and_gap_encard_eq F K _ j hgen hz
    obtain ⟨hjAux, hch⟩ := hCBound F K hF3 j t m hz ht hm
    have hjInjective : Function.Injective j := j.toRingHom.injective
    have hDerivPowNeZero : LaurentSeries.derivative F (j t) ^ m ≠ 0 := pow_ne_zero _ hjAux
    have hbt := hbij t (hsep t ht)
    constructor
    · rintro ⟨φ, a, b, hNonneg6, heq, hint⟩
      obtain ⟨φ₀, -, hPhiEq3⟩ := (hA φ).1 φ.2
      obtain ⟨a₀, -, hae⟩ := (hA a).1 a.2
      obtain ⟨b₀, -, hbe⟩ := (hA b).1 b.2
      obtain ⟨d, hd⟩ := hbt.2 (D F K φ₀)
      replace hd : d • D F K t = D F K φ₀ := hd
      have hDerivative : LaurentSeries.derivative F (j φ₀) = j d * LaurentSeries.derivative F (j t) :=
        (hch φ₀ d).1 hd.symm
      have hb₀ : b₀ ≠ 0 := by
        rintro rfl
        exact hNonneg6 (Subtype.ext (by simp [← hbe]))
      have hs : s = a₀ / b₀ * d ^ m := by
        have h1 : j (b₀ * s) * LaurentSeries.derivative F (j t) ^ m =
            j (a₀ * d ^ m) * LaurentSeries.derivative F (j t) ^ m := by
          calc j (b₀ * s) * LaurentSeries.derivative F (j t) ^ m
              = b.1 * (j s * LaurentSeries.derivative F (j t) ^ m) := by
                rw [map_mul, hbe, mul_assoc]
            _ = a.1 * LaurentSeries.derivative F φ.1 ^ m := heq
            _ = j (a₀ * d ^ m) * LaurentSeries.derivative F (j t) ^ m := by
                rw [← hPhiEq3, hDerivative, map_mul, map_pow, hae, mul_pow, mul_assoc]
        have h2 := hjInjective (mul_right_cancel₀ hDerivPowNeZero h1)
        rw [div_mul_eq_mul_div, eq_div_iff hb₀]
        linear_combination h2
      by_cases hφa : IsAlgebraic F φ₀
      · obtain ⟨c, rfl⟩ := hF3.2 φ₀ hφa
        have hdNonneg : d = 0 := by
          apply hbt.1
          show d • D F K t = (0 : K) • D F K t
          rw [hd, zero_smul]
          exact (D F K).map_algebraMap c
        rw [hs, hdNonneg, zero_pow hm.ne', mul_zero, mass_zero_eq_zero σ hm]
        exact zero_le_one
      · rw [hs, ← hMainBound2 F K hF3 σ m t φ₀ _ d hm ht hd.symm,
          ← lintegral_regular_eq_mass σ m j hA hfr φ₀ a₀ b₀ (halg φ₀ hφa) φ a b hPhiEq3 hae hbe]
        exact hint
    · intro hLeOne2
      have hyTranscendental : Transcendental F y₀ := fun hy => by
        obtain ⟨c, rfl⟩ := hF3.2 y₀ hy
        rw [j.commutes] at hyZeroAux
        exact algebraMap_order_not_neg c hyZeroAux
      obtain ⟨d, hd⟩ := hbt.2 (D F K y₀)
      replace hd : d • D F K t = D F K y₀ := hd
      have hdNonneg : d ≠ 0 := by
        rintro rfl
        have h1 := (hbij y₀ (hsep y₀ hyTranscendental)).1
          (show (1 : K) • D F K y₀ = (0 : K) • D F K y₀ by rw [← hd]; simp)
        exact one_ne_zero h1
      have hdm : d ^ m ≠ 0 := pow_ne_zero _ hdNonneg
      obtain ⟨c, hc, hc1, hcBound3⟩ := hfr (s / d ^ m)
      refine ⟨⟨j y₀, (hA _).2 ⟨y₀, hy₀, rfl⟩⟩, ⟨j (c * (s / d ^ m)), (hA _).2 ⟨_, hcBound3, rfl⟩⟩,
        ⟨j c, (hA _).2 ⟨_, hc1, rfl⟩⟩, ?_, ?_, ?_⟩
      · intro h
        apply hc
        apply hjInjective
        rw [map_zero]
        exact congrArg Subtype.val h
      · show j c * (j s * LaurentSeries.derivative F (j t) ^ m) =
          j (c * (s / d ^ m)) * LaurentSeries.derivative F (j y₀) ^ m
        have e1 : c * (s / d ^ m) * d ^ m = c * s := by rw [mul_assoc, div_mul_cancel₀ s hdm]
        calc j c * (j s * LaurentSeries.derivative F (j t) ^ m)
            = j (c * (s / d ^ m) * d ^ m) * LaurentSeries.derivative F (j t) ^ m := by
              rw [e1, map_mul, mul_assoc]
          _ = j (c * (s / d ^ m)) * LaurentSeries.derivative F (j y₀) ^ m := by
              rw [(hch y₀ d).1 hd.symm, mul_pow, map_mul j (c * (s / d ^ m)) (d ^ m), map_pow,
                mul_assoc]
      · rw [lintegral_regular_eq_mass σ m j hA hfr y₀ (c * (s / d ^ m)) c (halg y₀ hyTranscendental) _ _ _
            rfl rfl rfl,
          mul_div_cancel_left₀ _ hc, hMainBound2 F K hF3 σ m t y₀ _ d hm ht hd.symm,
          div_mul_cancel₀ _ hdm]
        exact hLeOne2

end ArithmeticCore.SmoothCurveData
