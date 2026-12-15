/- Reading edition
Combines span comparisons under base change with an elementary three-step real inequality
to assemble all scheme-level inputs into the final main inequality.
-/

import P.SurfaceInequalities.S.SchemeLogChartInputs

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme

open Module ValuedFunctionFields IntermediateField NumberField Coordinates4 SmoothCurveData KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace scheme_inputs_assembly

theorem mem_valuation_subring_iff_le_one {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (a : F) :
    a ∈ (w.maximalIdeal.valuation F).valuationSubring ↔ w a ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← FinitePlace.norm_embedding_eq,
    FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]

theorem valuation_subring_ne_top {F : Type} [Field F] [NumberField F]
    (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) :
    (l.valuation F).valuationSubring ≠ ⊤ := by
  intro h
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot l.ne_bot
  have hlt : l.valuation F (algebraMap (𝓞 F) F x) < 1 := (l.valuation_lt_one_iff_mem x).2 hx
  have hXNeZero : algebraMap (𝓞 F) F x ≠ 0 := by
    simpa using hx0
  have hinv : (algebraMap (𝓞 F) F x)⁻¹ ∈ (l.valuation F).valuationSubring := by
    rw [h]; trivial
  rw [Valuation.mem_valuationSubring_iff, map_inv₀] at hinv
  have hpos : 0 < l.valuation F (algebraMap (𝓞 F) F x) := (Valuation.pos_iff _).2 hXNeZero
  exact absurd hlt (not_lt.2 ((inv_le_one₀ hpos).1 hinv))

theorem smul_mem_span_iff_mem_span {k L M : Type} [Field k] [Field L] [Algebra k L] [AddCommGroup M]
    [Module L M] [Module k M] [IsScalarTower k L M] (ω : M)
    (hω : Function.Injective fun φ : L => φ • ω) {ι : Type} (f : ι → L) (φ : L) :
    φ • ω ∈ Submodule.span k (Set.range fun j => f j • ω) ↔
      φ ∈ Submodule.span k (Set.range f) := by
  let Φ : L →ₗ[k] M :=
    { toFun := fun φ => φ • ω
      map_add' := fun a b => add_smul a b ω
      map_smul' := fun a φ => by rw [RingHom.id_apply, smul_assoc] }
  have hr : (Set.range fun j => f j • ω) = Φ '' Set.range f := by
    rw [← Set.range_comp]; rfl
  rw [hr, Submodule.span_image, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, hEq⟩
    rwa [hω hEq] at hy
  · intro h
    exact ⟨φ, h, rfl⟩

theorem span_image_span_eq_span_image {E K₁ K : Type} [Field E] [Field K₁] [Field K] [Algebra E K₁] [Algebra E Qbar]
    [Algebra Qbar K] [Algebra K₁ K] [Algebra E K] [IsScalarTower E K₁ K] [IsScalarTower E Qbar K]
    (T : Set K₁) : Submodule.span Qbar (algebraMap K₁ K '' (Submodule.span E T : Set K₁)) =
      Submodule.span Qbar (algebraMap K₁ K '' T) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    induction hy using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply E Qbar K, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hx
  · exact Submodule.span_mono (Set.image_mono Submodule.subset_span)

theorem absorb_height_error (scaleFactor26 Q M R L heightTerm3 H hmLower2 errorTerm15 ε ε' d G : ℝ) (hEF : 0 ≤ scaleFactor26) (hQ : 1 ≤ Q) (hQLeD4 : Q ≤ d)
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hD : 0 ≤ heightTerm3) (hε' : 0 < ε') (hEpsEq8 : ε' * (|errorTerm15| + 1) = ε)
    (hQHLe : Q * H ≤ errorTerm15 * L + errorTerm15 * heightTerm3 + errorTerm15) :
    scaleFactor26 * Q * (M * ((R + (G + ε') * heightTerm3) / Q + ε' * H) + hmLower2) ≤
      scaleFactor26 * (M * (R + ε * L + (G + ε) * heightTerm3) + (d * |hmLower2| + M * (ε' * |errorTerm15|))) := by
  have hQNeZero : Q ≠ 0 := by positivity
  have h1 : Q * hmLower2 ≤ d * |hmLower2| := (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans
    (mul_le_mul_of_nonneg_right hQLeD4 (abs_nonneg _))
  have h2 : errorTerm15 * L + errorTerm15 * heightTerm3 + errorTerm15 ≤ |errorTerm15| * L + |errorTerm15| * heightTerm3 + |errorTerm15| := by
    have := le_abs_self errorTerm15
    nlinarith [mul_le_mul_of_nonneg_right this hL, mul_le_mul_of_nonneg_right this hD]
  have h3 : ε' * (Q * H) ≤ ε' * (|errorTerm15| * L + |errorTerm15| * heightTerm3 + |errorTerm15|) :=
    mul_le_mul_of_nonneg_left (hQHLe.trans h2) hε'.le
  have h5 : ε * L = ε' * |errorTerm15| * L + ε' * L := by rw [← hEpsEq8]; ring
  have hEpsEq : ε * heightTerm3 = ε' * |errorTerm15| * heightTerm3 + ε' * heightTerm3 := by rw [← hEpsEq8]; ring
  have h4 : ε' * heightTerm3 + ε' * (Q * H) ≤ ε * L + ε * heightTerm3 + ε' * |errorTerm15| := by
    nlinarith [mul_nonneg hε'.le hL]
  have h7 : scaleFactor26 * Q * (M * ((R + (G + ε') * heightTerm3) / Q + ε' * H) + hmLower2) =
      scaleFactor26 * (M * (R + (G + ε') * heightTerm3 + ε' * (Q * H)) + Q * hmLower2) := by
    field_simp
  rw [h7]
  apply mul_le_mul_of_nonneg_left _ hEF
  nlinarith [mul_le_mul_of_nonneg_left h4 hM]

theorem height_estimate_of_inputs : SchemeInputsAssembly := by
  intro hK hConstruction hGrowth hSpanAux hGalois hRRestrict hRepresentation hMAux hPL heightPoly hTower hSP hPartitionAux g d ε hg hε
  obtain ⟨n, errorTerm15, hSPBound⟩ := hSP g hg d
  have hA1 : (0 : ℝ) < |errorTerm15| + 1 := by positivity
  set ε' : ℝ := ε / (|errorTerm15| + 1) with hEpsPrimeDef
  have hε' : 0 < ε' := div_pos hε hA1
  have hEpsEq8 : ε' * (|errorTerm15| + 1) = ε := div_mul_cancel₀ ε (ne_of_gt hA1)
  obtain ⟨m₀, hm₀⟩ := hPartitionAux g d n ε' hg hε'
  refine ⟨max m₀ 2, fun m hm => ?_⟩
  obtain ⟨hmLower2, hmUpper2⟩ := hm₀ m (le_trans (le_max_left _ _) hm)
  have hTwoLeM : 2 ≤ m := le_trans (le_max_right _ _) hm
  refine ⟨d * |hmLower2| + (m : ℝ) ^ 2 / 2 * (ε' * |errorTerm15|), ?_⟩
  intro F E _ _ _ _ _ C C' p S r hd hBound hbase hGood hS N t s γ γ' ht hs hSpan hinf hfin hfinite
  have hSpecF := (hK.curveFieldComparison F C).1
  have hSpecE := (hK.curveFieldComparison E C').1
  obtain ⟨i, hCommutes, hBaseChangeAux2, -⟩ := hK.baseChange7 F E C C' p hbase
  obtain ⟨t₀, ht₀, -⟩ := hSpecF.1
  have ht' : Transcendental E (i t₀) := by
    intro halg
    let _ : Algebra F C'.field := ((algebraMap E C'.field).comp (algebraMap F E)).toAlgebra
    have _ : IsScalarTower F E C'.field := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have h2 : IsAlgebraic F (i t₀) := halg.restrictScalars F
    let algHom : C.field →ₐ[F] C'.field := { i with commutes' := fun a => hCommutes a }
    exact ht₀ ((isAlgebraic_algHom_iff algHom algHom.toRingHom.injective).1 h2)
  obtain ⟨d₀, hSourceSpan, -, -, hSourceSpanAux, -⟩ := hSpanAux F C t₀ ht₀
  obtain ⟨d₁, hTargetSpan, -, hTargetSpanAux, -, hTargetSpanFinal⟩ := hSpanAux E C' (i t₀) ht'
  have hDNeZero : d₀ ≠ 0 := by
    intro h0; rw [h0] at hSourceSpan; simp at hSourceSpan
  obtain ⟨K, _, _, _, _, _, _, _, _, _, _, _, _, _, X, hXSpec, hXField, hadj, hXAdj, hXAux12, hXFinal2⟩ :=
    hTower F E C.field C'.field i t₀ d₀ d₁ hSpecF hSpecE hCommutes hBaseChangeAux2 hSourceSpan hTargetSpan
  have hx0 : X.x ∈ Set.range (algebraMap C.field K) := ⟨t₀, hXAdj.symm⟩
  have hadj1 : IntermediateField.adjoin Qbar (Set.range (algebraMap C'.field K)) = ⊤ := by
    rw [eq_top_iff, ← hadj]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨b, rfl⟩
    exact ⟨i b, hXField b⟩
  have hx1 : X.x ∈ Set.range (algebraMap C'.field K) := ⟨i t₀, by rw [hXField, hXAdj]⟩
  have hCompat : ∀ a : E, algebraMap C'.field K (algebraMap E C'.field a) = algebraMap Qbar K (up a) :=
    fun a => (IsScalarTower.algebraMap_apply E C'.field K a).symm.trans
      (IsScalarTower.algebraMap_apply E Qbar K a)
  obtain ⟨z, G, hGSpec, hGH⟩ := hSPBound F C S hd hBound hGood
  obtain ⟨HasBoundedInverseDegree, hBoundedInv, hDegree, hPLAux2, hEstimate⟩ := hPL F C.field hSpecF K X d₀ hadj hx0 hXAux12 n z G hGSpec

  have hGenus : genus2 Qbar K = g := by
    have hScaleAux26 := hRRestrict F C.field hSpecF K X d₀ hadj hx0 hXAux12 1
    have hsep : IsSeparatingTranscendental F t₀ := by
      have _ := (hK.separable2 F C.field hSpecF.1).1 t₀ ht₀
      exact ⟨ht₀, inferInstance⟩
    have hbij := (hK.separable2 F C.field hSpecF.1).2.2 t₀ hsep
    let Φ : C.field →ₗ[F] Ω[C.field⁄F] :=
      { toFun := fun φ => φ • D F C.field t₀
        map_add' := fun a b => add_smul a b _
        map_smul' := fun a φ => by rw [RingHom.id_apply, smul_assoc] }
    let V : Submodule F C.field := C.forms2.comap Φ
    have hV : {φ | IsRegular3 d₀ 1 φ} = (V : Set C.field) := by
      ext φ; exact (hSourceSpanAux φ).symm
    have hFinrank : finrank F V = C.genus2 := by
      have e := Submodule.equivMapOfInjective Φ hbij.injective V
      rw [e.finrank_eq, Submodule.map_comap_eq_of_surjective hbij.surjective]
      rfl
    have _ : Module.Finite F V := Module.finite_of_finrank_pos (by rw [hFinrank, hBound]; omega)
    let b := Module.finBasis F V
    let e : Fin (finrank F V) → C.field := fun j => (b j : C.field)
    have hli : LinearIndependent F e := b.linearIndependent.map' V.subtype V.ker_subtype
    have hSpan2 : Submodule.span F (Set.range e) = V := by
      have : Set.range e = V.subtype '' Set.range b := by rw [← Set.range_comp]; rfl
      rw [this, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
    have hGalois2 := (hGalois F C.field hSpecF K X d₀ hadj hx0 hXAux12).2.2 _ e hli
    have hR1 := hScaleAux26.1
    rw [Nat.cast_one] at hR1
    rw [← hScaleAux26.2.1, hR1, hV, ← hSpan2, span_image_span_eq_span_image, ← Set.range_comp, finrank_span_eq_card hGalois2,
      Fintype.card_fin, hFinrank, hBound]

  let r' : FinitePlace F →₀ ℕ := Finsupp.onFinset (S.image FinitePlace.mk)
    (fun w => if w.maximalIdeal ∈ S then r w.maximalIdeal else 0) (by
      intro w hw
      by_cases h : w.maximalIdeal ∈ S
      · exact Finset.mem_image.2 ⟨_, h, FinitePlace.mk_maximalIdeal w⟩
      · simp [h] at hw)
  have hr' : ∀ w, r' w = if w.maximalIdeal ∈ S then r w.maximalIdeal else 0 :=
    fun w => Finsupp.onFinset_apply
  have hsum : r'.sum (fun l k => (k : ℝ) * Real.log (Ideal.absNorm l.maximalIdeal.asIdeal)) =
      ∑ l ∈ S, (r l : ℝ) * Real.log (Ideal.absNorm l.asIdeal) := by
    rw [Finsupp.onFinset_sum _ (fun _ => by simp), Finset.sum_image
      (fun a _ b _ h => FinitePlace.mk_eq_iff.1 h)]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp [FinitePlace.maximalIdeal_mk, hl]
  have hPlaceBound : ∀ w : FinitePlace F, 2 * g - 2 ≤ r' w ∨ ∃ ν, ExistsAdaptedRationalGenerators HasBoundedInverseDegree X g w ν ∧ 3 * ν ≤ r' w := by
    intro w
    have mk : ∀ ν, HasBoundedNodalModel C (w.maximalIdeal.valuation F).valuationSubring ν →
        ExistsAdaptedRationalGenerators HasBoundedInverseDegree X g w ν := by
      intro ν hν
      obtain ⟨k, B, θ, ch, hat⟩ := hConstruction F C _ ν d₀ (valuation_subring_ne_top _) hDNeZero hν
      have := hRepresentation F C.field hSpecF K X d₀ hadj hx0 hXAux12 n HasBoundedInverseDegree w _ k ν B θ ch (by omega)
        (mem_valuation_subring_iff_le_one w) hPLAux2 hat
      rwa [hGenus] at this
    by_cases hS' : w.maximalIdeal ∈ S
    · have hr : r' w = r w.maximalIdeal := by rw [hr']; simp [hS']
      rcases hS _ hS' with h | ⟨ν, hν, h3⟩
      · left; rw [hr]; exact h
      · right; exact ⟨ν, mk ν hν, hr ▸ h3⟩
    · right
      refine ⟨0, mk 0 (hGrowth F C _ (valuation_subring_ne_top _) (hGood _ hS')), by omega⟩

  obtain ⟨c, hc0, hc⟩ := heightPoly E C' m t (i t₀) (by omega) ht ht'
  have hRange : ∀ y, HasBoundedInverseDegree.IsDefinedOver F y → y ∈ Set.range (algebraMap C'.field K) := fun y hy => by
    obtain ⟨b, hb⟩ := (hPLAux2 y).1 hy
    exact ⟨i b, (hXField b).trans hb⟩
  have hxt : algebraMap C'.field K (i t₀) = X.x := (hXField t₀).trans hXAdj.symm
  have hSumEq : ∀ a : Fin N → E, ∑ j, up (a j) • algebraMap C'.field K (s j * c) =
      algebraMap C'.field K ((∑ j, a j • s j) * c) := by
    intro a
    rw [Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, Algebra.smul_def (a j) (s j * c),
      map_mul (algebraMap C'.field K) (algebraMap E C'.field (a j)), hCompat, Algebra.smul_def]
  have hClosure : ∀ y : C'.field, algebraMap C'.field K y ∈ Subfield.closure
      (Set.range (algebraMap C.field K) ∪ Set.range fun a : E => algebraMap Qbar K (up a)) := by
    intro y
    have hy : y ∈ (IntermediateField.adjoin E (Set.range i)).toSubfield := by
      rw [hBaseChangeAux2]; trivial
    rw [IntermediateField.adjoin_toSubfield] at hy
    have hle : Subfield.closure (Set.range (algebraMap E C'.field) ∪ Set.range i) ≤
        (Subfield.closure (Set.range (algebraMap C.field K) ∪
          Set.range fun a : E => algebraMap Qbar K (up a))).comap (algebraMap C'.field K) := by
      rw [Subfield.closure_le]
      rintro x (⟨a, rfl⟩ | ⟨b, rfl⟩)
      · exact Subfield.subset_closure (Or.inr ⟨a, (hCompat a).symm⟩)
      · exact Subfield.subset_closure (Or.inl ⟨b, (hXField b).symm⟩)
    exact hle hy
  have hIndep : LinearIndependent E fun j => s j * c :=
    hs.map' (LinearMap.mulRight E c) (LinearMap.ker_eq_bot.2 (mul_left_injective₀ hc0))
  have hGaloisE := (hGalois E C'.field hSpecE K X d₁ hadj1 hx1 hXFinal2).2.2 N _ hIndep
  have hsep : IsSeparatingTranscendental E (i t₀) := by
    have _ := (hK.separable2 E C'.field hSpecE.1).1 (i t₀) ht'
    exact ⟨ht', inferInstance⟩
  have hinj := ((hK.powers E C'.field hSpecE.1 (i t₀) m hsep).1).injective
  have hc1 : ∀ x : C'.field, x • power2 E m (D E C'.field t) =
      (x * c) • power2 E m (D E C'.field (i t₀)) := fun x => (hc x).1
  simp only [hc1] at hSpan
  have hSetEq : {φ | IsRegular3 d₁ m φ} =
      (Submodule.span E (Set.range fun j => s j * c) : Set C'.field) := by
    ext φ
    change IsRegular3 d₁ m φ ↔ _
    rw [← hTargetSpanAux m φ, ← hSpan]
    exact smul_mem_span_iff_mem_span _ hinj _ φ
  have hsspan : Submodule.span Qbar (Set.range fun j => algebraMap C'.field K (s j * c)) =
      X.R m 0 := by
    rw [(hRRestrict E C'.field hSpecE K X d₁ hadj1 hx1 hXFinal2 m).1, hSetEq, span_image_span_eq_span_image, ← Set.range_comp]
    rfl

  have hInfPlaces : ∀ v : InfinitePlace E, (γ v).det ≠ 0 ∧ ∀ i' (σ : Qbar →+* ℂ),
      (∀ a : E, ‖σ (up a)‖ = v a) →
        HasUnitTraceIntegralBound HasBoundedInverseDegree X σ m (∑ j, up (γ v i' j) • algebraMap C'.field K (s j * c)) := by
    intro v
    refine ⟨(hinf v).1, fun i' σ hσ => ?_⟩
    have hPlaceEq : InfinitePlace.mk (σ.comp (algebraMap E Qbar)) = v :=
      InfinitePlace.ext _ _ fun a => by rw [InfinitePlace.apply]; exact hσ a
    have h1 := (hinf v).2 i' _ hPlaceEq
    rw [(hc _).2] at h1
    rw [hSumEq]
    exact hMAux E C'.field hSpecE K X d₁ hadj1 hx1 hXFinal2 F n HasBoundedInverseDegree σ m _ (i t₀) hTwoLeM hxt hRange h1
  have hFinPlaces : ∀ v : FinitePlace E, (γ' v).det ≠ 0 ∧ ∀ i' (v' : AbsoluteValue Qbar ℝ)
      (V : ValuationSubring K), (∀ a : E, v' (up a) = v a) → LiesOverAbsoluteValue V v' →
        IsScaledLogDerivativePower X V m (∑ j, up (γ' v i' j) • algebraMap C'.field K (s j * c)) := by
    intro v
    refine ⟨(hfin v).1, fun i' v' V hv' hV => ?_⟩
    have h1 := (hfin v).2 i'
    rw [hc1] at h1
    obtain ⟨c', hc', u, hu⟩ := hTargetSpanFinal m _ v.1 h1 (V.comap (algebraMap C'.field K)) fun a => by
      rw [ValuationSubring.mem_comap, hCompat, hV (up a), hv' a, FinitePlace.coe_apply]
    refine ⟨algebraMap C'.field K c', hc', algebraMap C'.field K u, ?_⟩
    rw [hSumEq, hu, map_mul, map_pow, map_div₀, hXFinal2]
  have key := hmUpper2 F E K HasBoundedInverseDegree X r' N (fun j => algebraMap C'.field K (s j * c)) γ γ'
    (fun a ha => by
      obtain ⟨b, hb⟩ := ha
      exact ⟨algebraMap F E b, by rw [hXSpec]; exact hb⟩)
    hd hGenus ((hPLAux2 X.x).2 hx0) hPlaceBound (fun j => hEstimate E _ (hClosure _)) hGaloisE hsspan hInfPlaces hFinPlaces
    hfinite
  rw [hsum] at key
  refine key.trans ?_

  have hFinrankMul : (finrank ℚ E : ℝ) = finrank F E * finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F E]; push_cast; ring
  have hdist : ∑ l ∈ S, ((r l : ℝ) + ε) * Real.log (Ideal.absNorm l.asIdeal : ℝ) =
      ∑ l ∈ S, (r l : ℝ) * Real.log (Ideal.absNorm l.asIdeal : ℝ) +
        ε * ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => add_mul _ _ _
  have hD : 0 ≤ Real.log |(discr F : ℝ)| := by
    rcases eq_or_ne (discr F) 0 with h | h
    · simp [h]
    · exact Real.log_nonneg (by exact_mod_cast Int.one_le_abs h)
  simp only [bound] at hGH
  rw [hFinrankMul, hdist]
  exact absorb_height_error _ _ _ _ _ _ _ _ _ _ _ _ _ (Nat.cast_nonneg _) (by exact_mod_cast Module.finrank_pos)
    (by exact_mod_cast hd) (by positivity)
    (Finset.sum_nonneg fun l _ => Real.log_natCast_nonneg _) hD hε' hEpsEq8 (hBoundedInv.trans hGH)

end scheme_inputs_assembly

theorem scheme_inputs_assembly : SchemeInputsAssembly := by
  exact ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme.scheme_inputs_assembly.height_estimate_of_inputs

end ArithmeticCore.BogomolovMiyaokaYauTheory.Scheme
