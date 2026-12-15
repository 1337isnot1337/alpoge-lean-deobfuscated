/- Reading edition
Shows the local finite log norm of a model scales by ramification index times inertia
degree under base change along compatible field extensions, via suprema over valuation
subrings and compositum embeddings.
-/

module
public import P.AbelianHeights.P.PlaceOrdersInComposita

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open NumberField IsDedekindDomain Module ArithmeticCore.AbelianHeights2.PlaceOrderCompositum

section InfiniteDepthScaling

private def erealScaleOrderIso (r : ℝ) (hr : 0 < r) : EReal ≃o EReal where
  toFun x := (r : EReal) * x
  invFun x := ((r⁻¹ : ℝ) : EReal) * x
  left_inv x := by
    simp only [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hr.ne', EReal.coe_one, one_mul]
  right_inv x := by
    simp only [← mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hr.ne', EReal.coe_one, one_mul]
  map_rel_iff' {x y} := by
    show (r : EReal) * x ≤ r * y ↔ x ≤ y
    constructor
    · intro h
      have h' := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_nonneg.mpr hr.le))
      simpa only [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hr.ne', EReal.coe_one, one_mul]
        using h'
    · exact fun h => mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hr.le)

private lemma erealScaleOrderIso_apply (r : ℝ) (hr : 0 < r) (x : EReal) :
    erealScaleOrderIso r hr x = (r : EReal) * x := rfl

end InfiniteDepthScaling

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private lemma absNorm_eq_pow_inertiaDeg2 (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L))
    (h : w'.asIdeal.under (𝓞 K) = w.asIdeal) :
    Ideal.absNorm w'.asIdeal = Ideal.absNorm w.asIdeal ^ w'.asIdeal.inertiaDeg (𝓞 K) := by
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨h.symm⟩
  exact (Ideal.absNorm_pow_inertiaDeg w.asIdeal w'.asIdeal).symm

private lemma normalizedLogAbs_tower_scale {L'' : Type} [Field L''] [NumberField L''] [Algebra L L'']
    [Algebra K L''] [IsScalarTower K L L''] (w : HeightOneSpectrum (𝓞 K))
    (w' : HeightOneSpectrum (𝓞 L)) (h : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    (w'' : HeightOneSpectrum (𝓞 L'')) (c : L'') :
    normalizedLogAbs2 w' w'' c = ((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) :
      ℝ) * normalizedLogAbs2 w w'' c := by
  have hf : 0 < w'.asIdeal.inertiaDeg (𝓞 K) := Ideal.inertiaDeg_pos w'.asIdeal (𝓞 K)
  have hN : (Ideal.absNorm w'.asIdeal : L) =
      algebraMap K L (Ideal.absNorm w.asIdeal : K) ^ w'.asIdeal.inertiaDeg (𝓞 K) := by
    rw [absNorm_eq_pow_inertiaDeg2 w w' h, map_natCast, Nat.cast_pow]
  have h₁ : placeOrder2 w' (Ideal.absNorm w'.asIdeal : L) =
      w'.asIdeal.inertiaDeg (𝓞 K) * ((w'.asIdeal.ramificationIdx (𝓞 K) : ℤ) *
        placeOrder2 w (Ideal.absNorm w.asIdeal : K)) := by
    rw [hN, placeOrder_pow, placeOrder_algebraMap w w' h]
  have h₂ : placeOrder2 w'' (algebraMap L L'' (Ideal.absNorm w'.asIdeal : L)) =
      w'.asIdeal.inertiaDeg (𝓞 K) * placeOrder2 w'' (algebraMap K L'' (Ideal.absNorm w.asIdeal : K)) := by
    rw [hN, map_pow, placeOrder_pow, ← IsScalarTower.algebraMap_apply]
  have h₃ : Real.log (Ideal.absNorm w'.asIdeal) =
      w'.asIdeal.inertiaDeg (𝓞 K) * Real.log (Ideal.absNorm w.asIdeal) := by
    rw [absNorm_eq_pow_inertiaDeg2 w w' h, Nat.cast_pow, Real.log_pow]
  simp only [normalizedLogAbs2, h₁, h₂, h₃]
  push_cast
  have hf' : (w'.asIdeal.inertiaDeg (𝓞 K) : ℝ) ≠ 0 := by exact_mod_cast hf.ne'
  rcases eq_or_ne (placeOrder2 w'' (Ideal.absNorm w.asIdeal : L'') : ℝ) 0 with h0 | h0
  · simp [h0]
  · field_simp

section Auxiliary45

private def localExtensionSup {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {g : ℕ}
    (m : ImportedTopFormModel F E g) (v : HeightOneSpectrum (𝓞 F)) (L' K' : Type) [Field L'] [NumberField L']
    [Algebra F L'] [Field K'] [Algebra F K'] [Algebra L' K'] [Algebra E K']
    (v' : HeightOneSpectrum (𝓞 L')) : EReal :=
  ⨆ (O : ValuationSubring K') (_ : ∀ c : L', algebraMap L' K' c ∈ O ↔ v'.valuation L' c ≤ 1)
    (_ : ∀ a : K', ∃ k : ℕ, algebraMap F K' ((Ideal.absNorm v.asIdeal : F) ^ k) * a ∈ O),
    sInf ((fun t : ℝ => (t : EReal)) '' m.logNormSet2 v v' O)

variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {g : ℕ}

private lemma finLogNorm_le_localSup (m : ImportedTopFormModel F E g) (v : HeightOneSpectrum (𝓞 F))
    {L' K' : Type} [Field L'] [NumberField L'] [Algebra F L'] [Field K'] [Algebra F K'] [Algebra L' K']
    [Algebra E K'] [IsScalarTower F L' K'] [IsScalarTower F E K'] (v' : HeightOneSpectrum (𝓞 L'))
    (h₁ : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom F E K')
      (IsScalarTower.toAlgHom F L' K')))
    (h₂ : IntermediateField.adjoin L' (Set.range (algebraMap E K')) = ⊤) (h₃ : IsAbovePlace2 v v') :
    m.finLogNorm2 v ≤ localExtensionSup m v L' K' v' :=
  iInf_le_of_le L' <| iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <|
    iInf_le_of_le inferInstance <| iInf_le_of_le K' <| iInf_le_of_le inferInstance <|
    iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <|
    iInf_le_of_le inferInstance <| iInf_le_of_le inferInstance <| iInf_le_of_le v' <|
    iInf_le_of_le h₁ <| iInf_le_of_le h₂ <| iInf_le_of_le h₃ le_rfl

private lemma le_finLogNorm_of_forall (m : ImportedTopFormModel F E g) (v : HeightOneSpectrum (𝓞 F)) (x : EReal)
    (h : ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra F L'] (K' : Type) [Field K'] [Algebra F K']
      [Algebra L' K'] [Algebra E K'] [IsScalarTower F L' K'] [IsScalarTower F E K']
      (v' : HeightOneSpectrum (𝓞 L')),
      Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom F E K')
        (IsScalarTower.toAlgHom F L' K')) →
      IntermediateField.adjoin L' (Set.range (algebraMap E K')) = ⊤ → IsAbovePlace2 v v' →
      x ≤ localExtensionSup m v L' K' v') :
    x ≤ m.finLogNorm2 v :=
  le_iInf fun L' => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun K' =>
    le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ => le_iInf fun _ =>
    le_iInf fun _ => le_iInf fun v' => le_iInf fun h₁ => le_iInf fun h₂ => le_iInf fun h₃ =>
    h L' K' v' h₁ h₂ h₃

end Auxiliary45

section BaseChange

variable {E E' : Type} [Field E] [Algebra K E] [Field E'] [Algebra L E'] {g : ℕ}

private lemma ram_inertia_pos (w' : HeightOneSpectrum (𝓞 L)) :
    0 < ((w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) := by
  have := Ideal.ramificationIdx_pos w'.asIdeal (𝓞 K)
  have := Ideal.inertiaDeg_pos w'.asIdeal (𝓞 K)
  positivity

private lemma localSup_compare_base_change (φ : E →+* E') (m : ImportedTopFormModel K E g) (m' : ImportedTopFormModel L E' g)
    (hCoord : ∀ j, (m'.coord j : E') = φ (m.coord j)) (hcoeff : (m'.coeff : E') = φ m.coeff)
    (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)) (hw : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    {L'' K'' : Type} [Field L''] [NumberField L''] [Algebra L L''] [Field K''] [Algebra L K'']
    [Algebra L'' K''] [Algebra E' K''] [IsScalarTower L L'' K''] (w'' : HeightOneSpectrum (𝓞 L'')) :
    letI : Algebra K L'' := ((algebraMap L L'').comp (algebraMap K L)).toAlgebra
    letI : Algebra K K'' := ((algebraMap L K'').comp (algebraMap K L)).toAlgebra
    letI : Algebra E K'' := ((algebraMap E' K'').comp φ).toAlgebra
    localExtensionSup m' w' L'' K'' w'' = ((w'.asIdeal.ramificationIdx (𝓞 K) *
      w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) * localExtensionSup m w L'' K'' w'' := by
  let : Algebra K L'' := ((algebraMap L L'').comp (algebraMap K L)).toAlgebra
  let : Algebra K K'' := ((algebraMap L K'').comp (algebraMap K L)).toAlgebra
  let : Algebra E K'' := ((algebraMap E' K'').comp φ).toAlgebra
  have : IsScalarTower K L L'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hr := ram_inertia_pos (K := K) w'
  rw [← erealScaleOrderIso_apply _ hr]
  have hK (x : K) : algebraMap K K'' x = algebraMap L K'' (algebraMap K L x) := rfl
  have hN : (Ideal.absNorm w'.asIdeal : L) =
      algebraMap K L (Ideal.absNorm w.asIdeal : K) ^ w'.asIdeal.inertiaDeg (𝓞 K) := by
    rw [absNorm_eq_pow_inertiaDeg2 w w' hw, map_natCast, Nat.cast_pow]
  have hFormEq5 : m'.formIn2 L'' K'' = m.formIn2 L'' K'' := by
    simp only [ImportedTopFormModel.formIn2, RingHom.algebraMap_toAlgebra, RingHom.comp_apply, hCoord, hcoeff]
  simp only [localExtensionSup]
  rw [OrderIso.map_iSup]
  refine iSup_congr fun O => ?_
  rw [OrderIso.map_iSup]
  refine iSup_congr fun h₁ => ?_
  have hNO : algebraMap K K'' (Ideal.absNorm w.asIdeal : K) ∈ O := by
    rw [hK, IsScalarTower.algebraMap_apply L L'' K'', map_natCast, map_natCast, h₁,
      ← map_natCast (algebraMap (𝓞 L'') L''), HeightOneSpectrum.valuation_of_algebraMap]
    exact w''.intValuation_le_one _
  have hAbsNormPow (k : ℕ) : algebraMap L K'' ((Ideal.absNorm w'.asIdeal : L) ^ k) =
      algebraMap K K'' ((Ideal.absNorm w.asIdeal : K) ^ (w'.asIdeal.inertiaDeg (𝓞 K) * k)) := by
    rw [hN, hK, map_pow, map_pow, map_pow, map_pow, pow_mul]
  rw [OrderIso.map_iSup]
  refine iSup_congr_Prop ⟨fun h a => ?_, fun h a => ?_⟩ fun h₂ => ?_
  · obtain ⟨k, hk⟩ := h a
    exact ⟨w'.asIdeal.inertiaDeg (𝓞 K) * k, by rw [← hAbsNormPow]; exact hk⟩
  · obtain ⟨k, hk⟩ := h a
    refine ⟨k, ?_⟩
    rw [hAbsNormPow]
    have hf := Ideal.inertiaDeg_pos w'.asIdeal (𝓞 K)
    obtain ⟨f, hf'⟩ : ∃ f, w'.asIdeal.inertiaDeg (𝓞 K) = f + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hf).symm⟩
    rw [hf', add_mul, one_mul, pow_add, map_mul, mul_assoc]
    exact O.mul_mem _ _ (by rw [map_pow]; exact pow_mem hNO _) hk
  · rw [OrderIso.map_sInf, ← sInf_image]
    simp only [Set.image_image]
    congr 1
    ext x
    simp only [ImportedTopFormModel.logNormSet2, hFormEq5, Set.mem_image, Set.mem_ofPred_eq, erealScaleOrderIso_apply]
    constructor
    · rintro ⟨t, ⟨c, hc, hl, rfl⟩, rfl⟩
      exact ⟨normalizedLogAbs2 w w'' c, ⟨c, hc, hl, rfl⟩, by rw [normalizedLogAbs_tower_scale w w' hw,
        EReal.coe_mul]⟩
    · rintro ⟨t, ⟨c, hc, hl, rfl⟩, rfl⟩
      exact ⟨normalizedLogAbs2 w' w'' c, ⟨c, hc, hl, rfl⟩, by rw [normalizedLogAbs_tower_scale w w' hw,
        EReal.coe_mul]⟩

end BaseChange

section Restrict

variable {E E' : Type} [Field E] [Algebra K E] [Field E'] [Algebra L E']

private lemma isAbovePlace_trans2 {L'' : Type} [Field L''] [NumberField L''] [Algebra L L'']
    [Algebra K L''] [IsScalarTower K L L''] (w : HeightOneSpectrum (𝓞 K))
    (w' : HeightOneSpectrum (𝓞 L)) (hw : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    (w'' : HeightOneSpectrum (𝓞 L'')) (h : IsAbovePlace2 w' w'') : IsAbovePlace2 w w'' := by
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw.symm⟩
  intro c
  rw [IsScalarTower.algebraMap_apply K L L'', h, ← HeightOneSpectrum.valuation_liesOver L w w' c]
  exact pow_lt_one_iff (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)

omit [NumberField K] [NumberField L] in
private lemma adjoin_range_comp_eq_top_of_is_compositum (φ : E →+* E')
    (hφ : IsCompositum2 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ)
    {L'' K'' : Type} [Field L''] [Algebra L L''] [Field K''] [Algebra L K''] [Algebra L'' K'']
    [Algebra E' K''] [IsScalarTower L L'' K''] [IsScalarTower L E' K'']
    (h : IntermediateField.adjoin L'' (Set.range (algebraMap E' K'')) = ⊤) :
    IntermediateField.adjoin L'' (Set.range ((algebraMap E' K'').comp φ)) = ⊤ := by
  set A := IntermediateField.adjoin L'' (Set.range ((algebraMap E' K'').comp φ))
  have hsub : Subfield.closure (Set.range (algebraMap L E') ∪ Set.range φ) ≤
      A.toSubfield.comap (algebraMap E' K'') := by
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨l, rfl⟩
      change algebraMap E' K'' (algebraMap L E' l) ∈ A
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply L L'' K'']
      exact A.algebraMap_mem _
    · rintro _ ⟨x, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩
  rw [hφ.2.2] at hsub
  refine eq_top_iff.mpr (h ▸ IntermediateField.adjoin_le_iff.mpr ?_)
  rintro _ ⟨y, rfl⟩
  exact hsub (Set.mem_univ y)

end Restrict

section Helpers9

variable {E E' : Type} [Field E] [Algebra K E] [Field E'] [Algebra L E'] {g : ℕ}

private lemma localSup_antitone_embedding (m : ImportedTopFormModel K E g) (w : HeightOneSpectrum (𝓞 K))
    {L'' K'' F targetField : Type} [Field L''] [NumberField L''] [Algebra K L''] [Field K''] [Algebra K K'']
    [Algebra L'' K''] [Algebra E K''] [Field F] [NumberField F] [Algebra K F] [Field targetField]
    [Algebra K targetField] [Algebra F targetField] [Algebra E targetField] [IsScalarTower K L'' K''] [IsScalarTower K E K'']
    [IsScalarTower K F targetField] [IsScalarTower K E targetField]
    (w'' : HeightOneSpectrum (𝓞 L'')) (w''' : HeightOneSpectrum (𝓞 F)) (ι : L'' →+* F) (κ : K'' →+* targetField)
    (hι : ∀ x : K, ι (algebraMap K L'' x) = algebraMap K F x)
    (hRangeLe3 : ∀ x : E, κ (algebraMap E K'' x) = algebraMap E targetField x)
    (hLAux6 : ∀ x : L'', κ (algebraMap L'' K'' x) = algebraMap F targetField (ι x))
    (e₀ : ℕ) (he₀ : 0 < e₀) (hOrderMul : ∀ c : L'', placeOrder2 w''' (ι c) = e₀ * placeOrder2 w'' c) :
    localExtensionSup m w F targetField w''' ≤ localExtensionSup m w L'' K'' w'' := by
  have hECastNe : (e₀ : ℝ) ≠ 0 := by exact_mod_cast he₀.ne'
  have hValLeOneIff (c : L'') : w'''.valuation F (ι c) ≤ 1 ↔ w''.valuation L'' c ≤ 1 := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    have h1 : w''.valuation L'' c ≠ 0 := by simpa using hc
    have h2 : w'''.valuation F (ι c) ≠ 0 := by simpa using hc
    have := hOrderMul c
    simp only [placeOrder2] at this
    rw [← WithZero.log_le_log h1 one_ne_zero, ← WithZero.log_le_log h2 one_ne_zero]
    have he : (0 : ℤ) < e₀ := by exact_mod_cast he₀
    constructor <;> intro h <;> simp only [WithZero.log_one] at h ⊢ <;> nlinarith
  have hKappaAlg (x : K) : κ (algebraMap K K'' x) = algebraMap K targetField x := by
    rw [IsScalarTower.algebraMap_apply K L'' K'', hLAux6, hι, ← IsScalarTower.algebraMap_apply]
  have hLogAbsMap (c : L'') : normalizedLogAbs2 w w''' (ι c) = normalizedLogAbs2 w w'' c := by
    simp only [normalizedLogAbs2, ← hι, hOrderMul]
    push_cast
    rw [mul_assoc, mul_div_mul_left _ _ hECastNe]
  let : Algebra L'' F := ι.toAlgebra
  let : Algebra K'' targetField := κ.toAlgebra
  let : Algebra L'' targetField := ((algebraMap F targetField).comp ι).toAlgebra
  have : IsScalarTower L'' K'' targetField := IsScalarTower.of_algebraMap_eq fun x => (hLAux6 x).symm
  have : IsScalarTower L'' F targetField := IsScalarTower.of_algebraMap_eq fun x => rfl
  let kaehlerMap : Ω[K''⁄L''] →ₗ[K''] Ω[targetField⁄F] := KaehlerDifferential.map L'' F K'' targetField
  let Ψ : ⋀[K'']^g Ω[K''⁄L''] →ₗ[K''] ⋀[targetField]^g Ω[targetField⁄F] :=
    exteriorPower.alternatingMapLinearEquiv
      { ((exteriorPower.ιMulti targetField g).toMultilinearMap.restrictScalars K'').compLinearMap
          fun _ => kaehlerMap with
        map_eq_zero_of_eq' := fun v i j hvEq hij =>
          (exteriorPower.ιMulti targetField g).map_eq_zero_of_eq (fun k => kaehlerMap (v k)) (congrArg kaehlerMap hvEq) hij }
  have hΨ (v : Fin g → Ω[K''⁄L'']) :
      Ψ (exteriorPower.ιMulti K'' g v) = exteriorPower.ιMulti targetField g (fun i => kaehlerMap (v i)) := by
    simp only [Ψ, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    rfl
  have hMapD (x : K'') : kaehlerMap (KaehlerDifferential.D L'' K'' x) = KaehlerDifferential.D F targetField (κ x) :=
    KaehlerDifferential.map_D L'' F K'' targetField x
  have hSmulEq (a : K'') (y : ⋀[targetField]^g Ω[targetField⁄F]) : a • y = κ a • y :=
    (algebraMap_smul targetField a y).symm
  have hFormEq5 : Ψ (m.formIn2 L'' K'') = m.formIn2 F targetField := by
    simp only [ImportedTopFormModel.formIn2, map_smul, hΨ, hMapD, hRangeLe3, hSmulEq]
  have hValBound (O : ValuationSubring targetField) (c : L'')
      (h : InLogLattice2 (O.comap κ) (algebraMap L'' K'' c) (m.formIn2 L'' K'')) :
      InLogLattice2 O (algebraMap F targetField (ι c)) (m.formIn2 F targetField) := by
    obtain ⟨n, a, u, ha, hω⟩ := h
    refine ⟨n, fun j => κ (a j), fun j i => Units.map κ.toMonoidHom (u j i), fun j => ha j, ?_⟩
    rw [← hFormEq5, hω, map_smul, hSmulEq, hLAux6, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, hSmulEq, hΨ]
    congr 2
    funext i
    rw [map_smul, hMapD, ← algebraMap_smul targetField, map_inv₀]
    rfl
  simp only [localExtensionSup]
  refine iSup_le fun O => iSup_le fun hOMem => iSup_le fun hOSpec => ?_
  have p₁ : ∀ c : L'', algebraMap L'' K'' c ∈ O.comap κ ↔ w''.valuation L'' c ≤ 1 := fun c => by
    rw [ValuationSubring.mem_comap, hLAux6, hOMem, hValLeOneIff]
  have p₂ : ∀ a : K'', ∃ k : ℕ,
      algebraMap K K'' ((Ideal.absNorm w.asIdeal : K) ^ k) * a ∈ O.comap κ := fun a => by
    obtain ⟨k, hk⟩ := hOSpec (κ a)
    exact ⟨k, by rw [ValuationSubring.mem_comap, map_mul, hKappaAlg]; exact hk⟩
  refine le_iSup_of_le (O.comap κ) (le_iSup_of_le p₁ (le_iSup_of_le p₂ (sInf_le_sInf ?_)))
  rintro _ ⟨t, ⟨c, hc, hl, rfl⟩, rfl⟩
  exact ⟨normalizedLogAbs2 w w''' (ι c), ⟨ι c, (map_ne_zero ι).mpr hc, hValBound O c hl, rfl⟩,
    by rw [hLogAbsMap]⟩


private lemma exists_compositum_embedding (φ : E →+* E')
    (hφ : IsCompositum2 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ)
    (hK : ∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E))
    (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)) (hw : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    {L'' K'' : Type} [Field L''] [NumberField L''] [Algebra K L''] [Field K''] [Algebra K K'']
    [Algebra L'' K''] [Algebra E K''] [IsScalarTower K L'' K''] [IsScalarTower K E K'']
    (w'' : HeightOneSpectrum (𝓞 L''))
    (h₂ : IntermediateField.adjoin L'' (Set.range (algebraMap E K'')) = ⊤) (h₃ : IsAbovePlace2 w w'') :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra L F) (targetField : Type) (_ : Field targetField)
      (_ : Algebra L targetField) (_ : Algebra F targetField) (_ : Algebra E' targetField) (_ : IsScalarTower L F targetField)
      (_ : IsScalarTower L E' targetField) (w''' : HeightOneSpectrum (𝓞 F)) (ι : L'' →+* F) (κ : K'' →+* targetField)
      (e₀ : ℕ),
      Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L E' targetField)
        (IsScalarTower.toAlgHom L F targetField)) ∧
      IntermediateField.adjoin F (Set.range (algebraMap E' targetField)) = ⊤ ∧ IsAbovePlace2 w' w''' ∧
      (∀ x : K, ι (algebraMap K L'' x) = algebraMap L F (algebraMap K L x)) ∧
      (∀ x : E, κ (algebraMap E K'' x) = algebraMap E' targetField (φ x)) ∧
      (∀ x : L'', κ (algebraMap L'' K'' x) = algebraMap F targetField (ι x)) ∧
      0 < e₀ ∧ ∀ c : L'', placeOrder2 w''' (ι c) = e₀ * placeOrder2 w'' c := by
  obtain ⟨F, _, _, ι, ι₂, w''', e₀, hι, hab, he₀, hOrderMul⟩ := exists_common_place_extension w w' hw w'' h₃
  letI : Algebra L F := ι₂.toAlgebra
  obtain ⟨targetField, _, _, _, _, _, _, κ, hi, ha, hRangeLe3, hLAux6⟩ := compositum_place_compat φ hφ hK h₂ ι ι₂ hι
  exact ⟨F, _, _, _, targetField, _, _, _, _, _, _, w''', ι, κ, e₀, hi, ha, hab, hι, hRangeLe3, hLAux6, he₀, hOrderMul⟩

private lemma localSup_scale_bound (φ : E →+* E')
    (hφ : IsCompositum2 (algebraMap K L) (algebraMap K E) (algebraMap L E') φ)
    (hK : ∀ x : E, IsIntegral K x → x ∈ Set.range (algebraMap K E))
    (m : ImportedTopFormModel K E g) (m' : ImportedTopFormModel L E' g)
    (hCoord : ∀ j, (m'.coord j : E') = φ (m.coord j)) (hcoeff : (m'.coeff : E') = φ m.coeff)
    (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L)) (hw : w'.asIdeal.under (𝓞 K) = w.asIdeal)
    {L'' K'' : Type} [Field L''] [NumberField L''] [Algebra K L''] [Field K''] [Algebra K K'']
    [Algebra L'' K''] [Algebra E K''] [IsScalarTower K L'' K''] [IsScalarTower K E K'']
    (w'' : HeightOneSpectrum (𝓞 L''))
    (h₂ : IntermediateField.adjoin L'' (Set.range (algebraMap E K'')) = ⊤) (h₃ : IsAbovePlace2 w w'') :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra L F) (targetField : Type) (_ : Field targetField)
      (_ : Algebra L targetField) (_ : Algebra F targetField) (_ : Algebra E' targetField) (_ : IsScalarTower L F targetField)
      (_ : IsScalarTower L E' targetField) (w''' : HeightOneSpectrum (𝓞 F)),
      Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L E' targetField)
        (IsScalarTower.toAlgHom L F targetField)) ∧
      IntermediateField.adjoin F (Set.range (algebraMap E' targetField)) = ⊤ ∧ IsAbovePlace2 w' w''' ∧
      localExtensionSup m' w' F targetField w''' ≤ ((w'.asIdeal.ramificationIdx (𝓞 K) *
        w'.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) * localExtensionSup m w L'' K'' w'' := by
  obtain ⟨F, _, _, _, targetField, _, _, _, _, _, _, w''', ι, κ, e₀, hi, ha, hab, hι, hRangeLe3, hLAux6, he₀, hOrderMul⟩ :=
    exists_compositum_embedding φ hφ hK w w' hw w'' h₂ h₃
  refine ⟨F, _, _, _, targetField, _, _, _, _, _, _, w''', hi, ha, hab, ?_⟩
  let : Algebra K F := ((algebraMap L F).comp (algebraMap K L)).toAlgebra
  let : Algebra K targetField := ((algebraMap L targetField).comp (algebraMap K L)).toAlgebra
  let : Algebra E targetField := ((algebraMap E' targetField).comp φ).toAlgebra
  have : IsScalarTower K F targetField := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap L targetField (algebraMap K L x) = _
    rw [IsScalarTower.algebraMap_apply L F targetField]
    rfl
  have : IsScalarTower K E targetField := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap L targetField (algebraMap K L x) = algebraMap E' targetField (φ (algebraMap K E x))
    rw [IsScalarTower.algebraMap_apply L E' targetField, ← RingHom.comp_apply φ, hφ.1, RingHom.comp_apply]
  have hr := ram_inertia_pos (K := K) w'
  rw [localSup_compare_base_change φ m m' hCoord hcoeff w w' hw w''']
  exact (erealScaleOrderIso _ hr).monotone (localSup_antitone_embedding m w w'' w''' ι κ hι hRangeLe3 hLAux6 e₀ he₀ hOrderMul)

end Helpers9

theorem finLogNorm_base_change_scale : finLogNormBaseChange := by
  intro g K L E E' _ _ _ _ _ _ _ _ _ φ hφ hK m m' _ _ hCoord hcoeff w w' hw
  have hr := ram_inertia_pos (K := K) w'
  rw [← erealScaleOrderIso_apply _ hr]
  apply le_antisymm
  · rw [← OrderIso.symm_apply_le]
    refine le_finLogNorm_of_forall m w _ fun L'' _ _ _ K'' _ _ _ _ _ _ w'' _ h₂ h₃ => ?_
    obtain ⟨F, _, _, _, targetField, _, _, _, _, _, _, w''', hi, ha, hab, hle⟩ :=
      localSup_scale_bound φ hφ hK m m' hCoord hcoeff w w' hw w'' h₂ h₃
    rw [OrderIso.symm_apply_le, erealScaleOrderIso_apply]
    exact (finLogNorm_le_localSup m' w' w''' hi ha hab).trans hle
  · refine le_finLogNorm_of_forall m' w' _ fun L'' _ _ _ K'' _ _ _ _ _ _ w'' h₁ h₂ h₃ => ?_
    let : Algebra K L'' := ((algebraMap L L'').comp (algebraMap K L)).toAlgebra
    let : Algebra K K'' := ((algebraMap L K'').comp (algebraMap K L)).toAlgebra
    let : Algebra E K'' := ((algebraMap E' K'').comp φ).toAlgebra
    have : IsScalarTower K L L'' := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : IsScalarTower K L'' K'' := IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap L K'' (algebraMap K L x) = _
      rw [IsScalarTower.algebraMap_apply L L'' K'']
      rfl
    have : IsScalarTower K E K'' := IsScalarTower.of_algebraMap_eq fun x => by
      change algebraMap L K'' (algebraMap K L x) = algebraMap E' K'' (φ (algebraMap K E x))
      rw [IsScalarTower.algebraMap_apply L E' K'', ← RingHom.comp_apply φ, hφ.1, RingHom.comp_apply]
    have : FiniteDimensional K L'' := Module.Finite.of_restrictScalars_finite ℚ K L''
    have hinj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom K E K'')
        (IsScalarTower.toAlgHom K L'' K'')) :=
      ring_hom_injective_of_is_field (isField_tensor_of_closed hK) (AlgHom.toRingHom _)
    rw [localSup_compare_base_change φ m m' hCoord hcoeff w w' hw w'', ← erealScaleOrderIso_apply _ hr]
    exact (erealScaleOrderIso _ hr).monotone (finLogNorm_le_localSup m w w'' hinj
      (adjoin_range_comp_eq_top_of_is_compositum φ hφ h₂) (isAbovePlace_trans2 w w' hw w'' h₃))

end ArithmeticCore.AbelianHeights2
