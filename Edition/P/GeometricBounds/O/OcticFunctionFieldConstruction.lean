/- Reading edition
Builds the function field of the octic curve with a compatible Laurent embedding, using
power series orders, tower degree multiplicativity and degree computations, and verifies
its degree, genus and good reduction.
-/

import P.GeometricBounds.C.CurveArithmeticStatementsAndAssembly

noncomputable section

namespace ArithmeticCore.MilnorWood2.Algebra3

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open ArithmeticCore.MilnorWood2.Field ArithmeticCore.MilnorWood2.Genus2

namespace octic_function_field_holds

theorem ofPowerSeries_order_coeff {k : Type} [Field k] (s : PowerSeries k)
    (hs : PowerSeries.constantCoeff s ≠ 0) :
    (HahnSeries.ofPowerSeries ℤ k s).order = 0 ∧
      (HahnSeries.ofPowerSeries ℤ k s).coeff 0 = PowerSeries.constantCoeff s := by
  have hc : (HahnSeries.ofPowerSeries ℤ k s).coeff 0 = PowerSeries.constantCoeff s := by
    have := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) s 0
    simpa using this
  have hc' : (HahnSeries.ofPowerSeries ℤ k s).coeff 0 ≠ 0 := by rw [hc]; exact hs
  refine ⟨le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc') ?_, hc⟩
  have hsSeriesNeZero : HahnSeries.ofPowerSeries ℤ k s ≠ 0 := fun h => hc' (by rw [h]; rfl)
  by_contra hlt
  push Not at hlt
  obtain ⟨i, hi, hci⟩ := (HahnSeries.order_lt_iff_exists hsSeriesNeZero).1 hlt
  apply hci
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨n, hn⟩
  simp at hn
  omega

def polynomialToLaurentSeries2 (k : Type) [Field k] : k[X] →ₐ[k] k⸨X⸩ :=
  Polynomial.aeval (HahnSeries.single 1 1)

theorem integralSeriesToLaurent_eq {k : Type} [Field k] (p : k[X]) :
    polynomialToLaurentSeries2 k p = HahnSeries.ofPowerSeries ℤ k (p : PowerSeries k) := by
  have e : (polynomialToLaurentSeries2 k : k[X] →+* k⸨X⸩) =
      (HahnSeries.ofPowerSeries ℤ k).comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [polynomialToLaurentSeries2, LaurentSeries.algebraMap_apply]
    · simp [polynomialToLaurentSeries2]
  exact DFunLike.congr_fun e p

def shift {k : Type} [Field k] (a : k) : k[X] →ₐ[k] k⸨X⸩ :=
  (polynomialToLaurentSeries2 k).comp (Polynomial.aeval (X + C a))

theorem shift_X {k : Type} [Field k] (a : k) :
    shift a X = algebraMap k k⸨X⸩ a + HahnSeries.single 1 1 := by
  simp [shift, integralSeriesToLaurent_eq, Polynomial.coe_X, Polynomial.coe_C,
    LaurentSeries.algebraMap_apply, add_comm]

theorem order_and_coeff_zero_of_eval_ne_zero {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (x : K)
    (a : k) (hj : j x = algebraMap k k⸨X⸩ a + HahnSeries.single 1 1) (p : k[X])
    (hp : p.eval a ≠ 0) : (j (aeval x p)).order = 0 ∧ (j (aeval x p)).coeff 0 = p.eval a := by
  have e : j (aeval x p) =
      HahnSeries.ofPowerSeries ℤ k ((aeval (X + C a) p : k[X]) : PowerSeries k) := by
    rw [← Polynomial.aeval_algHom_apply, hj, ← shift_X, Polynomial.aeval_algHom_apply,
      Polynomial.aeval_X_left_apply, shift, AlgHom.comp_apply, integralSeriesToLaurent_eq]
  have h0 : PowerSeries.constantCoeff ((aeval (X + C a) p : k[X]) : PowerSeries k) =
      p.eval a := by
    rw [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, ← comp_eq_aeval, eval_comp]
    simp
  rw [e, ← h0]
  exact ofPowerSeries_order_coeff _ (by rw [h0]; exact hp)

theorem finrank_adjoin_tower2 {k E K' : Type} [Field k] [Field E] [Field K'] [Algebra k E] [Algebra E K']
    [Algebra k K'] [IsScalarTower k E K'] (x : E) :
    finrank k⟮algebraMap E K' x⟯ K' = finrank k⟮x⟯ E * finrank E K' := by
  let φ := IsScalarTower.toAlgHom k E K'
  have hMapAdjoin : k⟮x⟯.map φ = k⟮algebraMap E K' x⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  rw [Module.finrank_mul_finrank]
  let i : k⟮x⟯ ≃+* k⟮algebraMap E K' x⟯ :=
    ((k⟮x⟯.equivMap φ).trans (IntermediateField.equivOfEq hMapAdjoin)).toRingEquiv
  exact (Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl K') (by ext; rfl)).symm

theorem map_aeval_int19 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (z : A) (p : ℤ[X]) :
    φ (aeval z p) = aeval (φ z) p :=
  (Polynomial.aeval_algHom_apply φ.toIntAlgHom z p).symm

theorem nat_degree_map_x_cubed_sub_two {k : Type} [Field k] :
    ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k)).natDegree = 3 := by
  have : ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k)) = X ^ 3 - C 2 := by
    simp [map_ofNat C 2]
  rw [this, natDegree_X_pow_sub_C]

theorem natDegree_shift_pow_add_one {k : Type} [Field k] (n : ℕ) (hn : 0 < n) :
    ((shiftedPowerAddOne n).map (Int.castRingHom k)).natDegree = n := by
  have : ((shiftedPowerAddOne n).map (Int.castRingHom k)) = (X - C 3) ^ n + 1 := by
    simp [shiftedPowerAddOne, map_ofNat C 3]
  rw [this]
  have hm : ((X - C (3 : k)) ^ n).natDegree = n := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hm, natDegree_one]; exact hn), hm]

theorem exists_quartic_extension_of_genus_succ {k E : Type} [Field k] [PerfectField k] [Field E] [Algebra k E]
    (hPointExp : PointExpansionExists) (hMatched : MatchedGenerated) (hBoundB : GenusExistence) (hPrelim2 : RadicalExtensionExistence)
    (hLocalRoot : RadicalEmbeddingLift) (hFinalHyp : QuadraticTwistGenus) (n : ℕ) (hn : 0 < n) (N : ℤ)
    (hN : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 →
      (10 : κ) ≠ 0 ∧ (((X ^ 3 - 2) * shiftedPowerAddOne n).map (Int.castRingHom κ)).Separable)
    (hk : (N : k) ≠ 0) (x y : E)
    (hxy : IsHyperellipticPresentation ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k)) x y)
    (a b c : k) (hb : b ≠ 0) (hc : c ≠ 0) (hab : b ^ 2 = a ^ 3 - 2)
    (hac : c ^ 2 = aeval a (shiftedPowerAddOne n)) :
    ∃ (K' : Type) (_ : Field K') (_ : Algebra E K') (_ : Algebra k K')
      (_ : IsScalarTower k E K') (w : K') (j : K' →ₐ[k] k⸨X⸩),
      Algebra3.IsPureRadicalExtension 2 (aeval x (shiftedPowerAddOne n)) w ∧
      (algebraMap E K' y) ^ 2 = (algebraMap E K' x) ^ 3 - 2 ∧
      w ^ 2 = aeval (algebraMap E K' x) (shiftedPowerAddOne n) ∧
      IsLocalExpansionAt j (algebraMap E K' x) (algebraMap E K' y) a b ∧ IsLocalExpansionAt j (algebraMap E K' x) w a c ∧
      finrank k⟮algebraMap E K' x⟯ K' = 4 ∧ HasRiemannRochGenus k K' (n + 1) := by
  obtain ⟨hTenNeZero, hsep⟩ := hN k hk
  have h2 : (2 : k) ≠ 0 := fun h => hTenNeZero (by rw [show (10 : k) = 5 * 2 by norm_num, h, mul_zero])
  set G := (X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k) with hG
  set H := (shiftedPowerAddOne n).map (Int.castRingHom k) with hH
  have hGH : (G * H).Separable := by rw [hG, hH, ← Polynomial.map_mul]; exact hsep
  have hGDeg : G.natDegree = 3 := nat_degree_map_x_cubed_sub_two
  have hHDegPos : 0 < H.natDegree := by rw [hH, natDegree_shift_pow_add_one n hn]; exact hn
  have hUniversal : ∀ (A : Type) [CommRing A] [Algebra k A] (z : A),
      aeval z H = aeval z (shiftedPowerAddOne n) := by
    intro A _ _ z; rw [hH, ← algebraMap_int_eq, aeval_map_algebraMap]
  have hAevalG : aeval x G = x ^ 3 - 2 := by
    rw [hG, ← algebraMap_int_eq, aeval_map_algebraMap]; simp [map_ofNat]
  have hSquare : HasNoLowerEvenPowerRelation 2 (aeval x (shiftedPowerAddOne n)) := by
    rw [← hUniversal]; exact (hFinalHyp k E E G H x y inferInstance h2 hGH hGDeg hHDegPos hxy).1
  obtain ⟨K', _, _, w, hw⟩ := hPrelim2 E 2 (aeval x (shiftedPowerAddOne n)) two_pos hSquare
  letI : Algebra k K' := ((algebraMap E K').comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hGDegPos : 0 < G.natDegree := by rw [hGDeg]; norm_num
  obtain ⟨j, hj⟩ := hPointExp k E G x y h2 hGH.of_mul_left hGDegPos hxy a b hb (by rw [hab, hG]; simp)
  have hEvalSq : H.eval a = c ^ 2 := by rw [← coe_aeval_eq_eval, hUniversal, hac]
  obtain ⟨elem, hElemSpec⟩ := order_and_coeff_zero_of_eval_ne_zero j x a hj.1 H (by rw [hEvalSq]; exact pow_ne_zero 2 hc)
  rw [hUniversal] at elem hElemSpec
  obtain ⟨j', hjMem, hjEq, hJSpec10⟩ := hLocalRoot k E K' 2 (aeval x (shiftedPowerAddOne n)) w j c
    (by exact_mod_cast h2) hw hc elem (by rw [hElemSpec, hEvalSq])
  have hfin : finrank k⟮algebraMap E K' x⟯ K' = 4 := by
    rw [finrank_adjoin_tower2, (hMatched k E G x y h2 hGH.of_mul_left hGDegPos hxy).1, hw.2.2]
  have hfd : FiniteDimensional k⟮algebraMap E K' x⟯ K' :=
    Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
  have hunif : ∃ t, (j' t).order = 1 := by
    refine ⟨algebraMap E K' x - algebraMap k K' a, ?_⟩
    rw [map_sub, hjMem, hj.1, AlgHom.commutes, add_sub_cancel_left,
      HahnSeries.order_single one_ne_zero]
  obtain ⟨g, hg⟩ := hBoundB k K' (algebraMap E K' x) j' hfd hunif
  have hwH : Algebra3.IsPureRadicalExtension 2 (aeval x H) w := by rw [hUniversal]; exact hw
  have hgn := (hFinalHyp k E K' G H x y inferInstance h2 hGH hGDeg hHDegPos hxy).2 w g hwH hg
  rw [hH, natDegree_shift_pow_add_one n hn] at hgn
  have hy2 : (algebraMap E K' y) ^ 2 = (algebraMap E K' x) ^ 3 - 2 := by
    rw [← map_pow, hxy.2.1, hAevalG, map_sub, map_pow, map_ofNat]
  have hWSq : w ^ 2 = aeval (algebraMap E K' x) (shiftedPowerAddOne n) := by
    rw [hw.1, map_aeval_int19]
  have hLeftCondition : IsLocalExpansionAt j' (algebraMap E K' x) (algebraMap E K' y) a b :=
    ⟨by rw [hjMem]; exact hj.1, by rw [hjMem]; exact hj.2.1, by rw [hjMem]; exact hj.2.2.1, hb⟩
  have hRightCondition : IsLocalExpansionAt j' (algebraMap E K' x) w a c := ⟨by rw [hjMem]; exact hj.1, hjEq, hJSpec10, hc⟩
  exact ⟨K', inferInstance, inferInstance, inferInstance, inferInstance, w, j', hw, hy2, hWSq,
    hLeftCondition, hRightCondition, hfin, hgn ▸ hg⟩

end octic_function_field_holds

theorem octic_function_field_holds : OcticFunctionFieldExistenceFromInputs := by
  intro hB hBoundB hPrelim2 hLocalRoot hInduct6 hAux29 hNExists hFinalHyp n hn
  obtain ⟨N, hNPos, hN⟩ := hNExists n hn
  refine ⟨N, hNPos, ?_⟩
  intro F _ _ a b c hb hc hab hac
  obtain ⟨E, _, _, x, y, hxy⟩ := hB.matching2 F ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom F))
  have hNF : (N : F) ≠ 0 := by exact_mod_cast hNPos
  obtain ⟨K', _, _, _, _, w, j, hw, hy2, hWSq, hLeftCondition, hRightCondition, hfin, hgen⟩ :=
    octic_function_field_holds.exists_quartic_extension_of_genus_succ hB.forward2 hB.normal hBoundB hPrelim2 hLocalRoot hFinalHyp n hn N hN hNF
      x y hxy a b c hb hc hab hac
  refine ⟨K', inferInstance, inferInstance, algebraMap E K' x, algebraMap E K' y, w, j, hy2, hWSq,
    hLeftCondition, hRightCondition, hfin, hgen, ?_⟩
  intro v hvSpec
  have hCharNeZero : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → (2 : κ) ≠ 0 ∧
      ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom κ)).Separable ∧
      0 < ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom κ)).natDegree := by
    intro κ _ hκ
    obtain ⟨hTenNeZero, hsep⟩ := hN κ hκ
    refine ⟨fun h => hTenNeZero (by rw [show (10 : κ) = 5 * 2 by norm_num, h, mul_zero]), ?_, ?_⟩
    · rw [Polynomial.map_mul] at hsep; exact hsep.of_mul_left
    · rw [octic_function_field_holds.nat_degree_map_x_cubed_sub_two]; norm_num
  obtain ⟨V, κ, L, _, _, _, ρ, hx, hy, hRho10, hRhoSpec, hRhoProp, hRhoRest⟩ :=
    hInduct6 F E (X ^ 3 - 2) N x y v hCharNeZero hvSpec hxy
  obtain ⟨hTenNeZero, -⟩ := hN κ hRhoSpec
  have h5 : (5 : κ) ≠ 0 := fun h => hTenNeZero (by rw [show (10 : κ) = 2 * 5 by norm_num, h, mul_zero])
  have h31 : (1 : κ) ^ 2 = aeval (3 : κ) (shiftedPowerAddOne n) := by
    rw [shiftedPowerAddOne, map_add, map_pow, map_sub, aeval_X, map_ofNat, map_one, sub_self,
      zero_pow hn.ne', zero_add, one_pow]
  obtain ⟨L', _, _, _, _, w', hwMem, hw', -, -, -, -, -, hWSpec9⟩ :=
    octic_function_field_holds.exists_quartic_extension_of_genus_succ hB.forward2 hB.normal hBoundB hPrelim2 hLocalRoot hFinalHyp n hn N hN hRhoSpec
      (ρ ⟨x, hx⟩) (ρ ⟨y, hy⟩) hRhoRest 3 5 1 h5 one_ne_zero (by norm_num) h31
  let f : V := aeval (⟨x, hx⟩ : V) (shiftedPowerAddOne n)
  have hf : (f : E) = aeval x (shiftedPowerAddOne n) := octic_function_field_holds.map_aeval_int19 V.subtype _ _
  have hRhoF : ρ f = aeval (ρ ⟨x, hx⟩) (shiftedPowerAddOne n) := octic_function_field_holds.map_aeval_int19 ρ _ _
  exact hAux29 F E K' κ L L' v.1 V ρ ⟨x, hx⟩ f (n + 1) 2 w w' two_pos hRhoProp (hf ▸ hw)
    (hRhoF ▸ hw') hWSpec9

end ArithmeticCore.MilnorWood2.Algebra3
