/- Reading edition
Combines filtration specialization, normalization, gap minor compatibility, and
localization surjectivity with the assumed estimates to establish the translated evaluator
construction.
-/

import P.GeometricBounds.C.CellDecompositionStepInterfaces
import P.GeometricBounds.P.PolynomialGeneratorSurjectivity
import P.GeometricBounds.L.LinearIterationAndFactorialBounds
import P.GeometricBounds.D.DerivativeDiscriminantWitnesses
import P.GeometricBounds.L.LaurentFiltrationBaseChangeAndDescent
import P.GeometricBounds.B.BoundedPolynomialSystems
import P.GeometricBounds.N.NormalizedFiltrationHeightBounds

noncomputable section

open MvPolynomial ArithmeticCore.V.Vojta
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator
open LaurentFiltrations
open HahnSeries (single)
open BoundedPolynomialSystems NormalizedFiltrationBounds

variable {g : ℕ}


section Maps

variable {A A' A'' : Type} [CommRing A] [CommRing A'] [CommRing A'']

private theorem map_map6 (C : SaturatedFiltration A g) (ρ : A →+* A') (ρ' : A' →+* A'') :
    (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := rfl

private theorem substComputed_map2 (C : SaturatedFiltration A g) (ρ : A →+* A') {a : ℕ} (b : Fin a → A) :
    (C.map ρ).subst_computed_inputs (ρ ∘ b) = (C.subst_computed_inputs b).map ρ := by
  ext n
  simp [SaturatedFiltration.subst_computed_inputs, SaturatedFiltration.map, HahnSeries.coeff_sum, HahnSeries.coeff_smul, map_sum]

private theorem coordValue_map {N : ℕ} (C : SaturatedFiltration A g) (ρ : A →+* A') (co : Fin N → ℕ × ℤ) (p : Fin N) :
    (C.map ρ).coordValue3 co p = ρ (C.coordValue3 co p) := rfl

private theorem normalizingAuto_map (order_zero_constant_coeff : FiltrationProperties) (ρ : A →+* A') {a : ℕ} (ha : 0 < a) (hu : IsUnit (a : A))
    {y : A⸨X⸩} (hy : IsMonicPole a y) {Φ : A⸨X⸩ ≃ₐ[A] A⸨X⸩} (hΦ : IsLeadingScaledAuto 1 Φ)
    (hPhiEq21 : Φ y = single (-(a : ℤ)) 1) {Ψ : A'⸨X⸩ ≃ₐ[A'] A'⸨X⸩} (hΨ : IsLeadingScaledAuto 1 Ψ)
    (hPsiY : Ψ (y.map ρ) = single (-(a : ℤ)) 1) : ∀ z, Ψ (z.map ρ) = (Φ z).map ρ := by
  obtain ⟨Φ', hLeadingAuto, hcomm⟩ := (((order_zero_constant_coeff.base2 A).2 1).2 Φ hΦ).2.2.1 A' ρ
  rw [map_one] at hLeadingAuto
  have hMonicPole : IsMonicPole a (y.map ρ) :=
    ⟨by simp [HahnSeries.map_coeff, hy.1], fun n hn => by simp [HahnSeries.map_coeff, hy.2 n hn]⟩
  have hu' : IsUnit (a : A') := by simpa using hu.map ρ
  have h1 : Φ' (y.map ρ) = single (-(a : ℤ)) 1 := by
    rw [hcomm, hPhiEq21, BaseChange.map_single2, map_one]
  have := (order_zero_constant_coeff.root A' a (y.map ρ) ha hu' hMonicPole).unique ⟨hΨ, hPsiY⟩ ⟨hLeadingAuto, h1⟩
  intro z
  rw [this, hcomm]

private theorem gap_minor_det_map2 (C : SaturatedFiltration A g) (ρ : A →+* A') {Φ : A⸨X⸩ → A⸨X⸩} {Ψ : A'⸨X⸩ → A'⸨X⸩}
    (h : ∀ z, Ψ (z.map ρ) = (Φ z).map ρ) (S : Finset ℕ) :
    (C.map ρ).gapMinorDet Ψ S = ρ (C.gapMinorDet Φ S) := by
  unfold SaturatedFiltration.gapMinorDet
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [SaturatedFiltration.map, h, RingHom.mapMatrix_apply, HahnSeries.map_coeff]

private theorem aeval_rename_eq {κ V R : Type} [CommRing R] (γ : κ → A) (e : κ → V) (v : V → R)
    (φ : A →+* R) (h : ∀ k, φ (γ k) = v (e k)) (Q : MvPolynomial κ ℤ) :
    aeval v (rename e Q) = φ (aeval γ Q) := by
  rw [aeval_rename]
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, aeval_X, Function.comp_apply, hp, h]

private theorem right_inverse_unique {a x y : A} (hx : a * x = 1) (hy : a * y = 1) : x = y := by
  calc x = x * (a * y) := by rw [hy, mul_one]
    _ = (a * x) * y := by ring
    _ = y := by rw [hx, one_mul]

private theorem isUnit_two_mul_natCast (hg : 0 < g) {t : A} (ht : (small g : A) * t = 1) :
    IsUnit ((2 * g : ℕ) : A) := by
  have hle : 2 * g ≤ (4 * g + 2) ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (4 * g + 2))
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (by omega : 0 < 2 * g) hle
  have hu : IsUnit ((small g : ℕ) : A) := ⟨⟨_, t, ht, by rw [mul_comm]; exact ht⟩, rfl⟩
  rw [small, hk, Nat.cast_mul] at hu
  exact isUnit_of_mul_isUnit_left hu

private theorem gap_sup_lt_two_genus (hg : 0 < g) {S : Finset ℕ} (hS : IsGapSet g S) : S.sup id < 2 * g :=
  (Finset.sup_lt_iff (by simp; omega)).2 fun i hi => (hS.2 i hi).2

private theorem aeval_surjective_localization_away {σ V L : Type} [CommRing L] [Algebra A L] {δ : σ → A} (m : A)
    [IsLocalization.Away m L] (h : Function.Surjective (aeval δ : MvPolynomial σ ℤ → A)) (γ : V → L) (e : σ → V)
    (i : V) (he : ∀ k, γ (e k) = algebraMap A L (δ k)) (hi : γ i = IsLocalization.Away.invSelf m) :
    Function.Surjective (aeval γ : MvPolynomial V ℤ → L) := by
  have key : ∀ q : MvPolynomial σ ℤ, aeval (γ ∘ e) q = algebraMap A L (aeval δ q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p k hp => simp only [map_mul, aeval_X, Function.comp_apply, hp, he]
  intro z
  obtain ⟨n, a, hz⟩ := IsLocalization.Away.surj m z
  obtain ⟨q, rfl⟩ := h a
  refine ⟨rename e q * X i ^ n, ?_⟩
  rw [map_mul, map_pow, aeval_rename, aeval_X, hi, key, ← hz]
  try simp only [map_pow]
  rw [mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]

end Maps

theorem assemble_translated_evaluator : BasisChangeEquationStep := by
  intro cells baseEstimates hSeries actionEstimates series_action_bound series_action_aux g N S₀ co hg hSZero hSelection hrange S hS
  obtain ⟨U, _, t, eqFamily, ht, hCData, hFamilySpec, hsurj, huniv, hBounded⟩ := actionEstimates g N S₀ co hg hSZero hrange
  have order_zero_constant_coeff := cells.order_zero_constant_coeff
  let ιB : U →+* MvPolynomial (Fin (2 * g)) U := MvPolynomial.C
  let mappedFamily := eqFamily.map ιB
  have hCB : mappedFamily.IsStandard := BaseChange.isStandard_map2 ιB hCData
  have hSmallInv : (small g : MvPolynomial (Fin (2 * g)) U) * ιB t = 1 := by
    rw [← map_natCast ιB, ← map_mul, ht, map_one]
  have hMonicSubst : IsMonicPole (2 * g) (mappedFamily.subst_computed_inputs (X : Fin (2 * g) → MvPolynomial (Fin (2 * g)) U)) :=
    DerivativeDiscriminantWitnesses.is_monic_pole_subst_computed_inputs hCB le_rfl _
  obtain ⟨rootMap, ⟨hRootEval, hRootSpec⟩, -⟩ := order_zero_constant_coeff.root _ (2 * g) (mappedFamily.subst_computed_inputs X) (by omega) (isUnit_two_mul_natCast hg hSmallInv) hMonicSubst
  obtain ⟨m0, hm0⟩ : ∃ m, m = mappedFamily.gapMinorDet rootMap S := ⟨_, rfl⟩
  let lam : MvPolynomial (Fin (2 * g)) U →+* Localization.Away m0 := algebraMap _ _
  let mappedBox := mappedFamily.map lam
  have hMappedProp : mappedBox.IsStandard := BaseChange.isStandard_map2 lam hCB
  have hSmallMulInv2 : (small g : Localization.Away m0) * lam (ιB t) = 1 := by
    rw [← map_natCast lam, ← map_mul, hSmallInv, map_one]
  have hSubstMap3 : mappedBox.subst_computed_inputs (lam ∘ X) = (mappedFamily.subst_computed_inputs X).map lam := substComputed_map2 mappedFamily lam X
  obtain ⟨root2, ⟨hRootSpec2, hRootAux9⟩, -⟩ := order_zero_constant_coeff.root _ (2 * g) (mappedBox.subst_computed_inputs (lam ∘ X)) (by omega)
    (isUnit_two_mul_natCast hg hSmallMulInv2) (DerivativeDiscriminantWitnesses.is_monic_pole_subst_computed_inputs hMappedProp le_rfl _)
  have hRootMapCompat : ∀ z, root2 (z.map lam) = (rootMap z).map lam :=
    normalizingAuto_map order_zero_constant_coeff lam (by omega) (isUnit_two_mul_natCast hg hSmallInv) hMonicSubst hRootEval hRootSpec hRootSpec2 (by rw [← hSubstMap3]; exact hRootAux9)
  have hRootEval2 : mappedBox.gapMinorDet root2 S = lam m0 := by
    rw [gap_minor_det_map2 mappedFamily lam hRootMapCompat S]
    congr 1
    exact hm0.symm
  obtain ⟨C', hC', hMoveSpec2, hMoveResult⟩ := (order_zero_constant_coeff.move _ g mappedBox 1 root2 S hMappedProp hRootSpec2 hS).1
    (by rw [hRootEval2]; exact IsLocalization.Away.algebraMap_isUnit m0)
  let γ₀ : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → MvPolynomial (Fin (2 * g)) U :=
    Sum.elim (fun p => ιB (eqFamily.coordValue3 co p)) (Sum.elim X fun _ => ιB t)
  have hSurj : Function.Surjective (aeval γ₀ : MvPolynomial _ ℤ → MvPolynomial (Fin (2 * g)) U) := by
    refine PolynomialGenerators.aeval_surjective_of_extension γ₀
      (Sum.elim (fun o : Option (Fin N) => o.elim (Sum.inr (Sum.inr 0)) Sum.inl) fun h => Sum.inr (Sum.inl h)) ?_
      (PolynomialGenerators.aeval_surjective_adjoin_variables (W := Fin (2 * g)) hsurj)
    funext x
    rcases x with (_ | p) | h <;> rfl
  let γ₁ : Fin N ⊕ Fin (2 * g) ⊕ Fin 2 → Localization.Away m0 :=
    Sum.elim (fun p => lam (ιB (eqFamily.coordValue3 co p)))
      (Sum.elim (fun h => lam (X h)) ![lam (ιB t), IsLocalization.Away.invSelf (S := Localization.Away m0) m0])
  have hGammaLift2 := aeval_surjective_localization_away (L := Localization.Away m0) m0 hSurj γ₁
    (Sum.elim Sum.inl (Sum.elim (fun h => Sum.inr (Sum.inl h)) fun _ => Sum.inr (Sum.inr 0)) :
      Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → Fin N ⊕ Fin (2 * g) ⊕ Fin 2) (Sum.inr (Sum.inr 1))
    (fun k => by
      rcases k with p | h | i
      · rfl
      · rfl
      · rw [Fin.fin_one_eq_zero i]; rfl) rfl
  obtain ⟨originData, hAdjusted, hGammaProp, hCoeffBound⟩ := baseEstimates.1 _ _ γ₀ hSurj
  obtain ⟨ν₁, hν₁, hNuAdjusted, hLiftSpec⟩ := baseEstimates.1 _ _ γ₁ hGammaLift2
  have hfB := hBounded _ ιB originData hAdjusted (hGammaProp (Sum.inr (Sum.inr 0))) (fun p => hGammaProp (Sum.inl p))
  have hNuFamily : ∀ j, HasBoundedCoeffs ν₁ (ex^[20 * (g + j + 1)] g) (mappedBox.f j) :=
    hBounded _ (lam.comp ιB) ν₁ hν₁ (hNuAdjusted (Sum.inr (Sum.inr 0))) (fun p => hNuAdjusted (Sum.inl p))
  obtain ⟨coeffWitness, hLocalizationSpec, hCoeffEq⟩ := hCoeffBound m0 _ (hm0 ▸ gap_minor_det_seminorm_bound hSeries series_action_bound originData hAdjusted hg hCB hSmallInv
    (hGammaProp (Sum.inr (Sum.inr 0))) X (fun h => hGammaProp (Sum.inr (Sum.inl h))) hfB hRootEval hRootSpec S)
  have hw : mappedBox.gapMinorDet root2 C'.order_nonpos_and_gap_encard_eq * IsLocalization.Away.invSelf (S := Localization.Away m0) m0 = 1 := by
    rw [hMoveSpec2, hRootEval2, IsLocalization.Away.mul_invSelf]
  obtain ⟨hResult, hcoeff⟩ := changed_filtration_coeff_bounds hSeries series_action_bound series_action_aux ν₁ hν₁ hg hMappedProp hC' hSmallMulInv2
    (hNuAdjusted (Sum.inr (Sum.inr 0))) (lam ∘ X) (fun h => hNuAdjusted (Sum.inr (Sum.inl h))) hNuFamily hRootSpec2 hRootAux9 hMoveResult hw
    (hNuAdjusted (Sum.inr (Sum.inr 1)))
  obtain ⟨liftWitness, hWitnessSpec11, hLiftEq⟩ := hLiftSpec _ _ hResult
  have htop : C'.top < 2 * g := by
    simpa [SaturatedFiltration.top, hMoveSpec2] using gap_sup_lt_two_genus hg hS
  choose coeffPolys2 hPolyBound11 hQe using fun h : Fin (2 * g) =>
    hLiftSpec ((C'.f (C'.top + 2 * g - h)).coeff (-(C'.top : ℤ))) _ (hcoeff _ (by omega) _ (by
      have : (0 : ℤ) ≤ ((4 * g + 2) ^ 2 : ℤ) := by positivity
      omega))
  have hCoMem : ∀ p, co p ∈ coordinateBox g := fun p => by
    have : co p ∈ Set.range co := ⟨p, rfl⟩
    rw [hrange] at this
    exact this
  choose polys7 hParamPolyBound hQz using fun p : Fin N =>
    hLiftSpec (C'.coordValue3 co p) _ (by
      have hp := hCoMem p
      simp only [coordinateBox, Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp
      exact hcoeff _ (by omega) _ (by omega))
  let tailIndex : Fin 3 → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) := fun k => Sum.inr (Sum.inr (Fin.natAdd (2 * g) k))
  let headIndex : Fin (2 * g) → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) := fun h => Sum.inr (Sum.inr (Fin.castAdd 3 h))
  let e₀ : Fin N ⊕ Fin (2 * g) ⊕ Fin 1 → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) :=
    Sum.elim Sum.inl (Sum.elim headIndex fun _ => tailIndex 0)
  let e₁ : Fin N ⊕ Fin (2 * g) ⊕ Fin 2 → Fin N ⊕ Fin N ⊕ Fin (2 * g + 3) :=
    Sum.elim Sum.inl (Sum.elim headIndex fun i => tailIndex (Fin.castSucc i))
  have he₀ : Function.Injective e₀ := by
    rintro (p | h | i) (p' | h' | i') hh <;> simp [e₀, headIndex, tailIndex, Fin.ext_iff] at hh ⊢ <;> omega
  have he₁ : Function.Injective e₁ := by
    rintro (p | h | i) (p' | h' | i') hh <;> simp [e₁, headIndex, tailIndex, Fin.ext_iff] at hh ⊢ <;> omega
  let E : Fin 3 ⊕ Fin (2 * g) ⊕ Fin (2 * g) ⊕ Fin N → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ :=
    Sum.elim ![((small g : ℕ) : MvPolynomial _ ℤ) * X (tailIndex 0) - 1, rename e₀ coeffWitness * X (tailIndex 1) - 1,
        rename e₁ liftWitness * X (tailIndex 2) - 1]
      (Sum.elim (fun h => if h.1 ∈ S₀ then X (headIndex h) else 0)
        (Sum.elim (fun h => if h.1 ∉ S then rename e₁ (coeffPolys2 h) else 0)
          fun p => X (Sum.inr (Sum.inl p)) - rename e₁ (polys7 p)))
  have hL2 : 2 ≤ ex^[109 * g + 68] g :=
    le_trans (by omega) (LinearIterationBounds.genus_eighth_pow_add_two_le_iterate g (k := 109 * g + 68) (by omega))
  have hSmallLe : small g ≤ 2 ^ (ex^[109 * g + 68] g + 1) := by
    have h1 := LinearIterationBounds.twice_small_add_one_le_pow_iterate g (k := 2) le_rfl
    have h2 : ex^[2] g ≤ ex^[109 * g + 68] g := LinearIterationBounds.monotone_iterate_ex2 g (by omega)
    have h3 : 2 ^ ex^[2] g ≤ 2 ^ (ex^[109 * g + 68] g + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hEBound : ∀ j, Bounded2 (ex^[109 * g + 68] g + 3) (E j) := by
    rintro (k | h | h | p)
    · fin_cases k
      · exact bounded_nat_mul_X_sub_one hSmallLe _
      · exact bounded_mul_X_sub_one2 (bounded_rename55 he₀ hLocalizationSpec) _
      · exact bounded_mul_X_sub_one2 (bounded_rename55 he₁ hWitnessSpec11) _
    · show Bounded2 _ (if h.1 ∈ S₀ then X (headIndex h) else 0)
      split_ifs
      · exact bounded_X (by omega) _
      · exact bounded_zero _
    · show Bounded2 _ (if h.1 ∉ S then rename e₁ (coeffPolys2 h) else 0)
      split_ifs
      all_goals first
        | exact bounded_zero _
        | exact bounded_mono221 (s := ex^[109 * g + 68] g + 1) (by omega) (bounded_rename55 he₁ (hPolyBound11 h))
    · exact bounded_mono221 (by omega) (bounded_X_sub (bounded_rename55 he₁ (hParamPolyBound p)) _)
  have hExLe : ex^[109 * g + 68] g + 3 ≤ genusBound2 g := by
    have h1 := LinearIterationBounds.two_mul_add_one_le_ex (ex^[109 * g + 68] g)
    have h2 : ex (ex^[109 * g + 68] g) = ex^[109 * g + 69] g := (Function.iterate_succ_apply' ex _ g).symm
    have h3 := LinearIterationBounds.iterate_lt_bound_of_linear_count (g := g) (k := 109 * g + 69) (by omega)
    omega
  obtain ⟨P, hPb, hP⟩ := exists_bounded_equations_card (coordinate_variable_card_bound co hSelection hrange) E hEBound
  refine ⟨P, fun i => bounded_mono221 hExLe (hPb i), ?_⟩
  intro L R _ _ _ ρ C hC z b
  have hvu : ∀ (u : Fin 3 → R) (k : Fin 3), Sum.elim (ρ ∘ C.coordValue3 co) (Sum.elim z (Fin.append b u)) (tailIndex k) = u k :=
    fun u k => by simp [tailIndex]
  have hvb : ∀ (u : Fin 3 → R) (h : Fin (2 * g)),
      Sum.elim (ρ ∘ C.coordValue3 co) (Sum.elim z (Fin.append b u)) (headIndex h) = b h := fun u h => by simp [headIndex]
  have hE : ∀ u : Fin 3 → R, (∀ j, aeval (Sum.elim (ρ ∘ C.coordValue3 co) (Sum.elim z (Fin.append b u))) (E j) = 0) ↔
      ((small g : R) * u 0 = 1 ∧
        aeval (Sum.elim (ρ ∘ C.coordValue3 co) (Sum.elim z (Fin.append b u))) (rename e₀ coeffWitness) * u 1 = 1 ∧
        aeval (Sum.elim (ρ ∘ C.coordValue3 co) (Sum.elim z (Fin.append b u))) (rename e₁ liftWitness) * u 2 = 1) ∧
      (∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0) ∧
      (∀ h : Fin (2 * g), h.1 ∉ S →
        aeval (Sum.elim (ρ ∘ C.coordValue3 co) (Sum.elim z (Fin.append b u))) (rename e₁ (coeffPolys2 h)) = 0) ∧
      ∀ p, z p = aeval (Sum.elim (ρ ∘ C.coordValue3 co) (Sum.elim z (Fin.append b u))) (rename e₁ (polys7 p)) := by
    intro u
    constructor
    · intro H
      refine ⟨⟨?_, ?_, ?_⟩, fun h hh => ?_, fun h hh => ?_, fun p => ?_⟩
      · have := H (Sum.inl 0)
        simpa [E, hvu, sub_eq_zero] using this
      · have := H (Sum.inl 1)
        simpa [E, hvu, sub_eq_zero] using this
      · have := H (Sum.inl 2)
        simpa [E, hvu, sub_eq_zero] using this
      · have := H (Sum.inr (Sum.inl h))
        simpa [E, hh, hvb] using this
      · have := H (Sum.inr (Sum.inr (Sum.inl h)))
        simpa [E, hh] using this
      · have := H (Sum.inr (Sum.inr (Sum.inr p)))
        simpa [E, sub_eq_zero] using this
    · rintro ⟨⟨h0, h1, h2⟩, hbZero10, heq, hz⟩ (k | h | h | p)
      · fin_cases k
        · simp [E, hvu, h0]
        · simp [E, hvu, h1]
        · simp [E, hvu, h2]
      · by_cases hh : h.1 ∈ S₀
        · simp [E, hh, hvb, hbZero10 h hh]
        · simp [E, hh]
      · by_cases hh : h.1 ∈ S
        · simp [E, hh]
        · simp [E, hh, heq h hh]
      · simp [E, ← hz p]
  obtain ⟨σ, hσ⟩ := huniv L C (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)) hC.1 hC.2.2.1 hC.2.2.2
  let restrictHom : MvPolynomial (Fin (2 * g)) U →+* R := MvPolynomial.eval₂Hom (ρ.comp σ) b
  have hRestrictC : ∀ a, restrictHom (ιB a) = ρ (σ a) := fun a => MvPolynomial.eval₂Hom_C _ _ _
  have hRestrictX : ∀ h, restrictHom (X h) = b h := fun h => MvPolynomial.eval₂Hom_X' _ _ _
  have hSmallMulInv : (small g : R) * ρ (σ t) = 1 := by
    rw [← map_natCast ρ, ← map_mul, ← map_natCast σ, ← map_mul, ht, map_one, map_one]
  have hSmallUnit : IsUnit (small g : R) := ⟨⟨_, _, hSmallMulInv, by rw [mul_comm]; exact hSmallMulInv⟩, rfl⟩
  have hMapEq : C.map ρ = mappedFamily.map restrictHom := by
    rw [← hσ, map_map6, map_map6]
    congr 1
    exact RingHom.ext fun a => (hRestrictC a).symm
  have hMapBaseChange : (C.map ρ).IsStandard := BaseChange.isStandard_map2 ρ hC.1
  have hMappedSetEq : (C.map ρ).order_nonpos_and_gap_encard_eq = S₀ := hC.2.2.2
  have hGammaEval : ∀ u : Fin 3 → R, u 0 = ρ (σ t) →
      ∀ k, restrictHom (γ₀ k) = Sum.elim (ρ ∘ C.coordValue3 co) (Sum.elim z (Fin.append b u)) (e₀ k) := by
    intro u hu
    rintro (p | h | i)
    · show restrictHom (ιB _) = ρ (C.coordValue3 co p)
      rw [hRestrictC, ← hσ, coordValue_map]
    · show restrictHom (X h) = Sum.elim (ρ ∘ C.coordValue3 co) (Sum.elim z (Fin.append b u)) (headIndex h)
      rw [hRestrictX, hvb]
    · show restrictHom (ιB t) = Sum.elim (ρ ∘ C.coordValue3 co) (Sum.elim z (Fin.append b u)) (tailIndex 0)
      rw [hRestrictC, hvu, hu]
  have hEvalWithInv : ∀ u : Fin 3 → R, u 0 = ρ (σ t) → ∀ hm : IsUnit (restrictHom m0), restrictHom m0 * u 1 = 1 →
      ∀ k, IsLocalization.Away.lift m0 hm (γ₁ k) =
        Sum.elim (ρ ∘ C.coordValue3 co) (Sum.elim z (Fin.append b u)) (e₁ k) := by
    intro u hu hm h1
    have hψ : ∀ a, IsLocalization.Away.lift m0 hm (lam a) = restrictHom a := IsLocalization.Away.lift_eq m0 hm
    rintro (p | h | i)
    · show IsLocalization.Away.lift m0 hm (lam (ιB _)) = ρ (C.coordValue3 co p)
      rw [hψ, hRestrictC, ← hσ, coordValue_map]
    · show IsLocalization.Away.lift m0 hm (lam (X h)) =
        Sum.elim (ρ ∘ C.coordValue3 co) (Sum.elim z (Fin.append b u)) (headIndex h)
      rw [hψ, hRestrictX, hvb]
    · fin_cases i
      · show IsLocalization.Away.lift m0 hm (lam (ιB t)) =
          Sum.elim (ρ ∘ C.coordValue3 co) (Sum.elim z (Fin.append b u)) (tailIndex 0)
        rw [hψ, hRestrictC, hvu, hu]
      · show IsLocalization.Away.lift m0 hm (IsLocalization.Away.invSelf (S := Localization.Away m0) m0) =
          Sum.elim (ρ ∘ C.coordValue3 co) (Sum.elim z (Fin.append b u)) (tailIndex 1)
        rw [hvu]
        refine right_inverse_unique (a := restrictHom m0) ?_ (by simpa using h1)
        rw [← hψ m0, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have hEvalOfVanishing : ∀ hm : IsUnit (restrictHom m0), (∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0) →
      (C.map ρ).IsNormalizedBasisChange S b (C'.map (IsLocalization.Away.lift m0 hm)) := by
    intro hm hbZero10
    have hMapLift : C.map ρ = mappedBox.map (IsLocalization.Away.lift m0 hm) := by
      rw [hMapEq, map_map6]
      exact congrArg mappedFamily.map (IsLocalization.Away.lift_comp (S := Localization.Away m0) m0 hm).symm
    have hbEq : b = IsLocalization.Away.lift m0 hm ∘ (lam ∘ X) := funext fun h => by
      simp only [Function.comp_apply]
      rw [IsLocalization.Away.lift_eq, hRestrictX]
    obtain ⟨Φ', hLeadingAuto, hcomm⟩ := (((order_zero_constant_coeff.base2 _).2 1).2 root2 hRootSpec2).2.2.1 R (IsLocalization.Away.lift m0 hm)
    have hiso := BaseChange.equivariant_basis_change_map (IsLocalization.Away.lift m0 hm) hMoveResult hLeadingAuto hcomm
    rw [map_one] at hLeadingAuto hiso
    refine ⟨fun h hh => hbZero10 h (hMappedSetEq ▸ hh), BaseChange.isStandard_map2 _ hC', hMoveSpec2, Φ', by rw [hMapLift]; exact hiso, ?_⟩
    rw [hMapLift, hbEq, substComputed_map2, hcomm, hRootAux9, BaseChange.map_single2, map_one]
  have normal : ∀ hm : IsUnit (restrictHom m0), (∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0) →
      (∀ h : Fin (2 * g), h.1 ∉ S →
        IsLocalization.Away.lift m0 hm ((C'.f (C'.top + 2 * g - h)).coeff (-(C'.top : ℤ))) = 0) →
      (C'.map (IsLocalization.Away.lift m0 hm)).MatchedGenerated := by
    intro hm hbZero10 heq
    refine ⟨((cells.hSeriesAux2 R g (C.map ρ) hg hSmallUnit hMapBaseChange).1 S b _ (hEvalOfVanishing hm hbZero10)).1, fun h hh hnot => ?_⟩
    exact heq ⟨h, hh⟩ (by simpa [SaturatedFiltration.map, hMoveSpec2] using hnot)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨D, hD, hDz⟩
    have hbZero10 : ∀ h : Fin (2 * g), h.1 ∈ S₀ → b h = 0 := fun h hh => hD.1.1 h (hMappedSetEq.symm ▸ hh)
    obtain ⟨-, hDSpec, hKey, rootMap3, hDAux, hDResult⟩ := hD.1
    obtain ⟨rootR, hRootRSpec, hRootBaseChange⟩ := (((order_zero_constant_coeff.base2 _).2 1).2 rootMap hRootEval).2.2.1 R restrictHom
    rw [map_one] at hRootRSpec
    have hMappedSubstEq : (C.map ρ).subst_computed_inputs b = (mappedFamily.subst_computed_inputs X).map restrictHom := by
      rw [hMapEq, ← substComputed_map2]
      congr 1
      exact funext fun h => (hRestrictX h).symm
    have hSubstProp : IsMonicPole (2 * g) ((C.map ρ).subst_computed_inputs b) := DerivativeDiscriminantWitnesses.is_monic_pole_subst_computed_inputs hMapBaseChange le_rfl b
    have hRootEq : rootMap3 = rootR := (order_zero_constant_coeff.root R (2 * g) _ (by omega) (isUnit_two_mul_natCast hg hSmallMulInv) hSubstProp).unique
      ⟨hDAux.1, hDResult⟩ ⟨hRootRSpec, by rw [hMappedSubstEq, hRootBaseChange, hRootSpec, BaseChange.map_single2, map_one]⟩
    have hm : IsUnit (restrictHom m0) := by
      have hu := (order_zero_constant_coeff.move R g (C.map ρ) 1 rootMap3 S hMapBaseChange hDAux.1 hS).2 ⟨D, hDSpec, hKey, hDAux⟩
      rw [hRootEq, hMapEq, gap_minor_det_map2 mappedFamily restrictHom hRootBaseChange S, ← hm0] at hu
      exact hu
    have hDEq : D = C'.map (IsLocalization.Away.lift m0 hm) :=
      ((cells.hSeriesAux2 R g (C.map ρ) hg hSmallUnit hMapBaseChange).1 S b _ (hEvalOfVanishing hm hbZero10)).2.1 D hD.1
    let u : Fin 3 → R := ![ρ (σ t), ↑hm.unit⁻¹, ↑hD.2.2.unit⁻¹]
    have hu0 : u 0 = ρ (σ t) := rfl
    have h1 : restrictHom m0 * u 1 = 1 := hm.mul_val_inv
    refine ⟨u, fun i => ?_⟩
    revert i
    rw [hP R]
    refine (hE u).2 ⟨⟨hSmallMulInv, ?_, ?_⟩, hbZero10, fun h hh => ?_, fun p => ?_⟩
    · rw [aeval_rename_eq γ₀ e₀ _ restrictHom (hGammaEval u hu0) coeffWitness, hCoeffEq]
      exact h1
    · rw [aeval_rename_eq γ₁ e₁ _ _ (hEvalWithInv u hu0 hm h1) liftWitness, hLiftEq, ← BaseChange.binaryValuesInput_map, ← hDEq]
      exact hD.2.2.mul_val_inv
    · rw [aeval_rename_eq γ₁ e₁ _ _ (hEvalWithInv u hu0 hm h1) (coeffPolys2 h), hQe h]
      have := hD.2.1.2 h.1 h.2 (by rw [hKey]; exact hh)
      rw [hDEq] at this
      exact this
    · rw [aeval_rename_eq γ₁ e₁ _ _ (hEvalWithInv u hu0 hm h1) (polys7 p), hQz p, ← coordValue_map, ← hDEq, hDz]
  · rintro ⟨u, hu⟩
    rw [hP R] at hu
    obtain ⟨⟨h0, h1, h2⟩, hbZero10, heq, hz⟩ := (hE u).1 hu
    have hu0 : u 0 = ρ (σ t) := right_inverse_unique h0 hSmallMulInv
    rw [aeval_rename_eq γ₀ e₀ _ restrictHom (hGammaEval u hu0) coeffWitness, hCoeffEq] at h1
    have hm : IsUnit (restrictHom m0) := ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
    rw [aeval_rename_eq γ₁ e₁ _ _ (hEvalWithInv u hu0 hm h1) liftWitness, hLiftEq] at h2
    refine ⟨C'.map (IsLocalization.Away.lift m0 hm), ⟨hEvalOfVanishing hm hbZero10, normal hm hbZero10 fun h hh => ?_, ?_⟩, ?_⟩
    · have := heq h hh
      rwa [aeval_rename_eq γ₁ e₁ _ _ (hEvalWithInv u hu0 hm h1) (coeffPolys2 h), hQe h] at this
    · rw [BaseChange.binaryValuesInput_map]
      exact ⟨⟨_, _, h2, by rw [mul_comm]; exact h2⟩, rfl⟩
    · funext p
      rw [coordValue_map, ← hQz p, ← aeval_rename_eq γ₁ e₁ _ _ (hEvalWithInv u hu0 hm h1) (polys7 p), ← hz p]
  · intro u hu u' hu'
    simp only [Set.mem_ofPred_eq] at hu hu'
    rw [hP R] at hu hu'
    obtain ⟨⟨h0, h1, h2⟩, -⟩ := (hE u).1 hu
    obtain ⟨⟨hUComp, hUSecond, h2'⟩, -⟩ := (hE u').1 hu'
    have hu0 : u 0 = ρ (σ t) := right_inverse_unique h0 hSmallMulInv
    have huPrimeZero : u' 0 = ρ (σ t) := right_inverse_unique hUComp hSmallMulInv
    rw [aeval_rename_eq γ₀ e₀ _ restrictHom (hGammaEval u hu0) coeffWitness, hCoeffEq] at h1
    rw [aeval_rename_eq γ₀ e₀ _ restrictHom (hGammaEval u' huPrimeZero) coeffWitness, hCoeffEq] at hUSecond
    have hm : IsUnit (restrictHom m0) := ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
    rw [aeval_rename_eq γ₁ e₁ _ _ (hEvalWithInv u hu0 hm h1) liftWitness, hLiftEq] at h2
    rw [aeval_rename_eq γ₁ e₁ _ _ (hEvalWithInv u' huPrimeZero hm hUSecond) liftWitness, hLiftEq] at h2'
    funext k
    fin_cases k
    · exact hu0.trans huPrimeZero.symm
    · exact right_inverse_unique h1 hUSecond
    · exact right_inverse_unique h2 h2'

end ArithmeticCore.MilnorWood2.Genus2.HasUniversalTranslatedEvaluator
