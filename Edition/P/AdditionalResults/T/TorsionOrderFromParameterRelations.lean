/- Reading edition
Combines extension degree and valuation estimates with polynomial relations of degree at
most M for three isogeny parameters to bound the torsion order by 16M⁹.
-/

import Mathlib
import P.AdditionalResults.L.LegendreSubgroupBaseChange
import P.AdditionalResults.A.AdaptedValuationsAndPolynomialDegrees
import P.AdditionalResults.L.LegendrePointFieldEmbedding
import P.AdditionalResults.L.LegendreTorsionValuationEstimate
import P.AdditionalResults.L.LegendreValuationSubgroupBound
import P.AdditionalResults.L.LegendreSubgroupProductSumIdentity
import P.AdditionalResults.L.LegendreSubgroupProductArithmetic
import P.AdditionalResults.S.SubgroupCoordinateResultsAssembly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.L.TaylorSeriesOrderBound

open Polynomial IntermediateField WeierstrassCurve.Affine

noncomputable section

section filtrationScore

theorem natDegree_aeval_const_X_le (G : MvPolynomial (Fin 2) ℚ) {K : Type} [Field K] [CharZero K] (c : K) :
    (MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G).natDegree ≤ G.totalDegree := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine (natDegree_mul_le).trans ?_
  have h1 : (algebraMap ℚ K[X] (G.coeff s)).natDegree = 0 := by
    rw [Polynomial.algebraMap_apply]; exact natDegree_C _
  have h2 : (Polynomial.C c ^ s 0 * X ^ s 1).natDegree ≤ s 1 := by
    rw [← C_pow]; exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
  have h3 := MvPolynomial.le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h3
  omega

theorem aeval_const_X_ne_zero (G : MvPolynomial (Fin 2) ℚ) (hG : G ≠ 0) {K : Type} [Field K] [CharZero K] (c : K)
    (hc : Transcendental ℚ c) : MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G ≠ 0 := by
  intro h
  apply hG
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  set g : ℚ[X] := MvPolynomial.aeval ![Polynomial.X, Polynomial.C (x 1)] G
  have e1 : Polynomial.aeval c g = MvPolynomial.aeval ![c, ((x 1 : ℚ) : K)] G := by
    rw [show Polynomial.aeval c g = (Polynomial.aeval c : ℚ[X] →ₐ[ℚ] K) g from rfl,
      MvPolynomial.comp_aeval_apply]
    have hf : (fun i => (Polynomial.aeval c : ℚ[X] →ₐ[ℚ] K) (![Polynomial.X, Polynomial.C (x 1)] i)) =
        ![c, ((x 1 : ℚ) : K)] := by
      funext i; fin_cases i <;> simp
    rw [hf]
  have e2 : MvPolynomial.aeval ![c, ((x 1 : ℚ) : K)] G =
      ((Polynomial.aeval ((x 1 : ℚ) : K)).restrictScalars ℚ : K[X] →ₐ[ℚ] K)
        (MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G) := by
    rw [MvPolynomial.comp_aeval_apply]
    have hf : (fun i => ((Polynomial.aeval ((x 1 : ℚ) : K)).restrictScalars ℚ : K[X] →ₐ[ℚ] K)
        (![Polynomial.C c, Polynomial.X] i)) = ![c, ((x 1 : ℚ) : K)] := by
      funext i; fin_cases i <;> simp
    rw [hf]
  have hg : Polynomial.aeval c g = 0 := by rw [e1, e2, h, map_zero]
  have hg0 : g = 0 := (transcendental_iff_injective.1 hc) (hg.trans (map_zero _).symm)
  have e3 : MvPolynomial.eval x G = (Polynomial.aeval (x 0) : ℚ[X] →ₐ[ℚ] ℚ) g := by
    rw [MvPolynomial.comp_aeval_apply]
    have hf : (fun i => (Polynomial.aeval (x 0) : ℚ[X] →ₐ[ℚ] ℚ) (![Polynomial.X, Polynomial.C (x 1)] i)) =
        x := by
      funext i; fin_cases i <;> simp
    rw [hf]; rfl
  rw [e3, hg0, map_zero]

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [Algebra F E]

theorem adjoin_gen_transcendental_rat {l : E} (hl : Transcendental F l) : Transcendental ℚ (AdjoinSimple.gen F l) := by
  intro h
  apply hl
  have h1 : IsAlgebraic ℚ l := by
    have := h.algHom (IsScalarTower.toAlgHom ℚ F⟮l⟯ E)
    simpa [AdjoinSimple.coe_gen] using this
  exact h1.tower_top F

theorem integral_and_finrank_le_totalDegree {l : E} (hl : Transcendental F l) (G : MvPolynomial (Fin 2) ℚ) (hG : G ≠ 0)
    (v : E) (hWitness : MvPolynomial.aeval ![l, v] G = 0) :
    IsIntegral F⟮l⟯ v ∧ Module.finrank F⟮l⟯ F⟮l⟯⟮v⟯ ≤ G.totalDegree := by
  set H : F⟮l⟯[X] := MvPolynomial.aeval ![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X] G
  have hHNonneg : H ≠ 0 := aeval_const_X_ne_zero G hG _ (adjoin_gen_transcendental_rat hl)
  have hVecAux : Polynomial.aeval v H = 0 := by
    have := MvPolynomial.comp_aeval_apply (![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X])
      ((Polynomial.aeval v : F⟮l⟯[X] →ₐ[F⟮l⟯] E).restrictScalars ℚ) G
    have hf : (fun i => ((Polynomial.aeval v : F⟮l⟯[X] →ₐ[F⟮l⟯] E).restrictScalars ℚ)
        (![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X] i)) = ![l, v] := by
      funext i; fin_cases i <;> simp [AdjoinSimple.coe_gen]
    rw [hf] at this
    rw [← hWitness, ← this]; rfl
  have hint : IsIntegral F⟮l⟯ v := (show IsAlgebraic F⟮l⟯ v from ⟨H, hHNonneg, hVecAux⟩).isIntegral
  refine ⟨hint, ?_⟩
  rw [IntermediateField.adjoin.finrank hint]
  exact (natDegree_le_of_dvd (minpoly.dvd _ _ hVecAux) hHNonneg).trans (natDegree_aeval_const_X_le G _)

end filtrationScore

section Int

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [DecidableEq E] [Algebra F E]

theorem valuation_base_ne_zero_eq_one (V : ValuationSubring E) (hF : ∀ c : F, algebraMap F E c ∈ V) (c : F) (hc : c ≠ 0) :
    V.valuation (algebraMap F E c) = 1 := by
  have h1 := (V.valuation_le_one_iff _).2 (hF c)
  have h2 := (V.valuation_le_one_iff _).2 (hF c⁻¹)
  have hm : V.valuation (algebraMap F E c) * V.valuation (algebraMap F E c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  exact le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)

theorem torsion_pointX_valuation_le (V : ValuationSubring E) (hF : ∀ c : F, algebraMap F E c ∈ V) {l : E} (hLowerBound : l ≠ 0)
    (hLamBound2 : l ≠ 1) (T : (CellSide l).toAffine.Point) (n : ℕ) (hn : 0 < n) (hnScale : n • T = 0) (hT : T ≠ 0) :
    V.valuation (xc T) ≤ max 1 (V.valuation l) := by
  have h := CyclicIsogenyBounds.C.torsion_x_valuation_bound E V.ValueGroup V.valuation l hLowerBound hLamBound2 T n hn hnScale hT
  have hn1 : V.valuation (n : E) = 1 := by
    have := valuation_base_ne_zero_eq_one V hF (n : F) (by exact_mod_cast hn.ne')
    simpa using this
  rwa [hn1, one_pow, mul_one] at h

theorem mem_pow_three (V : ValuationSubring E) {l : E} (hlBound5 : l ∈ V) (T : (CellSide l).toAffine.Point)
    (hx : xc T ∈ V) : CyclicIsogenyBounds.V.hInvLogMulLe T ∈ V := by
  cases T with
  | zero => exact V.zero_mem
  | some x y h =>
    have heq := h.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [CellSide, alpha_vanishes_on_grade_two, zero_mul, add_zero] at heq
    have hxV : x ∈ V := hx
    have hy2 : y ^ 2 ∈ V := by
      rw [heq]
      exact add_mem (add_mem (pow_mem hxV 3) (mul_mem (neg_mem (add_mem (one_mem V) hlBound5))
        (pow_mem hxV 2))) (mul_mem hlBound5 hxV)
    have hWitness := (V.valuation_le_one_iff _).2 hy2
    rw [map_pow] at hWitness
    exact (V.valuation_le_one_iff _).1 (pow_le_one_iff_of_nonneg zero_le (by norm_num) |>.1 hWitness)

end Int

section Main

theorem finite_map_addSubgroup {G H : Type} [AddGroup G] [AddGroup H] (C : AddSubgroup G) [Finite C] (m : G →+ H) :
    Finite (C.map m) :=
  Finite.of_surjective (fun x : C => (⟨m x, AddSubgroup.mem_map_of_mem m x.2⟩ : C.map m))
    (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)

theorem subgroup_polynomials_eq_of_params {Ω : Type} [Field Ω] [CharZero Ω] [DecidableEq Ω] {l1 routing_lower_bound : Ω} (h : l1 = routing_lower_bound)
    (hLowerBound : routing_lower_bound ≠ 0) (hLamBound2 : routing_lower_bound ≠ 1) (C1 torsionSubgroup : AddSubgroup (CellSide l1).toAffine.Point) [Finite C1]
    (hPair2 : torsionSubgroup ≤ C1) (hMulLe17 : (CellSide routing_lower_bound).toAffine.Point) [Finite (AddSubgroup.zmultiples hMulLe17)]
    (torsionImage : AddSubgroup (CellSide routing_lower_bound).toAffine.Point) (hNondeg9 : torsionImage ≤ AddSubgroup.zmultiples hMulLe17)
    (hValEq : ord2 l1 C1 = ord2 routing_lower_bound (AddSubgroup.zmultiples hMulLe17))
    (hLogDerivativeEq : isVector_sum_elim l1 C1 = isVector_sum_elim routing_lower_bound (AddSubgroup.zmultiples hMulLe17))
    (hc : Nat.card torsionSubgroup = Nat.card torsionImage) :
    Lower2 l1 C1 = Lower2 routing_lower_bound (AddSubgroup.zmultiples hMulLe17) ∧ Lower2 l1 torsionSubgroup = Lower2 routing_lower_bound torsionImage := by
  subst h
  have hC := CyclicIsogenyBounds.V.subgroup_determined_by_data_proof Ω l1 hLowerBound hLamBound2 C1 (AddSubgroup.zmultiples hMulLe17) hValEq hLogDerivativeEq
  subst hC
  exact ⟨rfl, by rw [eq_of_card_eq_in_finite_cyclic hMulLe17 torsionSubgroup torsionImage hPair2 hNondeg9 hc]⟩

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [DecidableEq E] [Algebra F E]

theorem two_smul_zero_x_point {l : E} (hLowerBound : l ≠ 0) : 2 • falseTaggedIndex l hLowerBound = 0 := by
  have hneg : -falseTaggedIndex l hLowerBound = falseTaggedIndex l hLowerBound := by
    rw [falseTaggedIndex, Point.neg_some]
    congr 1
    simp [negY, CellSide]
  rw [two_nsmul]
  nth_rewrite 1 [← hneg]
  exact neg_add_cancel _

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem torsion_order_le_of_param_relations {l : E} (hl : Transcendental F l) (T : (CellSide l).toAffine.Point) (N M : ℕ)
    (hN : addOrderOf T = N) (hNBound : 0 < N) (hT0 : T ≠ 0)
    (hgen : IntermediateField.adjoin F {l, xc T, CyclicIsogenyBounds.V.hInvLogMulLe T} = ⊤)
    (hG : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧
      G.totalDegree ≤ M ∧ MvPolynomial.aeval ![l, isVector_sum_elim l (AddSubgroup.zmultiples T) i] G = 0) :
    N ≤ 16 * M ^ 9 := by
  classical
  have hLowerBound := transcendental_ne_zero3 hl
  have hLamBound2 := transcendental_ne_one hl
  set C := AddSubgroup.zmultiples T with hCEq
  have hTBound : N • T = 0 := hN ▸ addOrderOf_nsmul_eq_zero T
  haveI : Finite C :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, hNBound, hTBound⟩).finite_zmultiples
  have hEvalOrder : ord2 l C = N := by rw [ord2, Nat.card_zmultiples, hN]
  obtain ⟨G2, hGSq, hDistLe5, hVSpec3⟩ := hG 2 (by decide)
  obtain ⟨ValuationFieldModels, hGCube, hCubeLe2, hVal⟩ := hG 3 (by decide)
  obtain ⟨hTwoLeShift, hGFourth, hBoundAux3, hFourth2⟩ := hG 4 (by decide)
  obtain ⟨-, hf2⟩ := integral_and_finrank_le_totalDegree hl G2 hGSq _ hVSpec3
  obtain ⟨-, hDerivEq9⟩ := integral_and_finrank_le_totalDegree hl ValuationFieldModels hGCube _ hVal
  obtain ⟨-, hDecomp11⟩ := integral_and_finrank_le_totalDegree hl hTwoLeShift hGFourth _ hFourth2
  set slashAction2 : IntermediateField F⟮l⟯ E := F⟮l⟯⟮isVector_sum_elim l C 2⟯ ⊔ F⟮l⟯⟮isVector_sum_elim l C 3⟯ ⊔ F⟮l⟯⟮isVector_sum_elim l C 4⟯ with hFAux4
  have hδ : Module.finrank F⟮l⟯ slashAction2 ≤ M ^ 3 := by
    refine (IntermediateField.finrank_sup_le _ _).trans ?_
    refine (Nat.mul_le_mul_right _ (IntermediateField.finrank_sup_le _ _)).trans ?_
    calc _ ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul (hf2.trans hDistLe5) (hDerivEq9.trans hCubeLe2)) (hDecomp11.trans hBoundAux3)
      _ = M ^ 3 := by ring
  have hGenMem5 : l ∈ slashAction2 := by
    have := slashAction2.algebraMap_mem (AdjoinSimple.gen F l)
    simpa [AdjoinSimple.coe_gen] using this
  have hCoeffMem13 : ∀ i, isVector_sum_elim l C i ∈ slashAction2 := by
    intro i
    fin_cases i
    · simpa [isVector_sum_elim] using hGenMem5
    · simp only [isVector_sum_elim, a, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact div_mem (one_mem _) (mul_mem (mul_mem (ofNat_mem _ 2) hGenMem5) (sub_mem hGenMem5 (one_mem _)))
    · exact (le_sup_left.trans le_sup_left : F⟮l⟯⟮isVector_sum_elim l C 2⟯ ≤ slashAction2) (mem_adjoin_simple_self _ _)
    · exact (le_sup_right.trans le_sup_left : F⟮l⟯⟮isVector_sum_elim l C 3⟯ ≤ slashAction2) (mem_adjoin_simple_self _ _)
    · exact (le_sup_right : F⟮l⟯⟮isVector_sum_elim l C 4⟯ ≤ slashAction2) (mem_adjoin_simple_self _ _)
  have hxV : ∀ V : ValuationSubring E, (∀ c : F, algebraMap F E c ∈ V) → l ∈ V → xc T ∈ V := by
    intro V hF hlBound5
    have h := torsion_pointX_valuation_le V hF hLowerBound hLamBound2 T N hNBound hTBound hT0
    rw [max_eq_left ((V.valuation_le_one_iff l).2 hlBound5)] at h
    exact (V.valuation_le_one_iff _).1 h
  have hxI : IsIntegral F⟮l⟯ (xc T) := (isIntegral_of_valuation hxV).tower_top
  have hyI : IsIntegral F⟮l⟯ (CyclicIsogenyBounds.V.hInvLogMulLe T) :=
    (isIntegral_of_valuation fun V hF hlBound5 => mem_pow_three V hlBound5 T (hxV V hF hlBound5)).tower_top
  haveI hfin : FiniteDimensional F⟮l⟯ E := by
    have h1 : FiniteDimensional F⟮l⟯ (IntermediateField.adjoin F⟮l⟯ ({xc T, CyclicIsogenyBounds.V.hInvLogMulLe T} : Set E)) :=
      IntermediateField.finiteDimensional_adjoin (by
        intro x hx
        rcases hx with rfl | rfl
        · exact hxI
        · exact hyI)
    have h2 : IntermediateField.adjoin F⟮l⟯ ({xc T, CyclicIsogenyBounds.V.hInvLogMulLe T} : Set E) = ⊤ := by
      apply IntermediateField.restrictScalars_injective F
      rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, Set.singleton_union]
      exact hgen
    rw [h2] at h1
    exact (IntermediateField.topEquiv (F := F⟮l⟯) (E := E)).toLinearEquiv.finiteDimensional
  obtain ⟨w, hPiNeZero3, hw, hwPos⟩ := exists_self_pairing_filtration hl hfin
  obtain ⟨z, hz⟩ := val_coe (w := w) hLowerBound
  have hZero : 0 < z := by rw [hz] at hwPos; exact_mod_cast hwPos
  set wl := z.toNat
  have hwl : w l = ((wl : ℤ) : WithTop ℤ) := by rw [hz, Int.toNat_of_nonneg hZero.le]
  have hWlPos : 0 < wl := by omega
  obtain ⟨e, he0, hVal2, π, hPiEq3, hPiNeZero, hπ⟩ := minimal_prime_power_mul_le_ideal hw hwl hWlPos slashAction2
  have hdesc : ∀ C0 : AddSubgroup (CellSide l).toAffine.Point, C0 ≤ C →
      ∀ i, (Lower2 l C).coeff i ∈ slashAction2 ∧ (Lower2 l C0).coeff i ∈ slashAction2 := by
    intro C0 hCNonneg i
    haveI : Algebra.IsAlgebraic F⟮l⟯ E := Algebra.IsAlgebraic.of_finite F⟮l⟯ E
    haveI : Algebra.IsAlgebraic F⟮l⟯ (AlgebraicClosure E) :=
      Algebra.IsAlgebraic.trans F⟮l⟯ E (AlgebraicClosure E)
    haveI : IsAlgClosure F⟮l⟯ (AlgebraicClosure E) := ⟨inferInstance, inferInstance⟩
    haveI : IsGalois F⟮l⟯ (AlgebraicClosure E) := IsAlgClosure.isGalois F⟮l⟯ (AlgebraicClosure E)
    let ι : E →+* AlgebraicClosure E := algebraMap E (AlgebraicClosure E)
    let adjoinField2 : IntermediateField F⟮l⟯ (AlgebraicClosure E) :=
      slashAction2.map (IsScalarTower.toAlgHom F⟮l⟯ E (AlgebraicClosure E))
    obtain ⟨pointMap3, hIotaInj, hCData2⟩ := CyclicIsogenyBounds.C.exists_injective_legendre_point_map E (AlgebraicClosure E) ι l
    haveI : Finite C0 := Finite.Set.subset (C : Set _) hCNonneg
    have key : ∀ p : E[X], (∀ σ : AlgebraicClosure E ≃ₐ[F⟮l⟯] AlgebraicClosure E,
        σ ∈ adjoinField2.fixingSubgroup → (p.map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) =
          p.map ι) → ∀ j, p.coeff j ∈ slashAction2 := by
      intro p hp j
      have hmem : ι (p.coeff j) ∈ adjoinField2 := by
        rw [← InfiniteGalois.fixedField_fixingSubgroup adjoinField2, IntermediateField.mem_fixedField_iff]
        intro σ hσ
        have := congrArg (fun q => q.coeff j) (hp σ hσ)
        simpa [Polynomial.coeff_map] using this
      obtain ⟨y, hy, hyComb⟩ := (IntermediateField.mem_map slashAction2).1 hmem
      have : y = p.coeff j := ι.injective (by simpa using hyComb)
      exact this ▸ hy
    have hσ : ∀ σ : AlgebraicClosure E ≃ₐ[F⟮l⟯] AlgebraicClosure E, σ ∈ adjoinField2.fixingSubgroup →
        ((Lower2 l C).map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) = (Lower2 l C).map ι ∧
        ((Lower2 l C0).map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) = (Lower2 l C0).map ι := by
      intro σ hσ
      have hfix : ∀ z ∈ slashAction2, σ (ι z) = ι z := fun z hz =>
        (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _ ((IntermediateField.mem_map slashAction2).2 ⟨z, hz, rfl⟩)
      obtain ⟨hSigmaMem2, hInjective20, hSigmaAction2⟩ := CyclicIsogenyBounds.C.exists_injective_legendre_point_map (AlgebraicClosure E) (AlgebraicClosure E)
        (σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)
      have hSigmaAux8 : (σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l) = ι l := hfix l hGenMem5
      have hImageNe : ι l ≠ 0 := (map_ne_zero ι).2 hLowerBound
      have hImageNeOne : ι l ≠ 1 := fun h => hLamBound2 (ι.injective (by rw [h, map_one]))
      haveI : Finite (C.map pointMap3) := finite_map_addSubgroup C pointMap3
      haveI : Finite ((C.map pointMap3).map hSigmaMem2) := finite_map_addSubgroup _ hSigmaMem2
      haveI : Finite (C0.map pointMap3) := finite_map_addSubgroup C0 pointMap3
      haveI : Finite ((C0.map pointMap3).map hSigmaMem2) := finite_map_addSubgroup _ hSigmaMem2
      have hSetRelation : C.map pointMap3 = AddSubgroup.zmultiples (pointMap3 T) := AddMonoidHom.map_zmultiples pointMap3 T
      haveI : Finite (AddSubgroup.zmultiples (pointMap3 T)) := hSetRelation ▸ finite_map_addSubgroup C pointMap3
      have hValEq : ord2 ((σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)) ((C.map pointMap3).map hSigmaMem2) =
          ord2 (ι l) (AddSubgroup.zmultiples (pointMap3 T)) := by
        rw [order_map _ _ hSigmaMem2 hInjective20, hSetRelation]
      have hLogDerivativeEq : isVector_sum_elim ((σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)) ((C.map pointMap3).map hSigmaMem2) =
          isVector_sum_elim (ι l) (AddSubgroup.zmultiples (pointMap3 T)) := by
        funext i
        rw [isogenyParameters_map _ _ hSigmaMem2 hSigmaAction2 hInjective20, ← hSetRelation, isogenyParameters_map _ _ pointMap3 hCData2 hIotaInj]
        exact hfix _ (hCoeffMem13 i)
      have hcard : Nat.card ((C0.map pointMap3).map hSigmaMem2) = Nat.card (C0.map pointMap3) :=
        AddSubgroup.card_map_of_injective hInjective20
      obtain ⟨h1, h2⟩ := subgroup_polynomials_eq_of_params hSigmaAux8 hImageNe hImageNeOne ((C.map pointMap3).map hSigmaMem2) ((C0.map pointMap3).map hSigmaMem2)
        (AddSubgroup.map_mono (AddSubgroup.map_mono hCNonneg)) (pointMap3 T) (C0.map pointMap3)
        (hSetRelation ▸ AddSubgroup.map_mono hCNonneg) hValEq hLogDerivativeEq hcard
      rw [← hSetRelation, subgroupPolynomial_map _ _ hSigmaMem2 hSigmaAction2 hInjective20, subgroupPolynomial_map _ _ pointMap3 hCData2 hIotaInj] at h1
      rw [subgroupPolynomial_map _ _ hSigmaMem2 hSigmaAction2 hInjective20, subgroupPolynomial_map _ _ pointMap3 hCData2 hIotaInj] at h2
      exact ⟨h1, h2⟩
    exact ⟨key _ (fun σ hσ' => (hσ σ hσ').1) i, key _ (fun σ hσ' => (hσ σ hσ').2) i⟩
  have hValZero2 : w (2 * (ord2 l C : E)) = 0 := by
    have := hw.1 (2 * (N : F)) (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 hNBound.ne'))
    rw [map_mul, map_ofNat, map_natCast] at this
    rw [hEvalOrder]; exact this
  obtain ⟨C0, hCNonneg, hSubgroupProp, hNe⟩ := CyclicIsogenyBounds.C.valuative_certificate_holds E w l hLowerBound hLamBound2 C slashAction2.toSubfield e wl hValZero2 hwl
    hWlPos hGenMem5 (fun i => (hdesc ⊥ bot_le i).1) hVal2
  have hSubgroupLe2 : C0 ≤ C := fun T' hT' => ((hCNonneg T').1 hT').1
  haveI : Finite C0 := Finite.Set.subset (C : Set _) hSubgroupLe2
  set γ := CyclicIsogenyBounds.V.indicatorWeight l C0
  have hGammaMem2 : γ ∈ slashAction2 := CyclicIsogenyBounds.C.subgroup_product_mem_subfield E l hLowerBound hLamBound2 C0 hSubgroupProp slashAction2.toSubfield hGenMem5
    (fun i => (hdesc C0 hSubgroupLe2 i).2)
  have hValEq7 : w γ = ord2 l C0 • w l := CyclicIsogenyBounds.C.subgroup_product_val_of_unit_x E w l hLowerBound hLamBound2 C0
    (fun T' hT' => ((hCNonneg T').1 hT'.1).2.resolve_left hT'.2)
  have hValCast2 : w γ = (((ord2 l C0 * wl : ℕ) : ℤ) : WithTop ℤ) := by
    rw [hValEq7, hwl, ← WithTop.coe_nsmul, nsmul_eq_mul]; norm_cast
  have hGamma : γ ≠ 0 := by
    intro h; rw [h, AddValuation.map_zero] at hValCast2; exact WithTop.top_ne_coe hValCast2
  have hGammaEq3 : γ = _ := CyclicIsogenyBounds.C.subgroup_product_eq_translated_sum E l hLowerBound hLamBound2 C0 hSubgroupProp
  have hStarEq : ∀ T' ∈ nonzeroSubgroupPoints l C0, T' + falseTaggedIndex l hLowerBound ≠ 0 ∧ (2 * N) • (T' + falseTaggedIndex l hLowerBound) = 0 := by
    intro T' hT'
    have hNSmulZero : N • T' = 0 := by
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 (hSubgroupLe2 hT'.1)
      rw [smul_comm, hTBound, smul_zero]
    refine ⟨fun h => hSubgroupProp ?_, ?_⟩
    · rw [eq_neg_of_add_eq_zero_right h]; exact neg_mem hT'.1
    · rw [smul_add, ← smul_smul, hNSmulZero, smul_zero, zero_add, mul_comm, ← smul_smul, two_smul_zero_x_point, smul_zero]
  have hN2 : 0 < 2 * N := by omega
  have hint : IsIntegral (Algebra.adjoin F {l}) γ := by
    refine isIntegral_of_valuation fun V hF hlBound5 => ?_
    have hxs : ∀ T' ∈ nonzeroSubgroupPoints l C0, xc (T' + falseTaggedIndex l hLowerBound) ∈ V := by
      intro T' hT'
      have h := torsion_pointX_valuation_le V hF hLowerBound hLamBound2 _ (2 * N) hN2 (hStarEq T' hT').2 (hStarEq T' hT').1
      rw [max_eq_left ((V.valuation_le_one_iff l).2 hlBound5)] at h
      exact (V.valuation_le_one_iff _).1 h
    rw [hGammaEq3]
    refine add_mem (mul_mem (by simpa using hF (ord l C0 : F)) hlBound5) ?_
    refine finsum_mem_induction (· ∈ V) (zero_mem V) (fun _ _ => add_mem) fun T' hT' => ?_
    have haAux6 : alpha_vanishes_on_grade_two l ∈ V := by simpa [alpha_vanishes_on_grade_two] using neg_mem (add_mem (one_mem V) hlBound5)
    exact add_mem (mul_mem (mul_mem (ofNat_mem V 2) haAux6) (hxs T' hT'))
      (mul_mem (ofNat_mem V 3) (pow_mem (hxs T' hT') 2))
  have hint' : IsIntegral (Algebra.adjoin F {l⁻¹}) (l⁻¹ ^ 2 * γ) := by
    refine isIntegral_of_valuation fun V hF hMemValuation => ?_
    have hvAux10 := (V.valuation_le_one_iff _).2 hMemValuation
    have hProdBound : V.valuation l * V.valuation l⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hLowerBound, map_one]
    have hxs : ∀ T' ∈ nonzeroSubgroupPoints l C0, xc (T' + falseTaggedIndex l hLowerBound) * l⁻¹ ∈ V := by
      intro T' hT'
      have h := torsion_pointX_valuation_le V hF hLowerBound hLamBound2 _ (2 * N) hN2 (hStarEq T' hT').2 (hStarEq T' hT').1
      refine (V.valuation_le_one_iff _).1 ?_
      rw [map_mul]
      calc V.valuation (xc (T' + falseTaggedIndex l hLowerBound)) * V.valuation l⁻¹
          ≤ max 1 (V.valuation l) * V.valuation l⁻¹ := by gcongr
        _ ≤ 1 := by
          rcases le_total 1 (V.valuation l) with h' | h'
          · rw [max_eq_right h', hProdBound]
          · rw [max_eq_left h', one_mul]; exact hvAux10
    have haAux6 : alpha_vanishes_on_grade_two l * l⁻¹ ∈ V := by
      have : alpha_vanishes_on_grade_two l * l⁻¹ = -(l⁻¹ + 1) := by rw [alpha_vanishes_on_grade_two]; field_simp
      rw [this]; exact neg_mem (add_mem hMemValuation (one_mem V))
    have hSupNonneg := finite_nonzeroSubgroupPoints l C0
    have e2 : l⁻¹ ^ 2 * γ = (ord2 l C0 : E) * l⁻¹ + ∑ᶠ T' ∈ nonzeroSubgroupPoints l C0,
        (2 * (alpha_vanishes_on_grade_two l * l⁻¹) * (xc (T' + falseTaggedIndex l hLowerBound) * l⁻¹) + 3 * (xc (T' + falseTaggedIndex l hLowerBound) * l⁻¹) ^ 2) := by
      rw [hGammaEq3, mul_add, mul_finsum_mem]
      congr 1
      · field_simp
      · refine finsum_mem_congr rfl fun T' _ => ?_
        field_simp
    rw [e2]
    refine add_mem (mul_mem (by simpa using hF (ord l C0 : F)) hMemValuation) ?_
    refine finsum_mem_induction (· ∈ V) (zero_mem V) (fun _ _ => add_mem) fun T' hT' => ?_
    exact add_mem (mul_mem (mul_mem (ofNat_mem V 2) haAux6) (hxs T' hT'))
      (mul_mem (ofNat_mem V 3) (pow_mem (hxs T' hT') 2))
  have hα := grading_degree_le_of_relation hl hw hwl hWlPos γ hGamma hint hint' (ord2 l C0) hValCast2
  have hMin2 : (minpoly F⟮l⟯ γ).natDegree ≤ Module.finrank F⟮l⟯ slashAction2 := by
    have := minpoly.natDegree_le (A := F⟮l⟯) (B := slashAction2) ⟨γ, hGammaMem2⟩
    rwa [IntermediateField.minpoly_eq] at this
  have hWlEq := valuation_bound_in_finite_extension hw hwl hWlPos slashAction2 e he0 hVal2 π hPiEq3 hPiNeZero hπ
  set δ := Module.finrank F⟮l⟯ slashAction2
  have hα' : ord2 l C0 ≤ 2 * δ := hα.trans (by omega)
  have h1 : N * e ≤ 16 * δ ^ 3 * e := by
    calc N * e = ord2 l C * e := by rw [hEvalOrder]
      _ ≤ 4 * wl * Nat.card C0 ^ 2 :=   hNe
      _ ≤ 4 * (e * δ) * (2 * δ) ^ 2     := by
        gcongr
        exact hα'
      _ = 16 * δ ^ 3 * e := by ring
  have h2 : N ≤ 16 * δ ^ 3 := Nat.le_of_mul_le_mul_right h1 he0
  calc N ≤ 16 * δ ^ 3 := h2
    _ ≤ 16 * (M ^ 3) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hδ 3)
    _ = 16 * M ^ 9 := by ring

end Main

end

end CyclicIsogenyBounds.L.TaylorSeriesOrderBound
