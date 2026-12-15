/- Reading edition
Bounds the degree of roots of polynomials with coefficients in a finite extension, lifts
coefficient fields, and combines these with height bounds to derive CM and modular level
bounds.
-/

import Mathlib
import P.AdditionalResults.E.EffectiveModularRelationAssembly
import P.AdditionalResults.G.GenericComplexPointsAndLocalJParam
import P.AdditionalResults.C.ComplexFieldAutomorphismTools
import P.AdditionalResults.M.ModularDefectInductionAndCover
import P.AdditionalResults.C.CurveFinitenessFromLevelBounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open MvPolynomial ModularUnlikelyIntersections ModularFiniteness EffectiveZilberPink

namespace EffectiveModularRelations.LevelBoundReduction2

noncomputable section

theorem algebraic_of_root_coeffs_finite_ext {E : IntermediateField ℚ ℂ} (K0 : IntermediateField E ℂ) [FiniteDimensional E K0]
    (z : ℂ) (P : Polynomial ℂ) (hP : P ≠ 0) (hc : ∀ j, P.coeff j ∈ K0) (hz : P.eval z = 0) :
    IsAlgebraic E z ∧ (minpoly E z).natDegree ≤ Module.finrank E K0 * P.natDegree := by
  have hl : P ∈ Polynomial.lifts (algebraMap K0 ℂ) :=
    (Polynomial.lifts_iff_coeff_lifts P).2 fun j => ⟨⟨_, hc j⟩, rfl⟩
  obtain ⟨P', rfl⟩ := (Polynomial.mem_lifts _).1 hl
  have hPMapNe : P' ≠ 0 := fun h => hP (by rw [h, Polynomial.map_zero])
  have hz' : Polynomial.aeval z P' = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hz
  have halg : IsAlgebraic K0 z := ⟨P', hPMapNe, hz'⟩
  have hint : IsIntegral K0 z := halg.isIntegral
  have : FiniteDimensional K0 (IntermediateField.adjoin K0 {z}) :=
    IntermediateField.adjoin.finiteDimensional hint
  have h := ModularUnlikelyIntersections.C.Isogeny.is_algebraic_and_minpoly_degree_le K0 (IntermediateField.adjoin K0 {z}) z
    (IntermediateField.mem_adjoin_simple_self K0 z)
  refine ⟨h.1, h.2.trans (Nat.mul_le_mul_left _ ?_)⟩
  rw [IntermediateField.adjoin.finrank hint,
    Polynomial.natDegree_map_eq_of_injective (algebraMap K0 ℂ).injective]
  exact Polynomial.natDegree_le_of_dvd (minpoly.dvd K0 z hz') hPMapNe

theorem exists_extension_over {F E : IntermediateField ℚ ℂ} (hFE : F ≤ E) (K₀ : IntermediateField F ℂ)
    [FiniteDimensional F K₀] : ∃ K0 : IntermediateField E ℂ, FiniteDimensional E K0 ∧
      Module.finrank E K0 ≤ Module.finrank F K₀ ∧ ∀ y ∈ K₀, y ∈ K0 := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F K₀
  have hFa : IsIntegral F (α : ℂ) := (IsIntegral.of_finite F α).map K₀.val
  let ι : F →+* E := (IntermediateField.inclusion hFE).toRingHom
  have hcomp : (algebraMap E ℂ).comp ι = algebraMap F ℂ := RingHom.ext fun _ => rfl
  have hMapMonic : ((minpoly F (α : ℂ)).map ι).Monic := (minpoly.monic hFa).map ι
  have hAevalMap : Polynomial.aeval (α : ℂ) ((minpoly F (α : ℂ)).map ι) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.aeval_def]
    exact minpoly.aeval F _
  have hIntegralE : IsIntegral E (α : ℂ) := ⟨_, hMapMonic, by rw [← Polynomial.aeval_def]; exact hAevalMap⟩
  refine ⟨IntermediateField.adjoin E {(α : ℂ)}, IntermediateField.adjoin.finiteDimensional hIntegralE, ?_, ?_⟩
  · rw [IntermediateField.adjoin.finrank hIntegralE]
    calc (minpoly E (α : ℂ)).natDegree ≤ ((minpoly F (α : ℂ)).map ι).natDegree :=
          Polynomial.natDegree_le_of_dvd (minpoly.dvd E _ hAevalMap) hMapMonic.ne_zero
      _ = (minpoly F (α : ℂ)).natDegree := Polynomial.natDegree_map_eq_of_injective ι.injective _
      _ ≤ Module.finrank F K₀ := by
          rw [show minpoly F (α : ℂ) = minpoly F α from
            minpoly.algebraMap_eq (algebraMap K₀ ℂ).injective α]
          haveI : Module.Free F K₀ := Module.Free.of_divisionRing F K₀
          exact minpoly.natDegree_le α
  · intro y hy
    have h1 : (⟨y, hy⟩ : K₀) ∈ IntermediateField.adjoin F {α} := by rw [hα]; exact IntermediateField.mem_top
    have h2 : y ∈ (IntermediateField.adjoin F {α}).map K₀.val :=
      (IntermediateField.mem_map _).2 ⟨⟨y, hy⟩, h1, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h2
    have h4 : (IntermediateField.adjoin F {(α : ℂ)}).toSubfield ≤
        (IntermediateField.adjoin E {(α : ℂ)}).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.2 ?_
      rintro z (⟨w, rfl⟩ | hz)
      · exact (IntermediateField.adjoin E {(α : ℂ)}).algebraMap_mem ⟨w, hFE w.2⟩
      · exact IntermediateField.subset_adjoin E _ hz
    exact h4 h2

theorem exists_map_eq_of_coeff_mem3 {σ : Type} (k : IntermediateField ℚ ℂ) {F : MvPolynomial σ ℂ} (h : ∀ m, F.coeff m ∈ k) :
    ∃ F' : MvPolynomial σ k, MvPolynomial.map (algebraMap k ℂ) F' = F :=
  (mem_range_map_iff_coeffs_subset (f := algebraMap k ℂ)).2 fun _ hz =>
    (mem_coeffs_iff.1 hz).elim fun m e => ⟨⟨_, h m⟩, e.2.symm⟩

theorem exists_univariate_poly_of_algIndep (k1_2 L : IntermediateField ℚ ℂ) {n : ℕ} (x : Fin n → ℂ) {FrobeniusProjectiveFiltration : Type} (g : FrobeniusProjectiveFiltration → Fin n)
    (hind : AlgebraicIndependent k1_2 fun s => x (g s)) (l : Fin n) (hl : ∀ s, g s ≠ l)
    (G : MvPolynomial (Fin n) ℂ) (hGNeZero2 : G ≠ 0) (hk : ∀ m, G.coeff m ∈ k1_2) (hL : ∀ m, G.coeff m ∈ L)
    (hWitness : ∀ j ∈ G.vars, j = l ∨ ∃ s, g s = j) (hxL : ∀ s, x (g s) ∈ L) :
    ∃ P : Polynomial ℂ, P ≠ 0 ∧ P.natDegree ≤ G.totalDegree ∧ (∀ j, P.coeff j ∈ L) ∧
      P.eval (x l) = aeval x G := by
  classical
  obtain ⟨f, hfX, hfC, hfSpec⟩ : ∃ f : Fin n → Polynomial ℂ, f l = Polynomial.X ∧
      (∀ s, f (g s) = Polynomial.C (x (g s))) ∧ ∀ j, j ≠ l → (¬ ∃ s, g s = j) → f j = 0 :=
    ⟨fun j => if j = l then Polynomial.X else if ∃ s, g s = j then Polynomial.C (x j) else 0,
      by simp, fun s => by simp [hl s], fun j h1 h2 => by simp [h1, h2]⟩
  have hf1 : ∀ j, (f j).natDegree ≤ 1 := fun j => by
    by_cases h1 : j = l
    · rw [h1, hfX]; exact Polynomial.natDegree_X_le
    by_cases h2 : ∃ s, g s = j
    · obtain ⟨s, rfl⟩ := h2; rw [hfC, Polynomial.natDegree_C]; exact zero_le_one
    · rw [hfSpec j h1 h2, Polynomial.natDegree_zero]; exact zero_le_one
  have hLifts : ∀ j, f j ∈ Polynomial.lifts (algebraMap L ℂ) := fun j => by
    by_cases h1 : j = l
    · rw [h1, hfX]; exact Polynomial.X_mem_lifts _
    by_cases h2 : ∃ s, g s = j
    · obtain ⟨s, rfl⟩ := h2; rw [hfC]; exact Polynomial.C_mem_lifts (algebraMap L ℂ) ⟨_, hxL s⟩
    · rw [hfSpec j h1 h2]; exact zero_mem _
  have hAevalExpand : aeval f G = ∑ d ∈ G.support, Polynomial.C (G.coeff d) * ∏ i ∈ d.support, f i ^ d i := by
    rw [aeval_def, eval₂_eq, Polynomial.algebraMap_eq]
  refine ⟨aeval f G, ?_, ?_, ?_, ?_⟩
  ·
    have hginj : Function.Injective g := Function.Injective.of_comp (f := x) hind.injective
    let y' : Option FrobeniusProjectiveFiltration → Fin n := fun o => o.elim l g
    have hy' : Function.Injective y' := by
      rintro (_ | a) (_ | b) h
      · rfl
      · exact absurd h.symm (hl b)
      · exact absurd h (hl a)
      · exact congrArg some (hginj h)
    have hVarsSub : (G.vars : Set (Fin n)) ⊆ Set.range y' := fun j hj => by
      rcases hWitness j hj with rfl | ⟨s, rfl⟩
      · exact ⟨none, rfl⟩
      · exact ⟨some s, rfl⟩
    obtain ⟨Q, hQ⟩ := exists_rename_eq_of_vars_subset_range G y' hy' hVarsSub
    have hCoeffMem36 : ∀ m, Q.coeff m ∈ k1_2 := fun m => by
      rw [← coeff_rename_mapDomain y' hy' Q m, hQ]; exact hk _
    obtain ⟨Q', rfl⟩ := exists_map_eq_of_coeff_mem3 k1_2 hCoeffMem36
    let φ : MvPolynomial FrobeniusProjectiveFiltration k1_2 →ₐ[k1_2] ℂ := aeval fun s => x (g s)
    have hφ : Function.Injective φ := algebraicIndependent_iff_injective_aeval.1 hind
    have hhom : (aeval (f ∘ y') : MvPolynomial (Option FrobeniusProjectiveFiltration) k1_2 →ₐ[k1_2] Polynomial ℂ) =
        (Polynomial.mapAlgHom φ).comp (optionEquivLeft k1_2 FrobeniusProjectiveFiltration).toAlgHom := by
      apply MvPolynomial.algHom_ext
      rintro (_ | s)
      · simp [y', hfX]
      · simp [y', hfC, φ]
    have key : aeval f G = Polynomial.map (φ : MvPolynomial FrobeniusProjectiveFiltration k1_2 →+* ℂ) (optionEquivLeft k1_2 FrobeniusProjectiveFiltration Q') := by
      rw [← hQ, aeval_rename, aeval_map_algebraMap, hhom]
      rfl
    intro h0
    rw [key] at h0
    have h1 : optionEquivLeft k1_2 FrobeniusProjectiveFiltration Q' = 0 :=
      Polynomial.map_injective (φ : MvPolynomial FrobeniusProjectiveFiltration k1_2 →+* ℂ) hφ (by rw [h0, Polynomial.map_zero])
    have h2 : Q' = 0 := (optionEquivLeft k1_2 FrobeniusProjectiveFiltration).injective (by rw [h1, map_zero])
    exact hGNeZero2 (by rw [← hQ, h2, map_zero, map_zero])
  · rw [hAevalExpand]
    refine Polynomial.natDegree_sum_le_of_forall_le (s := G.support) _ fun d hd => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_prod_le (s := d.support) (f := fun i => f i ^ d i)).trans ?_)
    refine (Finset.sum_le_sum fun i _ => Polynomial.natDegree_pow_le.trans
      ((Nat.mul_le_mul_left (d i) (hf1 i)).trans (le_of_eq (mul_one _)))).trans ?_
    exact le_totalDegree hd
  · have hmem : aeval f G ∈ Polynomial.lifts (algebraMap L ℂ) := by
      rw [hAevalExpand]
      exact sum_mem fun d _ => mul_mem (Polynomial.C_mem_lifts (algebraMap L ℂ) ⟨_, hL d⟩)
        (prod_mem fun i _ => pow_mem (hLifts i) _)
    intro j
    obtain ⟨c, hc⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 hmem j
    rw [← hc]; exact c.2
  · have h1 : ∀ Q : MvPolynomial (Fin n) ℂ,
        Polynomial.eval (x l) (aeval f Q) = aeval (fun j => (f j).eval (x l)) Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i hp => simp [hp]
    rw [h1, aeval_def, aeval_def]
    apply MvPolynomial.eval₂_congr
    intro i c hi hc
    have hiVars : i ∈ G.vars := (mem_vars i).2 ⟨c, (mem_support_iff).2 hc, hi⟩
    rcases hWitness i hiVars with rfl | ⟨s, rfl⟩
    · rw [hfX, Polynomial.eval_X]
    · rw [hfC, Polynomial.eval_C]

theorem cm_level_bounds_of_height_bounds (hMain32 : EffectiveZilberPink.CMHeightBounds) : CMAndModularLevelBounds := by
  intro A B n e D K q hA hU hFG he hq hqProp
  classical
  obtain ⟨r, t, K₀, ht, hfin, hrank, hK⟩ := hFG
  have hKSub : ∀ y : ℂ, y ∈ K → y ∈ K₀ := fun y hy => by
    rw [← hK] at hy; exact (IntermediateField.mem_restrictScalars ℚ).1 hy
  have hG : ∀ S : Finset (Fin n), ∃ G : MvPolynomial (Fin n) ℂ, S.card = ModularFiniteness.quotientTranscendenceDegree q + 1 →
      G ∈ q ∧ G ≠ 0 ∧ G.totalDegree ≤ e ∧ G.vars ⊆ S ∧ ∀ m, G.coeff m ∈ (K : Set ℂ) := fun S => by
    by_cases hS : S.card = ModularFiniteness.quotientTranscendenceDegree q + 1
    · obtain ⟨G, h1, h2, h3, h4, h5⟩ := hqProp S hS
      exact ⟨G, fun _ => ⟨h1, h2, h3, h4, h5⟩⟩
    · exact ⟨0, fun h => absurd h hS⟩
  choose genPoly hGf using hG
  obtain ⟨gens, hgs⟩ : q.FG := IsNoetherian.noetherian q
  let coeffSet : Finset ℂ := (gens.biUnion fun g => g.coeffs) ∪
    ((Finset.univ : Finset (Finset (Fin n))).biUnion fun S => (genPoly S).coeffs) ∪ Finset.univ.image t
  let baseSet : Set ℂ := (algebraicClosure ℚ ℂ : Set ℂ) ∪ (coeffSet : Set ℂ)
  let k1_2 : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ baseSet
  have hBaseCountable : baseSet.Countable :=
    ((Algebraic.countable ℚ ℂ).mono fun z hz => (mem_algebraicClosure_iff).1 hz).union coeffSet.countable_toSet
  have hFieldCountable : Countable k1_2 := by
    have e : (k1_2 : Set ℂ) = (Subfield.closure (Set.range (algebraMap ℚ ℂ) ∪ baseSet) : Set ℂ) := by
      show ((k1_2.toSubfield : Subfield ℂ) : Set ℂ) = _
      rw [IntermediateField.adjoin_toSubfield]
    have h1 := Subfield.cardinalMk_closure_le_max (Set.range (algebraMap ℚ ℂ) ∪ baseSet)
    have h2 : Cardinal.mk ↥(Set.range (algebraMap ℚ ℂ) ∪ baseSet) ≤ Cardinal.aleph0 :=
      Cardinal.le_aleph0_iff_set_countable.2 ((Set.countable_range _).union hBaseCountable)
    have h3 : ((k1_2 : Set ℂ)).Countable := by
      rw [e]
      exact Cardinal.le_aleph0_iff_set_countable.1 (h1.trans (max_le h2 le_rfl))
    exact h3.to_subtype
  have hBaseSub : ∀ z ∈ baseSet, z ∈ k1_2 := fun z hz => IntermediateField.subset_adjoin ℚ baseSet hz
  have hCoeffSub : ∀ z ∈ coeffSet, z ∈ k1_2 := fun z hz => hBaseSub z (Or.inr (Finset.mem_coe.2 hz))
  have hk : ∀ g ∈ gens, g ∈ Set.range (MvPolynomial.map (algebraMap k1_2 ℂ)) := by
    intro g hg
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    exact ⟨⟨c, hCoeffSub c (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨g, hg, hc⟩)))⟩, rfl⟩
  have hCoeffMem : ∀ S m, (genPoly S).coeff m ∈ k1_2 := fun S m => by
    by_cases h0 : (genPoly S).coeff m = 0
    · rw [h0]; exact zero_mem _
    · exact hCoeffSub _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨S, Finset.mem_univ _, coeff_mem_coeffs m h0⟩)))
  have htMem : ∀ i, t i ∈ k1_2 := fun i =>
    hCoeffSub _ (Finset.mem_union_right _ (Finset.mem_image_of_mem t (Finset.mem_univ i)))
  have hCoeffMem36 : ∀ z, IsCM2 z → z ∈ k1_2 := fun z hz => hBaseSub z (Or.inl (ModularFiniteness.Z.ExplicitBoundsAndTwoVarietyInputs.cm_algebraic hz))
  obtain ⟨x, hx, ⟨FrobeniusProjectiveFiltration, hSC, y, hcard, hind⟩, hrel⟩ := ModularFiniteness.Z.GenericPoints.exists_independent_specialization
    ModularFiniteness.Z.ComplexAutomorphisms2.exists_alg_indep_holds ModularFiniteness.Z.ComplexAutomorphisms2.embed_over_basis_holds k1_2 hFieldCountable q hq gens hgs hk
  have hyInj : Function.Injective y := Function.Injective.of_comp (f := x) hind.injective
  haveI : Fintype FrobeniusProjectiveFiltration := Fintype.ofFinite FrobeniusProjectiveFiltration
  let cardEquiv : FrobeniusProjectiveFiltration ≃ Fin (Fintype.card FrobeniusProjectiveFiltration) := Fintype.equivFin FrobeniusProjectiveFiltration
  let u : Fin (Fintype.card FrobeniusProjectiveFiltration) → ℂ := fun j => x (y (cardEquiv.symm j))
  let t2 : Fin (Fintype.card FrobeniusProjectiveFiltration + r) → ℂ := fun j => Sum.elim u t (finSumFinEquiv.symm j)
  have hu : AlgebraicIndependent k1_2 u := hind.comp cardEquiv.symm cardEquiv.symm.injective
  have hTwoIndep : AlgebraicIndependent ℚ t2 :=
    (ht.sumElim_of_tower (S := k1_2) (fun z ⟨i, hi⟩ => ⟨⟨t i, htMem i⟩, hi⟩) hu).comp _
      finSumFinEquiv.symm.injective
  let E : IntermediateField ℚ ℂ := ModularUnlikelyIntersections.C.DescentData t2
  have hTwoMem : ∀ j, t2 j ∈ E := fun j => IntermediateField.subset_adjoin ℚ _ ⟨j, rfl⟩
  have hxE : ∀ s, x (y s) ∈ E := fun s => by
    have := hTwoMem (finSumFinEquiv (Sum.inl (cardEquiv s)))
    simpa [t2, u] using this
  have htMemE : ∀ i, t i ∈ E := fun i => by
    have := hTwoMem (finSumFinEquiv (Sum.inr i))
    simpa [t2] using this
  have hFE : ModularUnlikelyIntersections.C.DescentData t ≤ E :=
    IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact htMemE i)
  obtain ⟨K0, hK0Fin, hKNonneg, hK0Spec⟩ := exists_extension_over hFE K₀
  have hEMem3 : ∀ z ∈ E, z ∈ K0 := fun z hz => K0.algebraMap_mem ⟨z, hz⟩
  have hCoeffMem11 : ∀ a ∈ K0, ∀ j, (Polynomial.X - Polynomial.C a).coeff j ∈ K0 := by
    intro a ha j
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    refine sub_mem ?_ ?_ <;> split_ifs <;> first | exact one_mem K0 | exact zero_mem K0 | exact ha
  have halg : ∀ l, IsAlgebraic E (x l) ∧ (minpoly E (x l)).natDegree ≤ D * e := by
    intro l
    by_cases hl : ∃ s, y s = l
    · obtain ⟨s, rfl⟩ := hl
      obtain ⟨h1, h2⟩ := algebraic_of_root_coeffs_finite_ext K0 (x (y s)) (Polynomial.X - Polynomial.C (x (y s)))
        (Polynomial.X_sub_C_ne_zero _) (hCoeffMem11 _ (hEMem3 _ (hxE s))) (by simp)
      refine ⟨h1, h2.trans ?_⟩
      rw [Polynomial.natDegree_X_sub_C, mul_one]
      exact hKNonneg.trans (hrank.trans (Nat.le_mul_of_pos_right D he))
    · push_neg at hl
      have hlNotMem : l ∉ Finset.univ.image y := by simpa using hl
      have hS : (insert l (Finset.univ.image y)).card = ModularFiniteness.quotientTranscendenceDegree q + 1 := by
        rw [Finset.card_insert_of_notMem hlNotMem, Finset.card_image_of_injective _ hyInj,
          Finset.card_univ, ← hcard, Nat.card_eq_fintype_card]
      obtain ⟨hQParam, hGNeZero2, hG3, hGAux, hGK⟩ := hGf _ hS
      obtain ⟨P, hP0, hPProp, hPc, hPe⟩ := exists_univariate_poly_of_algIndep k1_2 (K0.restrictScalars ℚ) x y hind l hl _ hGNeZero2
        (hCoeffMem _) (fun m => (IntermediateField.mem_restrictScalars ℚ).2 (hK0Spec _ (hKSub _ (hGK m))))
        (fun j hj => by
          rcases Finset.mem_insert.1 (hGAux hj) with h | h
          · exact Or.inl h
          · obtain ⟨s, -, hs⟩ := Finset.mem_image.1 h
            exact Or.inr ⟨s, hs⟩)
        (fun s => (IntermediateField.mem_restrictScalars ℚ).2 (hEMem3 _ (hxE s)))
      have hz : P.eval (x l) = 0 := hPe.trans (hx _ hQParam)
      obtain ⟨h1, h2⟩ := algebraic_of_root_coeffs_finite_ext K0 (x l) P hP0
        (fun j => (IntermediateField.mem_restrictScalars ℚ).1 (hPc j)) hz
      exact ⟨h1, h2.trans (Nat.mul_le_mul (hKNonneg.trans hrank) (hPProp.trans hG3))⟩
  have hL := hMain32 (A : ℝ) B (by exact_mod_cast hA) hU (Fintype.card FrobeniusProjectiveFiltration + r) t2 hTwoIndep (D * e)
  have key : (((2 * A * D * e) ^ ackermannBound2 B : ℕ) : ℝ) = (2 * (A : ℝ) * ((D * e : ℕ) : ℝ)) ^ ackermannBound2 B := by
    push_cast; ring
  refine ⟨fun i c hc hBoundSpec => ?_, fun i k N ⟨z, hz, hzBound⟩ hRelation => ?_⟩
  · have hxi : x i = c := hBoundSpec x hx
    have h := (hL.2 (x i) (halg i).1 (halg i).2 (by rw [hxi]; exact hc)).1
    rw [hxi, ← key] at h
    exact h
  · have hM : IsModularRelated N (x i) (x k) := hRelation x hx
    have hnc : ¬ IsCM2 (x i) := by
      intro hIn
      have hmem := hCoeffMem36 _ hIn
      have h0 : aeval x (X i - C (⟨x i, hmem⟩ : k1_2) : MvPolynomial (Fin n) k1_2) = 0 := by simp
      have h1 := hz _ (hrel _ h0)
      have h2 : z i = x i := by simpa [sub_eq_zero] using h1
      exact hzBound (h2 ▸ hIn)
    have h := hL.1 (x i) (x k) N (halg i).1 (halg k).1 (halg i).2 (halg k).2 hnc hM
    rw [← key] at h
    exact_mod_cast h

end

end EffectiveModularRelations.LevelBoundReduction2

namespace EffectiveModularRelations

theorem cm_level_bounds_of_heights : EffectiveZilberPink.CMHeightBounds → CMAndModularLevelBounds := EffectiveModularRelations.LevelBoundReduction2.cm_level_bounds_of_height_bounds

end EffectiveModularRelations
