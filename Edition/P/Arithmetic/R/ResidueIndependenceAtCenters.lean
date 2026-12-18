/- Reading edition
Defines a total residue map on K and proves it is additive and multiplicative on the
valuation ring, then relates residue algebraic independence to bounded independence and
derives generic residue independence of subfield coordinates.
-/

import P.Arithmetic.L.LocalRingsOfAffineCharts
import P.Arithmetic.P.PluriformProofDependencyGraph

noncomputable section

namespace ArithmeticCore.PluriformRegularity

open ArithmeticCore.V.SchemeSetting2

namespace generic_residue_independence

open MvPolynomial IsLocalRing

variable {L K : Type} [Field L] [Field K] [Algebra L K]

abbrev residueAlgebra2 (O : ValuationSubring K) (hL : ∀ a : L, algebraMap L K a ∈ O) :
    Algebra L (ResidueField O) :=
  ((residue O).comp ((algebraMap L K).codRestrict O hL)).toAlgebra

open Classical in
def residueOrZero2 (O : ValuationSubring K) (a : K) : ResidueField O :=
  if h : a ∈ O then residue O ⟨a, h⟩ else 0

variable {O : ValuationSubring K}

theorem residue_or_zero_of_mem {a : K} (h : a ∈ O) : residueOrZero2 O a = residue O ⟨a, h⟩ := by
  simp [residueOrZero2, h]

theorem residue_or_zero_add {a c : K} (ha : a ∈ O) (hc : c ∈ O) : residueOrZero2 O (a + c) = residueOrZero2 O a + residueOrZero2 O c := by
  rw [residue_or_zero_of_mem ha, residue_or_zero_of_mem hc, residue_or_zero_of_mem (add_mem ha hc), ← map_add]; rfl

theorem residue_or_zero_mul {a c : K} (ha : a ∈ O) (hc : c ∈ O) : residueOrZero2 O (a * c) = residueOrZero2 O a * residueOrZero2 O c := by
  rw [residue_or_zero_of_mem ha, residue_or_zero_of_mem hc, residue_or_zero_of_mem (mul_mem ha hc), ← map_mul]; rfl

theorem residue_or_zero_one : residueOrZero2 O 1 = 1 := by
  rw [residue_or_zero_of_mem O.one_mem, ← map_one (residue O)]; rfl

theorem residue_or_zero_ne_zero_iff_valuation_eq_one {a : K} (ha : a ∈ O) : residueOrZero2 O a ≠ 0 ↔ O.valuation a = 1 := by
  rw [residue_or_zero_of_mem ha, residue_ne_zero_iff_isUnit, ValuationSubring.valuation_eq_one_iff]

theorem residue_or_zero_inv {a : K} (ha : a ∈ O) (ha' : a⁻¹ ∈ O) : residueOrZero2 O a⁻¹ = (residueOrZero2 O a)⁻¹ := by
  by_cases h0 : a = 0
  · subst h0
    have : residueOrZero2 O 0 = 0 := by rw [residue_or_zero_of_mem O.zero_mem]; exact map_zero (residue O)
    rw [inv_zero, this, inv_zero]
  have h1 : residueOrZero2 O a * residueOrZero2 O a⁻¹ = 1 := by rw [← residue_or_zero_mul ha ha', mul_inv_cancel₀ h0, residue_or_zero_one]
  exact eq_inv_of_mul_eq_one_right h1

theorem mem_and_inv_mem_of_valuation_eq_one2 {a : K} (h : O.valuation a = 1) : a ∈ O ∧ a⁻¹ ∈ O := by
  refine ⟨(O.valuation_le_one_iff a).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
  rw [map_inv₀, h, inv_one]

variable [Algebra L (ResidueField O)]

theorem aeval_mem_and_residue_aeval (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = residueOrZero2 O (algebraMap L K a))
    {ι : Type} (z : ι → K) (hz : ∀ i, z i ∈ O) (P : MvPolynomial ι L) :
    aeval z P ∈ O ∧ residueOrZero2 O (aeval z P) = aeval (fun i => residueOrZero2 O (z i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact ⟨hL a, (halg a).symm⟩
  | add P Q hP hQ =>
    simp only [map_add]; exact ⟨add_mem hP.1 hQ.1, by rw [residue_or_zero_add hP.1 hQ.1, hP.2, hQ.2]⟩
  | mul_X P i hP =>
    simp only [map_mul, aeval_X]
    exact ⟨mul_mem hP.1 (hz i), by rw [residue_or_zero_mul hP.1 (hz i), hP.2]⟩

theorem bounded_indep_of_residue_indep (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = residueOrZero2 O (algebraMap L K a))
    {r : ℕ} (z : Fin r → K) (hz : ∀ i, z i ∈ O)
    (h : AlgebraicIndependent L fun i => residueOrZero2 O (z i)) : HasIndependentResidues L O z := by
  intro P hP
  have hr := aeval_mem_and_residue_aeval hL halg z hz P
  rw [← residue_or_zero_ne_zero_iff_valuation_eq_one hr.1, hr.2]
  intro h0
  exact hP (algebraicIndependent_iff.1 h P h0)

theorem residue_indep_of_bounded_indep (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = residueOrZero2 O (algebraMap L K a))
    {r : ℕ} (z : Fin r → K) (hz : ∀ i, z i ∈ O) (h : HasIndependentResidues L O z) :
    AlgebraicIndependent L fun i => residueOrZero2 O (z i) := by
  refine algebraicIndependent_iff.2 fun P h0 => ?_
  by_contra hP
  have hr := aeval_mem_and_residue_aeval hL halg z hz P
  exact (residue_or_zero_ne_zero_iff_valuation_eq_one hr.1).2 (h P hP) (hr.2.trans h0)


theorem residue_mem_subfield_of_generators (hL : ∀ a : L, algebraMap L K a ∈ O)
    (halg : ∀ a : L, algebraMap L (ResidueField O) a = residueOrZero2 O (algebraMap L K a))
    (X : ImportedModel L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.chart2 b))
    (hO : (O : Set K) = X.localRing2 b q) (hx : ∀ i, X.x i ∈ O ∧ (X.x i)⁻¹ ∈ O)
    (C : Subfield (ResidueField O)) (hBaseMem15 : ∀ a : L, algebraMap L (ResidueField O) a ∈ C)
    (hCoordsMem6 : ∀ i, residueOrZero2 O (X.x i) ∈ C) {w : K} (hw : w ∈ O) : residueOrZero2 O w ∈ C := by
  have hFiberMem : ∀ a ∈ X.chart2 b, a ∈ O ∧ residueOrZero2 O a ∈ C := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      show X.x i / X.x b ∈ O ∧ residueOrZero2 O (X.x i / X.x b) ∈ C
      rw [div_eq_mul_inv]
      refine ⟨mul_mem (hx i).1 (hx b).2, ?_⟩
      rw [residue_or_zero_mul (hx i).1 (hx b).2, residue_or_zero_inv (hx b).1 (hx b).2]
      exact C.mul_mem (hCoordsMem6 i) (C.inv_mem (hCoordsMem6 b))
    | algebraMap a => exact ⟨hL a, by rw [← halg]; exact hBaseMem15 a⟩
    | add a c _ _ ha hc =>
      exact ⟨add_mem ha.1 hc.1, by rw [residue_or_zero_add ha.1 hc.1]; exact C.add_mem ha.2 hc.2⟩
    | mul a c _ _ ha hc =>
      exact ⟨mul_mem ha.1 hc.1, by rw [residue_or_zero_mul ha.1 hc.1]; exact C.mul_mem ha.2 hc.2⟩
  have hw' : w ∈ X.localRing2 b q := by rw [← hO]; exact hw
  obtain ⟨s, hs, hsMul⟩ := hw'
  have hs0 : (s : K) ≠ 0 := ne_zero_of_notMem hs
  have hsi : (s : K)⁻¹ ∈ O := by rw [← SetLike.mem_coe, hO]; exact inv_mem_local_ring_of_not_mem_prime hs
  have h1 := hFiberMem _ s.2
  have h2 := hFiberMem _ hsMul
  have hwFactor : w = ((s : K) * w) * (s : K)⁻¹ := by field_simp
  rw [hwFactor, residue_or_zero_mul h2.1 hsi, residue_or_zero_inv h1.1 hsi]
  exact C.mul_mem h2.2 (C.inv_mem h1.2)

omit [Algebra L K] in
theorem residue_isAlgebraic_of_unit_leading_root (A' : Subalgebra L (ResidueField O)) {x : K} (hx : x ∈ O)
    (P : Polynomial K) (hPc : ∀ d, P.coeff d ∈ O ∧ residueOrZero2 O (P.coeff d) ∈ A')
    (hPx : P.eval x = 0) (hlead : O.valuation P.leadingCoeff = 1) :
    IsAlgebraic A' (residueOrZero2 O x) := by
  have hl : P ∈ Polynomial.lifts O.subtype :=
    (Polynomial.lifts_iff_coeff_lifts P).2 fun d => ⟨⟨_, (hPc d).1⟩, rfl⟩
  obtain ⟨lift, hMapEq⟩ := hl
  replace hMapEq : lift.map O.subtype = P := hMapEq
  have hcoeff : ∀ d, residue O (lift.coeff d) = residueOrZero2 O (P.coeff d) := by
    intro d
    have h : (lift.coeff d : K) = P.coeff d := by rw [← hMapEq, Polynomial.coeff_map]; rfl
    rw [residue_or_zero_of_mem (hPc d).1]
    exact congrArg _ (Subtype.ext h)
  have hQl : lift.map (residue O) ∈ Polynomial.lifts (algebraMap A' (ResidueField O)) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun d =>
      ⟨⟨(lift.map (residue O)).coeff d, by rw [Polynomial.coeff_map, hcoeff]; exact (hPc d).2⟩, rfl⟩
  obtain ⟨Q', hQ'⟩ := hQl
  replace hQ' : Q'.map (algebraMap A' (ResidueField O)) = lift.map (residue O) := hQ'
  refine ⟨Q', ?_, ?_⟩
  · rintro rfl
    have h0 : (lift.map (residue O)).coeff P.natDegree = 0 := by
      rw [← hQ', Polynomial.map_zero, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map, hcoeff] at h0
    exact (residue_or_zero_ne_zero_iff_valuation_eq_one (hPc _).1).2 hlead h0
  · have hEvalZero : lift.eval (⟨x, hx⟩ : O) = 0 := by
      have h := Polynomial.eval₂_at_apply (p := lift) O.subtype ⟨x, hx⟩
      rw [← Polynomial.eval_map, hMapEq] at h
      exact Subtype.ext (h.symm.trans hPx)
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, hQ', Polynomial.eval_map, residue_or_zero_of_mem hx,
      Polynomial.eval₂_at_apply, hEvalZero, map_zero]

theorem divisorial_transfer : ResidueIndependenceStep := by
  intro hDiv L K _ _ _ _ X E Y n p hn hp hX
  classical
  obtain ⟨u, hu⟩ := hn
  obtain ⟨t, ht⟩ := hp
  have hIndep : AlgebraicIndependent L (fun j => (t j : K)) :=
    ht.1.map' (f := E.val) Subtype.val_injective
  obtain ⟨B, hRangeSubset5, hB⟩ :=
    exists_isTranscendenceBasis_superset (s := Set.range fun j => (t j : K)) hIndep.to_subtype_range
  have hCardEq : Cardinal.mk B = Cardinal.mk (Fin n) := by
    rw [hB.cardinalMk_eq_trdeg, hu.cardinalMk_eq_trdeg]
  obtain ⟨s, hsB, hBs, hscard⟩ : ∃ s : Finset K, (↑s : Set K) ⊆ B ∧
      B ⊆ Set.range (fun j => (t j : K)) ∪ ↑s ∧ s.card + p = n := by
    obtain ⟨eB⟩ := Cardinal.eq.1 hCardEq
    have : Finite B := Finite.of_equiv _ eB.symm
    have hFinite : B.Finite := Set.toFinite B
    have hCardN : hFinite.toFinset.card = n := by
      rw [← Set.ncard_eq_toFinset_card B hFinite, ← Nat.card_coe_set_eq, Nat.card_congr eB,
        Nat.card_eq_fintype_card, Fintype.card_fin]
    have hsub : Finset.univ.image (fun j => (t j : K)) ⊆ hFinite.toFinset := by
      intro a ha
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 ha
      exact hFinite.mem_toFinset.2 (hRangeSubset5 ⟨j, rfl⟩)
    have hImageCard : (Finset.univ.image (fun j => (t j : K))).card = p := by
      rw [Finset.card_image_of_injective _ hIndep.injective, Finset.card_univ, Fintype.card_fin]
    refine ⟨hFinite.toFinset \ Finset.univ.image (fun j => (t j : K)), ?_, ?_, ?_⟩
    · intro c hc
      exact hFinite.mem_toFinset.1 (Finset.mem_sdiff.1 hc).1
    · intro c hc
      by_cases hct : c ∈ Set.range (fun j => (t j : K))
      · exact Or.inl hct
      · refine Or.inr (Finset.mem_coe.2 (Finset.mem_sdiff.2
          ⟨hFinite.mem_toFinset.2 hc, fun h => hct ?_⟩))
        obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
        exact ⟨j, hj⟩
    · have hle := Finset.card_le_card hsub
      rw [hCardN, hImageCard] at hle
      rw [Finset.card_sdiff_of_subset hsub, hCardN, hImageCard]
      omega
  have hE : ∀ a ∈ E, a ∈ IntermediateField.adjoin L (Set.range fun j => (Y.x j : K)) := by
    intro a ha
    have h := IntermediateField.adjoin_map L (Set.range Y.x) E.val
    rw [Y.coordinatesGenerateField, ← Set.range_comp] at h
    have ha' : a ∈ IntermediateField.map E.val ⊤ :=
      (IntermediateField.mem_map _).2 ⟨⟨a, ha⟩, trivial, rfl⟩
    rw [h] at ha'
    exact ha'
  set genSet : Set K := Set.range (fun j => (Y.x j : K)) ∪ ↑s with hGensDef2
  have hAdjoinMem : ∀ c ∈ B, c ∈ IntermediateField.adjoin L genSet := by
    intro c hc
    rcases hBs hc with ⟨j, rfl⟩ | hc'
    · have h := hE _ (t j).2
      exact IntermediateField.adjoin.mono L _ _ Set.subset_union_left h
    · exact IntermediateField.subset_adjoin L genSet (Or.inr hc')
  have hAlgebraic : ∀ a : K, IsAlgebraic (Algebra.adjoin L genSet) a := by
    intro a
    have h1 : IsAlgebraic (Algebra.adjoin L (Set.range (Subtype.val : B → K))) a :=
      hB.isAlgebraic.isAlgebraic a
    have hle : Algebra.adjoin L (Set.range (Subtype.val : B → K)) ≤
        (IntermediateField.adjoin L genSet).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨c, rfl⟩
      exact hAdjoinMem c c.2
    exact IntermediateField.isAlgebraic_adjoin_iff.1 (h1.tower_top_of_subalgebra_le hle)
  have hrel : ∀ i, ∃ P : Polynomial K, P ≠ 0 ∧ (∀ d, P.coeff d ∈ Algebra.adjoin L genSet) ∧
      P.eval (X.x i) = 0 := by
    intro i
    obtain ⟨P, hP0, hP⟩ := hAlgebraic (X.x i)
    refine ⟨P.map (algebraMap (Algebra.adjoin L genSet) K),
      (Polynomial.map_ne_zero_iff Subtype.val_injective).2 hP0, fun d => ?_, ?_⟩
    · rw [Polynomial.coeff_map]; exact (P.coeff d).2
    · rw [Polynomial.eval_map_algebraMap]; exact hP
  choose P hP0 hPc hPx using hrel
  refine ⟨Finset.univ.image X.x ∪ Finset.univ.image (fun j => (Y.x j : K)) ∪ s ∪
    Finset.univ.image (fun i => (P i).leadingCoeff), ?_, ?_⟩
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or]
    refine ⟨⟨⟨fun ⟨i, hi⟩ => X.x_ne i hi, fun ⟨j, hj⟩ => Y.x_ne j (by exact_mod_cast hj)⟩,
      fun h0 => hB.1.ne_zero ⟨0, hsB h0⟩ rfl⟩,
      fun ⟨i, hi⟩ => hP0 i (Polynomial.leadingCoeff_eq_zero.1 hi)⟩
  intro O hOValuation hT
  obtain ⟨hL, -, z, hzMem, hzSpec12⟩ := hDiv L K X n O ⟨u, hu⟩ hX hOValuation
  obtain ⟨-, b, q, hO⟩ := hOValuation
  have hxu : ∀ i, X.x i ∈ O ∧ (X.x i)⁻¹ ∈ O := fun i => mem_and_inv_mem_of_valuation_eq_one2 (hT _ (by simp))
  have hValOne : ∀ j, O.valuation (Y.x j : K) = 1 := fun j => hT _ (by simp)
  have hsMem : ∀ c ∈ s, c ∈ O := fun c hc => (mem_and_inv_mem_of_valuation_eq_one2 (hT c (by simp [hc]))).1
  have hcu : ∀ i, O.valuation (P i).leadingCoeff = 1 := fun i => hT _ (by simp)
  refine ⟨hValOne, ?_⟩
  let _ : Algebra L (IsLocalRing.ResidueField O) := residueAlgebra2 O hL
  have halg : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a = residueOrZero2 O (algebraMap L K a) :=
    fun a => (residue_or_zero_of_mem (hL a)).symm
  have hGK : ∀ c ∈ genSet, c ∈ O := by
    rintro c (⟨j, rfl⟩ | hc)
    · exact (mem_and_inv_mem_of_valuation_eq_one2 (hValOne j)).1
    · exact hsMem c hc
  set G : Set (IsLocalRing.ResidueField O) := residueOrZero2 O '' genSet with hGDef
  set A' := Algebra.adjoin L G with hAPrimeDef
  have hResidueMem : ∀ a ∈ Algebra.adjoin L genSet, a ∈ O ∧ residueOrZero2 O a ∈ A' := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem a ha => exact ⟨hGK a ha, Algebra.subset_adjoin ⟨a, ha, rfl⟩⟩
    | algebraMap a => exact ⟨hL a, by rw [← halg]; exact A'.algebraMap_mem a⟩
    | add a c _ _ ha hc =>
      exact ⟨add_mem ha.1 hc.1, by rw [residue_or_zero_add ha.1 hc.1]; exact A'.add_mem ha.2 hc.2⟩
    | mul a c _ _ ha hc =>
      exact ⟨mul_mem ha.1 hc.1, by rw [residue_or_zero_mul ha.1 hc.1]; exact A'.mul_mem ha.2 hc.2⟩
  set C := algebraicClosure (IntermediateField.adjoin L G) (IsLocalRing.ResidueField O) with hCDef
  have hAlgIff : ∀ y, y ∈ C ↔ IsAlgebraic A' y := fun y =>
    mem_algebraicClosure_iff.trans IntermediateField.isAlgebraic_adjoin_iff
  have hCoordsMem6 : ∀ i, residueOrZero2 O (X.x i) ∈ C := fun i => (hAlgIff _).2
    (residue_isAlgebraic_of_unit_leading_root A' (hxu i).1 (P i) (fun d => hResidueMem _ (hPc i d)) (hPx i) (hcu i))
  have hBaseMem15 : ∀ a : L, algebraMap L (IsLocalRing.ResidueField O) a ∈ C := fun a =>
    (hAlgIff _).2 (isAlgebraic_algebraMap (⟨_, A'.algebraMap_mem a⟩ : A'))
  have hResidueAlg : ∀ y : IsLocalRing.ResidueField O, IsAlgebraic A' y := by
    intro y
    obtain ⟨w, rfl⟩ := IsLocalRing.residue_surjective y
    have h := residue_mem_subfield_of_generators hL halg X b q hO hxu C.toSubfield hBaseMem15 hCoordsMem6 w.2
    rw [residue_or_zero_of_mem w.2] at h
    exact (hAlgIff _).1 h
  have : Algebra.IsAlgebraic A' (IsLocalRing.ResidueField O) := ⟨hResidueAlg⟩
  obtain ⟨basis, hBasisSubset, hIsBasis⟩ := exists_isTranscendenceBasis_subset (R := L) G
  have hGFinite : G.Finite := ((Set.finite_range _).union s.finite_toSet).image _
  have hBasisFinite : basis.Finite := hGFinite.subset hBasisSubset
  have hz' := residue_indep_of_bounded_indep hL halg z hzMem hzSpec12
  have h1 : Cardinal.mk (Fin (n - 1)) ≤ Cardinal.mk basis := by
    rw [hIsBasis.cardinalMk_eq_trdeg]; exact hz'.cardinalMk_le_trdeg
  have h2 : n - 1 ≤ basis.ncard := by
    rw [Cardinal.mk_fin, ← Set.cast_ncard hBasisFinite] at h1; exact_mod_cast h1
  set residueImage := residueOrZero2 O '' Set.range (fun j => (Y.x j : K)) with hCompanionImage
  have h3 : basis.ncard ≤ (basis ∩ residueImage).ncard + s.card := by
    have hsub : basis ⊆ (basis ∩ residueImage) ∪ residueOrZero2 O '' ↑s := by
      intro y hy
      obtain ⟨c, hc, rfl⟩ := hBasisSubset hy
      rcases hc with hc | hc
      · exact Or.inl ⟨hy, c, hc, rfl⟩
      · exact Or.inr ⟨c, hc, rfl⟩
    have h4 := Set.ncard_image_le (f := residueOrZero2 O) (s := (↑s : Set K)) s.finite_toSet
    rw [Set.ncard_coe_finset] at h4
    calc basis.ncard ≤ ((basis ∩ residueImage) ∪ residueOrZero2 O '' ↑s).ncard :=
          Set.ncard_le_ncard hsub ((hBasisFinite.inter_of_left _).union (s.finite_toSet.image _))
      _ ≤ (basis ∩ residueImage).ncard + (residueOrZero2 O '' ↑s).ncard := Set.ncard_union_le _ _
      _ ≤ (basis ∩ residueImage).ncard + s.card := by omega
  have h4 : p - 1 ≤ (basis ∩ residueImage).ncard := by omega
  have hInterFinite : (basis ∩ residueImage).Finite := hBasisFinite.inter_of_left _
  have h5 : Cardinal.mk (Fin (p - 1)) ≤ Cardinal.mk ↥(basis ∩ residueImage) := by
    rw [Cardinal.mk_fin, ← Set.cast_ncard hInterFinite]; exact_mod_cast h4
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 h5
  have hσ : ∀ i, ∃ j, residueOrZero2 O (Y.x j : K) = (e i : IsLocalRing.ResidueField O) := by
    intro i
    obtain ⟨c, ⟨j, rfl⟩, hc⟩ := (e i).2.2
    exact ⟨j, hc⟩
  choose σ hσ using hσ
  refine ⟨σ, bounded_indep_of_residue_indep hL halg _ (fun i => (mem_and_inv_mem_of_valuation_eq_one2 (hValOne (σ i))).1) ?_⟩
  have hind := hIsBasis.1.comp (fun i => (⟨e i, (e i).2.1⟩ : basis))
    (by
      intro i i' h
      have h' := congrArg Subtype.val h
      exact e.injective (Subtype.ext h'))
  convert hind using 1
  funext i
  exact hσ i

end generic_residue_independence

theorem generic_residue_independence2 : ResidueIndependenceStep := by
  exact generic_residue_independence.divisorial_transfer

end ArithmeticCore.PluriformRegularity
