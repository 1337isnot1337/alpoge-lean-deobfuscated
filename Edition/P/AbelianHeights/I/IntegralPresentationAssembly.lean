/- Reading edition
Combines a discriminant-based integral basis result, an integral closure criterion, and
discriminant homogeneity bounds to show cones admit bounded generators whose adjoined
algebra is integrally closed with explicit relations.
-/

module

public import P.AbelianHeights.I.IntegralPresentationIngredients
public import P.Arithmetic.B.BoundedModelFromDifferentialData
public import P.Arithmetic.S.SizeBoundsForModelGenerators

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFromCone.IntegralPresentationExists

open MvPolynomial ArithmeticCore.V.Vojta Fintype ArithmeticCore.Specialization12 ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.primalityImpliesLift

private theorem ker_aeval_eq_span_of_generators {K : Type} [Field K] [CharZero K] {ι : Type} (v : ι → K) {g : ℕ}
    (f : Fin g → MvPolynomial ι ℤ) (hf : ∀ j, f j ∈ differenceChartEquations v)
    (hgen : ∀ F ∈ differenceChartEquations v, ∃ a : ℕ, g.factorial ^ a • F ∈ Ideal.span (Set.range f)) :
    RingHom.ker (aeval (R := ℚ) v) = Ideal.span (Set.range fun j => map (Int.castRingHom ℚ) (f j)) := by
  apply le_antisymm
  · intro P hP
    obtain ⟨N, hN, Q, hQ⟩ := ModelDiscriminant.exists_int_multiple_mvPolynomial P
    have hQMemKer : Q ∈ differenceChartEquations v := by
      rw [differenceChartEquations, RingHom.mem_ker]
      have h1 : aeval (R := ℚ) v (map (algebraMap ℤ ℚ) Q) = aeval v Q := aeval_map_algebraMap ℚ v Q
      rw [← h1, hQ, map_mul, RingHom.mem_ker.mp hP, mul_zero]
    obtain ⟨a, ha⟩ := hgen Q hQMemKer
    have hMapMem : map (Int.castRingHom ℚ) (g.factorial ^ a • Q) ∈
        Ideal.span (Set.range fun j => map (Int.castRingHom ℚ) (f j)) := by
      have h2 := Ideal.mem_map_of_mem (map (Int.castRingHom ℚ)) ha
      rw [Ideal.map_span, ← Set.range_comp] at h2
      exact h2
    have heq : map (Int.castRingHom ℚ) (g.factorial ^ a • Q) =
        C ((g.factorial ^ a * N : ℕ) : ℚ) * P := by
      rw [map_nsmul, ← algebraMap_int_eq, hQ, nsmul_eq_mul, ← map_natCast (C : ℚ →+* MvPolynomial ι ℚ),
        ← map_natCast (C : ℚ →+* MvPolynomial ι ℚ) N, ← mul_assoc, ← map_mul]
      push_cast; ring_nf
    have hc : ((g.factorial ^ a * N : ℕ) : ℚ) ≠ 0 := by
      have := Nat.factorial_pos g
      positivity
    have h3 := Ideal.mul_mem_left _ (C ((g.factorial ^ a * N : ℕ) : ℚ)⁻¹) hMapMem
    rwa [heq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h3
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, ← algebraMap_int_eq, aeval_map_algebraMap]
    exact hf j

private theorem aeval_ne_zero_of_algebraicIndependent4 {K σ : Type} [Field K] [CharZero K] {t : σ → K}
    (ht : AlgebraicIndependent ℚ t) {D : MvPolynomial σ ℤ} (hD : D ≠ 0) : aeval t D ≠ 0 := by
  intro h
  apply hD
  have h1 : aeval (R := ℚ) t (map (algebraMap ℤ ℚ) D) = 0 := by rw [aeval_map_algebraMap]; exact h
  have h2 : map (algebraMap ℤ ℚ) D = 0 := (injective_iff_map_eq_zero _).mp ht _ h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private theorem univariateCoefficientBound_C3 {σ : Type} {g : ℕ} {a : MvPolynomial σ ℤ} (ha : Bounded2 g a) :
    UnivariateCoefficientBound g (Polynomial.C a) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  · exact ha
  · exact ModelDiscriminant.bounded_zero g

private theorem univariate_bound_C_mul_X {σ : Type} {g : ℕ} {a : MvPolynomial σ ℤ} (ha : Bounded2 g a) (hg : 1 ≤ g) :
    UnivariateCoefficientBound g (Polynomial.C a * Polynomial.X) := by
  refine ⟨((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans hg, fun k => ?_⟩
  rw [Polynomial.coeff_C_mul_X]
  split_ifs
  · exact ha
  · exact ModelDiscriminant.bounded_zero g

private theorem univariateCoefficientBound_C_mul2 {σ : Type} {g g' : ℕ} {c : MvPolynomial σ ℤ}
    {P : Polynomial (MvPolynomial σ ℤ)} (hc : Bounded2 g c) (hP : UnivariateCoefficientBound g' P) :
    UnivariateCoefficientBound (g + g') (Polynomial.C c * P) := by
  refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans (hP.1.trans (Nat.le_add_left _ _)), fun k => ?_⟩
  rw [Polynomial.coeff_C_mul]
  exact bounded_mul7 hc (hP.2 k)

private theorem univariate_bound_X_sub_var {σ : Type} (j : σ) :
    UnivariateCoefficientBound 1 (Polynomial.X - Polynomial.C (X j : MvPolynomial σ ℤ)) := by
  refine ⟨(Polynomial.natDegree_X_sub_C_le _), fun k => ?_⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  have hX := ModelDiscriminant.bounded_X (σ := σ) j
  have h1 : Bounded2 1 (1 : MvPolynomial σ ℤ) := by
    simpa using ModelDiscriminant.bounded_const4 (σ := σ) (g := 1) 1 (by norm_num)
  have hneg : Bounded2 1 (-(X j : MvPolynomial σ ℤ)) := (polynomial_bound_properties2 σ σ 1 1 (X j) 0).2.2.2.2.1 hX
  split_ifs with h₁ h₀ h₀ <;> first | omega | simpa using h1 | simpa using hneg | simpa using ModelDiscriminant.bounded_zero 1

theorem integral_presentation_of_parts (hPolyInput3 : DiscriminantIntegralBasis) (hClosure31 : AdjoinIntegrallyClosedCriterion)
    (hDegreeInput12 : DiscriminantHomogeneousBound) : ModelFromCone.IntegralPresentationExists := by
  intro _ G hG hT E s ρ n ι α β L _ _ _ _ _ _ w θ u T _ hcard _ C
  classical
  have hT' := hT
  obtain ⟨⟨⟨hMAux, -⟩, -⟩, -, ⟨hMidSpec, -, -, -, -, hFinal⟩, -, -, -⟩ := hT
  obtain ⟨hSizeBound, hF, -, -, -⟩ := C.size
  obtain ⟨hwt, hlead, -⟩ := C.ne_zero
  have hn : n + 2 ≤ s := by omega
  have hs1 : 2 * s + 1 ≤ G s := by
    have h1 := hG.2 s
    have h2 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have it : ∀ {i j : ℕ}, i ≤ j → G^[i] s ≤ G^[j] s := fun h => hG.iterate_growth_le_tower h le_rfl
  let E' : IndependentParameterField := IndependentParameterField.mk L (Fin (n + 2)) (coneCoordinates C) C.indep
  let allCoords : Option (Fin (n + 2)) → L := fun o => o.elim C.y (coneCoordinates C)
  have hFEval : C.F.eval₂ (aeval (coneCoordinates C)).toRingHom C.y = 0 := (C.minimal C.F).mpr dvd_rfl
  have hIntegralBound : AlgOfSize2 (2 * s + 1) (coneCoordinates C) C.y :=
    ModelDiscriminant.alg_of_size_of_monic_root _ C.F C.monic hF hFEval
  have hw0 : E'.StructuralData (G s) allCoords := by
    refine ⟨?_, ?_, ?_⟩
    · show Fintype.card (Fin (n + 2)) ≤ G s
      simp only [Fintype.card_fin]; omega
    · simp only [Fintype.card_option, Fintype.card_fin]; omega
    · rintro (_ | j)
      · exact alg_of_size_mono2 hs1 hIntegralBound
      · exact alg_of_size_mono2 (by omega) (alg_of_size_one_parameter (coneCoordinates C) j)
  obtain ⟨z, hZSpec, hz, hZFinal⟩ := hFinal E' (G s) (Option (Fin (n + 2))) allCoords hw0
  let scaledTerm : β × α × α → L := fun q => (C.lead : L) * weightedTripleMonomial ρ θ u (transcendentalExtension T w) q
  choose integralPoly hQMem4 hQSize2 hQInt using C.integral
  have hAdjoinGen : ∀ x ∈ IntermediateField.adjoin (gen (coneCoordinates C)) {C.y}, x ∈ gen allCoords := by
    intro x hx
    have hx' : x ∈ IntermediateField.adjoin ℚ (Set.range (coneCoordinates C) ∪ {C.y}) := by
      rw [← IntermediateField.adjoin_adjoin_left ℚ (Set.range (coneCoordinates C)) {C.y},
        IntermediateField.mem_restrictScalars]
      exact hx
    refine IntermediateField.adjoin_le_iff.mpr ?_ hx'
    rintro _ (⟨j, rfl⟩ | h1)
    · exact IntermediateField.subset_adjoin _ _ ⟨some j, rfl⟩
    · rw [Set.mem_singleton_iff.mp h1]
      exact IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have hQGen : ∀ q, scaledTerm q ∈ gen allCoords := by
    intro q
    apply hAdjoinGen
    have hl := C.primal.2
    exact mul_mem (natCast_mem _ _) (mul_mem (mul_mem (mul_mem (hl _) (hl _)) (pow_mem (hl _) _)) (hl _))
  have hCoordMem : ∀ j, coneCoordinates C j ∈ rationalAdjoin allCoords := fun j => Algebra.subset_adjoin ⟨some j, rfl⟩
  have hyR : C.y ∈ rationalAdjoin allCoords := Algebra.subset_adjoin ⟨none, rfl⟩
  have hMonicIntegral : ∀ (W : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (x : L), W.Monic →
      W.eval₂ (aeval (coneCoordinates C)).toRingHom x = 0 → IsIntegral (rationalAdjoin allCoords) x := by
    intro W x hMonic hWx
    let φ : MvPolynomial (Fin (n + 2)) ℤ →+* rationalAdjoin allCoords :=
      (aeval fun j => (⟨coneCoordinates C j, hCoordMem j⟩ : rationalAdjoin allCoords)).toRingHom
    have hφ : (algebraMap (rationalAdjoin allCoords) L).comp φ = (aeval (coneCoordinates C)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [φ]
      · intro i; simp [φ]
    refine ⟨W.map φ, hMonic.map φ, ?_⟩
    rw [Polynomial.eval₂_map, hφ]
    exact hWx
  let κ := (β × α × α) ⊕ Fin (G (G s))
  let x : κ → L := Sum.elim scaledTerm z
  have hκ : Fintype.card κ ≤ G^[3] s := by
    simp only [κ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have ha : card α ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
    have hb : card β ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
    have h1 : card β * card α ≤ G^[1] s := hG.val_prod_le_add hb ha
    have h2 : card β * card α * card α ≤ G^[2] s := hG.val_prod_le_add h1 (hG.up ha (by norm_num))
    exact hG.val_add_le (by rw [← mul_assoc]; exact h2) le_rfl
  have h13 : G s ≤ G^[3] s := it (i := 1) (by norm_num)
  have h23 : G (G s) ≤ G^[3] s := it (i := 2) (by norm_num)
  have hx : ∀ l, x l ∈ gen (fun o : Option E'.τ => o.elim C.y E'.y) ∧
      IsIntegral (rationalAdjoin fun o : Option E'.τ => o.elim C.y E'.y) (x l) ∧ AlgOfSize2 (G^[3] s) E'.y (x l) := by
    rintro (q | i)
    · exact ⟨hQGen q, hMonicIntegral _ _ (hQMem4 q) (hQInt q), alg_of_size_mono2 ((by omega : 2 * s + 1 ≤ G s).trans h13)
        (ModelDiscriminant.alg_of_size_of_monic_root _ _ (hQMem4 q) (hQSize2 q) (hQInt q))⟩
    · exact ⟨(hz i).1, (hz i).2, alg_of_size_mono2 h23 (hZSpec.2.2 i)⟩
  obtain ⟨N, P, W, hNBound, hNLeMul, hDiscrNeZero, hPBound⟩ := hPolyInput3 G hG hT' E' (G^[3] s) C.F C.y κ x
    (by show Fintype.card (Fin (n + 2)) ≤ _; rw [Fintype.card_fin]; exact hn.trans (hG.le_growth_iterate 3 s)) hκ
    C.monic (univariate_bound_mono (hG.le_growth_iterate 3 s) hF) C.minimal hx
  have hIterAdd : G^[40] (G^[3] s) = G^[43] s := (Function.iterate_add_apply G 40 3 s).symm
  rw [hIterAdd] at hNLeMul hPBound
  have hP1 : ∀ l, (P l).eval₂ (aeval (coneCoordinates C)).toRingHom C.y = (N : L) *
      aeval (coneCoordinates C) (C.F.resultant (Polynomial.derivative C.F) C.F.natDegree (C.F.natDegree - 1)) * x l :=
    fun l => (hPBound l).2.2.2.1
  have hWEval : ∀ l, (W l).eval₂ (aeval (coneCoordinates C)).toRingHom ((N : L) * x l) = 0 := fun l => (hPBound l).2.2.2.2
  obtain ⟨hDegBound, hdb⟩ := hDegreeInput12 (Fin (n + 2)) s C.wt C.F C.monic hF C.homogeneous
  set disc := C.F.resultant (Polynomial.derivative C.F) C.F.natDegree (C.F.natDegree - 1) with hPQ2
  let D : MvPolynomial (Fin (n + 2)) ℤ := MvPolynomial.C (N : ℤ) * disc
  have hD0 : D ≠ 0 := mul_ne_zero (by rw [Ne, MvPolynomial.C_eq_zero]; exact_mod_cast hNBound.ne') hDiscrNeZero
  have hDHom : D.IsHomogeneous D.totalDegree := by
    have hh : D.IsHomogeneous (0 + C.F.natDegree * (C.F.natDegree - 1) * C.wt) :=
      (isHomogeneous_C _ _).mul hDegBound
    rw [zero_add] at hh
    rw [hh.totalDegree hD0]
    exact hh
  have hNatDegNe : C.F.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_one_of_monic_natDegree_zero C.monic h0] at hFEval
    simp at hFEval
  have hCMemSpan : Polynomial.C D ∈ Ideal.span {C.F, Polynomial.derivative C.F} := by
    obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant C.F (Polynomial.derivative C.F)
      le_rfl (Polynomial.natDegree_derivative_le C.F) (Or.inl hNatDegNe)
    have hmem : Polynomial.C disc ∈ Ideal.span {C.F, Polynomial.derivative C.F} := by
      rw [hPQ2, ← hpq]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    show Polynomial.C (MvPolynomial.C (N : ℤ) * disc) ∈ _
    rw [Polynomial.C_mul]
    exact Ideal.mul_mem_left _ _ hmem
  have hAevalD : aeval (coneCoordinates C) D = (N : L) * aeval (coneCoordinates C) disc := by simp [D]
  have hAevalDNe : aeval (coneCoordinates C) D ≠ 0 := aeval_ne_zero_of_algebraicIndependent4 C.indep hD0
  let polyFamily2 : Fin (n + 2) ⊕ Option κ → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
    Sum.elim (fun j => Polynomial.C (D * X j))
      (fun o => o.elim (Polynomial.C D * Polynomial.X)
        (Sum.elim (fun q => P (Sum.inl q)) (fun i => Polynomial.C (MvPolynomial.C (N : ℤ)) * P (Sum.inr i))))
  let polyFamily : Fin (n + 2) ⊕ Option κ → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
    Sum.elim (fun j => Polynomial.X - Polynomial.C (X j)) (fun o => o.elim C.F (Sum.elim integralPoly (fun i => W (Sum.inr i))))
  let genVec : Fin (n + 2) ⊕ Option κ → L :=
    Sum.elim (coneCoordinates C) (fun o => o.elim C.y (Sum.elim scaledTerm (fun i => (N : L) * z i)))
  have hEvalFamily : ∀ k, evaluationHom2 C (polyFamily2 k) = aeval (coneCoordinates C) D * genVec k := by
    rintro (j | _ | q | i)
    · simp [evaluationHom2, polyFamily2, genVec]
    · simp [evaluationHom2, polyFamily2, genVec]
    · change (P (Sum.inl q)).eval₂ (aeval (coneCoordinates C)).toRingHom C.y = aeval (coneCoordinates C) D * scaledTerm q
      rw [hP1, hAevalD]
      rfl
    · change (Polynomial.C (MvPolynomial.C (N : ℤ)) * P (Sum.inr i)).eval₂ (aeval (coneCoordinates C)).toRingHom C.y =
        aeval (coneCoordinates C) D * ((N : L) * z i)
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, hP1, hAevalD]
      have hc : (aeval (coneCoordinates C)).toRingHom (MvPolynomial.C (N : ℤ)) = (N : L) := by simp
      rw [hc]
      change (N : L) * ((N : L) * aeval (coneCoordinates C) disc * z i) = (N : L) * aeval (coneCoordinates C) disc * ((N : L) * z i)
      ring
  have hquot : ∀ k, evaluationHom2 C (polyFamily2 k) / aeval (coneCoordinates C) D = genVec k := fun k => by
    rw [hEvalFamily, mul_div_cancel_left₀ _ hAevalDNe]
  have hIterMono : ∀ {g : ℕ}, g ≤ G^[45] s → g ≤ G^[2000] s := fun h => h.trans (it (by norm_num))
  have hNBounded : Bounded2 (G^[43] s) (MvPolynomial.C (N : ℤ) : MvPolynomial (Fin (n + 2)) ℤ) :=
    bounded_C2 _ (by rw [Int.natAbs_natCast]; exact hNLeMul.trans Nat.lt_two_pow_self.le)
  have hEightS2 : 8 * s ^ 2 ≤ G^[43] s := by
    have h1 : 8 ≤ G^[2] s := le_trans (by norm_num) (hG.thousand_le_iterate s)
    have h2 : s ^ 2 ≤ G^[2] s := by
      rw [sq]; exact hG.up (hG.val_prod_le_add (i := 0) le_rfl le_rfl) (by norm_num)
    exact hG.up (hG.val_prod_le_add h1 h2) (by norm_num)
  have hDBounded : Bounded2 (G^[44] s) D :=
    bounded_of_le6 (hG.val_add_le le_rfl hEightS2) (bounded_mul7 hNBounded (bounded_of_le6 le_rfl hdb))
  have hOneLe19 : 1 ≤ G^[44] s := le_trans (by norm_num) (hG.up (hG.thousand_le_iterate s) (by norm_num))
  have hgb : ∀ k, UnivariateCoefficientBound (G^[45] s) (polyFamily2 k) ∧ UnivariateCoefficientBound (G^[45] s) (polyFamily k) := by
    have hIter44Le45 : G^[44] s ≤ G^[45] s := it (by norm_num)
    have hIter43Le45 : G^[43] s ≤ G^[45] s := it (by norm_num)
    rintro (j | _ | q | i)
    · refine ⟨univariateCoefficientBound_C3 (bounded_of_le6 (hG.val_add_le le_rfl hOneLe19) (bounded_mul7 hDBounded (ModelDiscriminant.bounded_X j))),
        univariate_bound_mono (hOneLe19.trans hIter44Le45) (univariate_bound_X_sub_var j)⟩
    · exact ⟨univariate_bound_mono hIter44Le45 (univariate_bound_C_mul_X hDBounded hOneLe19),
        univariate_bound_mono ((hG.le_growth_iterate 45 s)) hF⟩
    · exact ⟨univariate_bound_mono hIter43Le45 (hPBound _).1, univariate_bound_mono (hG.le_growth_iterate 45 s) (hQSize2 q)⟩
    · exact ⟨univariate_bound_mono ((hG.val_add_le (i := 43) (b := s) le_rfl le_rfl).trans hIter44Le45) (univariateCoefficientBound_C_mul2 hNBounded (hPBound _).1),
        univariate_bound_mono hIter43Le45 (hPBound _).2.1⟩
  let e := Fintype.equivFin (Fin (n + 2) ⊕ Option κ)
  let v' : Fin (Fintype.card (Fin (n + 2) ⊕ Option κ)) → L := fun k => genVec (e.symm k)
  have hCardLe : Fintype.card (Fin (n + 2) ⊕ Option κ) ≤ G^[5] s := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    have h1 : n + 2 ≤ G^[4] s := hn.trans (hG.le_growth_iterate 4 s)
    have h2 : Fintype.card κ + 1 ≤ G^[4] s := hG.val_add_le hκ (le_trans (by omega) (hG.le_growth_iterate 3 s))
    exact hG.val_add_le h1 h2
  have hIntegralZ : ∀ i, AlgOfSize2 (G^[45] s) E'.y ((N : L) * z i) := by
    intro i
    have hAlgSize2 : AlgOfSize2 (G^[43] s) E'.y (z i) := alg_of_size_mono2 (h23.trans (it (by norm_num))) (hZSpec.2.2 i)
    have hc := (hMAux E' (G^[43] s) _ _ hAlgSize2 hAlgSize2).2.2.2.2.2 (N : ℤ)
      (by rw [Int.natAbs_natCast]; exact hNLeMul.trans Nat.lt_two_pow_self.le)
    have hAlgSizeMono := alg_of_size_mono2 (hG.lowerTail _).le hAlgSize2
    have hm := (hMAux E' (G (G^[43] s)) _ _ hc hAlgSizeMono).2.1
    rw [Int.cast_natCast] at hm
    refine alg_of_size_mono2 ?_ hm
    rw [← Function.iterate_succ_apply' G 43 s, ← Function.iterate_succ_apply' G 44 s]
  have hVSpec : E'.StructuralData (G^[45] s) v' := by
    refine ⟨?_, ?_, ?_⟩
    · show Fintype.card (Fin (n + 2)) ≤ _
      rw [Fintype.card_fin]; exact hn.trans (hG.le_growth_iterate 45 s)
    · rw [Fintype.card_fin]; exact hCardLe.trans (it (by norm_num))
    · intro k
      show AlgOfSize2 _ (coneCoordinates C) (genVec (e.symm k))
      generalize e.symm k = m
      have h2s : 2 * s + 1 ≤ G^[45] s := hs1.trans (it (i := 1) (by norm_num))
      rcases m with j | _ | q | i
      · exact alg_of_size_mono2 (by omega) (alg_of_size_one_parameter (coneCoordinates C) j)
      · exact alg_of_size_mono2 h2s hIntegralBound
      · exact alg_of_size_mono2 h2s (ModelDiscriminant.alg_of_size_of_monic_root _ _ (hQMem4 q) (hQSize2 q) (hQInt q))
      · exact hIntegralZ i
  obtain ⟨f, hf, hgen⟩ := hMidSpec E' (G^[45] s) _ v' hVSpec
  let rel : ℕ → MvPolynomial (Fin (Fintype.card (Fin (n + 2) ⊕ Option κ))) ℤ := fun i =>
    if h : i < G (G^[45] s) then f ⟨i, h⟩ else 0
  have hIterBig : G (G^[45] s) ≤ G^[2000] s := (hG.growth_le_step le_rfl).trans (it (by norm_num))
  have hVEqQuot : (fun k => evaluationHom2 C (polyFamily2 (e.symm k)) / aeval (coneCoordinates C) D) = v' := funext fun k => hquot _
  have hBaseMem5 : ∀ l, allCoords l ∈ rationalAdjoin v' := by
    rintro (_ | j)
    · exact Algebra.subset_adjoin ⟨e (Sum.inr none), by simp [v', genVec, allCoords]⟩
    · exact Algebra.subset_adjoin ⟨e (Sum.inl j), by simp [v', genVec, allCoords]⟩
  have hVGenIntegral : ∀ k, v' k ∈ gen allCoords ∧ IsIntegral (rationalAdjoin allCoords) (v' k) := by
    intro k
    show genVec (e.symm k) ∈ gen allCoords ∧ IsIntegral (rationalAdjoin allCoords) (genVec (e.symm k))
    generalize e.symm k = m
    rcases m with j | _ | q | i
    · exact ⟨IntermediateField.subset_adjoin _ _ ⟨some j, rfl⟩,
        isIntegral_algebraMap (x := (⟨coneCoordinates C j, hCoordMem j⟩ : rationalAdjoin allCoords))⟩
    · exact ⟨IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩, isIntegral_algebraMap (x := (⟨C.y, hyR⟩ : rationalAdjoin allCoords))⟩
    · exact ⟨hQGen q, hMonicIntegral _ _ (hQMem4 q) (hQInt q)⟩
    · refine ⟨mul_mem (natCast_mem _ N) (hz i).1, ?_⟩
      have h := (isIntegral_algebraMap (R := rationalAdjoin allCoords) (A := L) (x := (N : rationalAdjoin allCoords))).mul (hz i).2
      simpa [genVec] using h
  have hclosed : ∀ y ∈ gen allCoords, IsIntegral (rationalAdjoin allCoords) y → y ∈ rationalAdjoin v' := by
    intro y hy hi
    have hle : rationalAdjoin allCoords ≤ rationalAdjoin v' := Algebra.adjoin_le (Set.range_subset_iff.mpr hBaseMem5)
    have hN' : (N : L) ≠ 0 := by exact_mod_cast hNBound.ne'
    have hZMemAdjoin : ∀ i, z i ∈ rationalAdjoin v' := by
      intro i
      have h1 : (N : L) * z i ∈ rationalAdjoin v' :=
        Algebra.subset_adjoin ⟨e (Sum.inr (some (Sum.inr i))), by simp [v', genVec]⟩
      have h2 : z i = ((N : ℚ)⁻¹ : ℚ) • ((N : L) * z i) := by
        rw [Rat.smul_def]; push_cast; field_simp
      rw [h2]
      exact Subalgebra.smul_mem _ h1 _
    have hmem := hZFinal y hy hi
    clear hy hi
    induction hmem using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      exact hZMemAdjoin i
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha =>
      rw [Algebra.smul_def]
      exact mul_mem (hle r.2) ha
  refine ⟨D, Fintype.card (Fin (n + 2) ⊕ Option κ), fun k => polyFamily2 (e.symm k), fun k => polyFamily (e.symm k),
    fun j => e (Sum.inl j), fun q => e (Sum.inr (some (Sum.inl q))), rel,
    ⟨bounded_of_le6 (hG.up le_rfl (by norm_num : 44 ≤ 2000)) hDBounded, hIterMono (hCardLe.trans (it (by norm_num))),
      fun k => ⟨univariate_bound_mono (hIterMono le_rfl) (hgb _).1, univariate_bound_mono (hIterMono le_rfl) (hgb _).2⟩,
      fun i => ?_, fun i hi => ?_⟩, hD0, hDHom, hCMemSpan, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    by_cases h : i < G (G^[45] s)
    · simp only [rel, dif_pos h]
      exact bounded_of_le6 hIterBig (hf _).2
    · simp only [rel, dif_neg h]
      exact ModelDiscriminant.bounded_zero _
  · simp only [rel, dif_neg (by omega : ¬ i < G (G^[45] s))]
  ·
    intro k
    show (polyFamily (e.symm k)).Monic
    generalize e.symm k = m
    rcases m with j | _ | q | i
    · exact Polynomial.monic_X_sub_C _
    · exact C.monic
    · exact hQMem4 q
    · exact (hPBound _).2.2.1
  · intro j
    simp only [Equiv.symm_apply_apply]
    exact hEvalFamily (Sum.inl j)
  · intro q
    simp only [Equiv.symm_apply_apply]
    exact hEvalFamily (Sum.inr (some (Sum.inl q)))
  ·
    intro k
    show (polyFamily (e.symm k)).eval₂ (aeval (coneCoordinates C)).toRingHom (evaluationHom2 C (polyFamily2 (e.symm k)) / aeval (coneCoordinates C) D) = 0
    rw [hquot]
    generalize e.symm k = m
    rcases m with j | _ | q | i
    · change (Polynomial.X - Polynomial.C (MvPolynomial.X j) : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)).eval₂ (aeval (coneCoordinates C)).toRingHom (coneCoordinates C j) = 0
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
      simp
    · exact hFEval
    · exact hQInt q
    · exact hWEval (Sum.inr i)
  · rw [hVEqQuot, ker_aeval_eq_span_of_generators v' f (fun j => (hf j).1) hgen]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span ⟨j.1, by simp only [rel, dif_pos j.2]⟩
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases h : i < G (G^[45] s)
      · simp only [rel, dif_pos h]
        exact Ideal.subset_span ⟨_, rfl⟩
      · simp only [rel, dif_neg h, map_zero]
        exact zero_mem _
  · rw [hVEqQuot]
    exact hClosure31 L (Option (Fin (n + 2))) _ allCoords v' hBaseMem5 hVGenIntegral hclosed

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFromCone.IntegralPresentationExists
