/- Reading edition
Uses weighted homogeneous components and bounded specialization equations to represent
point coordinates by integer polynomials that become homogeneous after substituting
auxiliary constants.
-/

module
public import P.Consequences.B.BoundedSpecializationAndFrameMonotonicity
public import P.Consequences.G.GeneratedFieldMembershipByAutomorphisms
public import P.Consequences.I.IntegralityFromArithmeticTranslates
public import P.Consequences.A.AlgebraicSizeBaseChangeAndUniqueness
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.PolynomialQuotientMapStatement
open MvPolynomial ArithmeticCore.V.Vojta

private theorem three_mul_add_one_le_growth3 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : 3 * b + 1 ≤ G b := by
  have h1 := hG.2 b
  have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

private theorem exceptional_map2 {g : ℕ} {σ F F' : Type} [CommRing F] [CommRing F'] (f : F →+* F') {t : σ → F}
    (h : Exceptional2 g t) : Exceptional2 g fun i => f (t i) := by
  obtain ⟨H, hHNeZero7, hHSpec18, hH⟩ := h
  refine ⟨H, hHNeZero7, hHSpec18, ?_⟩
  have h1 := AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℤ) t f.toIntAlgHom) H
  rw [AlgHom.comp_apply, hH, map_zero] at h1
  simpa using h1.symm

private theorem algOfSize_of_exceptional2 {g : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : Exceptional2 g fun _ : Unit => x) : AlgOfSize2 g y x := by
  obtain ⟨H, hHNeZero7, hHSpec18, hH⟩ := h
  refine ⟨rename (fun _ : Unit => (none : Option τ)) H, fun h0 => hHNeZero7 ?_,
    (polynomial_bound_properties2 Unit (Option τ) g g H H).2.2.2.2.2.2.2.2.2.1 hHSpec18 _, ?_⟩
  · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    exact hH

private theorem isAlgebraic_of_le2 {Ω : Type} [Field Ω] [Algebra ℚ Ω] {F F' : IntermediateField ℚ Ω} (h : F ≤ F')
    {x : Ω} (hx : IsAlgebraic F x) : IsAlgebraic F' x :=
  IsAlgebraic.tower_top_of_subalgebra_le (IntermediateField.toSubalgebra_le_toSubalgebra.2 h) hx

private theorem bounded_weighted_homogeneous_component {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (w : σ → ℕ) (k : ℕ) : Bounded2 g (weightedHomogeneousComponent w k P) := by
  classical
  have hsub : (weightedHomogeneousComponent w k P).support ⊆ P.support := by
    intro d hd
    rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hd
    rw [mem_support_iff]
    split_ifs at hd
    · exact hd
    · exact absurd rfl hd
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hP.1, le_trans ?_ hP.2⟩
  calc ∑ a ∈ (weightedHomogeneousComponent w k P).support, ((weightedHomogeneousComponent w k P).coeff a).natAbs
      ≤ ∑ a ∈ (weightedHomogeneousComponent w k P).support, (P.coeff a).natAbs :=
        Finset.sum_le_sum fun a _ => by rw [coeff_weightedHomogeneousComponent]; split_ifs <;> simp
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub

private def inlWeight (σ κ : Type) : σ ⊕ κ → ℕ := Sum.elim (fun _ => 1) fun _ => 0

private theorem sum_left_weight_components_eq {σ κ : Type} {D : ℕ} {P : MvPolynomial (σ ⊕ κ) ℤ}
    (hP : P.totalDegree ≤ D) :
    ∑ k ∈ Finset.range (D + 1), weightedHomogeneousComponent (inlWeight σ κ) k P = P := by
  classical
  ext d
  rw [coeff_sum]
  simp only [coeff_weightedHomogeneousComponent]
  rw [Finset.sum_ite_eq]
  split_ifs with hd
  · rfl
  · symm
    by_contra h0
    apply hd
    rw [Finset.mem_range, Nat.lt_succ_iff]
    refine le_trans ?_ (le_trans (le_totalDegree (mem_support_iff.2 h0)) hP)
    rw [Finsupp.weight_apply]
    refine Finsupp.sum_le_sum fun i _ => ?_
    cases i <;> simp [inlWeight]

private theorem exists_bounded_left_homogenization {σ κ : Type} (o : σ) {g : ℕ} {P : MvPolynomial (σ ⊕ κ) ℤ} (hP : Bounded2 g P) :
    ∃ Q : MvPolynomial (σ ⊕ κ) ℤ, Bounded2 (3 * g + 1) Q ∧ IsWeightedHomogeneous (inlWeight σ κ) Q g ∧
      ∀ (R : Type) [CommRing R] (x : σ ⊕ κ → R), x (Sum.inl o) = 1 → aeval x Q = aeval x P := by
  classical
  have hL := polynomial_bound_properties2 (σ ⊕ κ) (σ ⊕ κ) g g P P
  refine ⟨∑ k ∈ Finset.range (g + 1), X (Sum.inl o) ^ (g - k) * weightedHomogeneousComponent (inlWeight σ κ) k P,
    ?_, ?_, ?_⟩
  · have hRangeBounded : ∀ k ∈ Finset.range (g + 1), Bounded2 (2 * g)
        (X (Sum.inl o) ^ (g - k) * weightedHomogeneousComponent (inlWeight σ κ) k P) := by
      intro k _
      have hX := (polynomial_bound_properties2 (σ ⊕ κ) (σ ⊕ κ) 1 1 (X (Sum.inl o)) (X (Sum.inl o))).2.2.2.2.2.2.2.1
        ((polynomial_bound_properties2 (σ ⊕ κ) (σ ⊕ κ) 1 1 0 0).2.2.1 (Sum.inl o)) (g - k)
      have hm := (polynomial_bound_properties2 (σ ⊕ κ) (σ ⊕ κ) ((g - k) * 1) g (X (Sum.inl o) ^ (g - k))
        (weightedHomogeneousComponent (inlWeight σ κ) k P)).2.2.2.2.2.2.1 hX
        (bounded_weighted_homogeneous_component hP _ k)
      exact hm.mono (by omega)
    have hs := ((polynomial_bound_properties2 (σ ⊕ κ) ℕ (2 * g) (2 * g) P P).2.2.2.2.2.2.2.2.2.2.2.2.1
      (Finset.range (g + 1))
      (fun k => X (Sum.inl o) ^ (g - k) * weightedHomogeneousComponent (inlWeight σ κ) k P)
      hRangeBounded).1
    rw [Finset.card_range] at hs
    exact hs.mono (by omega)
  · refine IsWeightedHomogeneous.sum _ _ _ fun k hk => ?_
    have hk' : k ≤ g := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have h1 := ((isWeightedHomogeneous_X ℤ (inlWeight σ κ) (Sum.inl o)).pow (g - k)).mul
      (weightedHomogeneousComponent_isWeightedHomogeneous (w := inlWeight σ κ) k P)
    convert h1 using 1
    simp [inlWeight]
    omega
  · intro R _ x hx
    have hDegPLe : P.totalDegree ≤ g := hP.1
    conv_rhs => rw [← sum_left_weight_components_eq hDegPLe]
    simp [map_sum, hx]

private theorem homogeneous_of_left_weight_subst {σ κ R : Type} [CommRing R] {n : ℕ}
    {φ : MvPolynomial (σ ⊕ κ) ℤ} (hφ : IsWeightedHomogeneous (inlWeight σ κ) φ n) (c : κ → R) :
    (aeval (Sum.elim X fun i => C (c i)) φ : MvPolynomial σ R).IsHomogeneous n := by
  classical
  rw [φ.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial]
  have hw : Finsupp.weight (inlWeight σ κ) d = n := hφ (mem_support_iff.1 hd)
  have hMonomialHomog : IsHomogeneous
      (d.prod fun i k => (Sum.elim X (fun i => C (c i)) i : MvPolynomial σ R) ^ k) n := by
    rw [← hw, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
    refine IsHomogeneous.prod _ _ _ fun i _ => ?_
    cases i with
    | inl j => simpa [inlWeight] using (isHomogeneous_X R j).pow (d (Sum.inl j))
    | inr j => simpa [inlWeight] using (isHomogeneous_C σ (c j)).pow (d (Sum.inr j))
  have hC : IsHomogeneous (algebraMap ℤ (MvPolynomial σ R) (φ.coeff d)) 0 := by
    rw [eq_intCast, ← map_intCast (C : R →+* MvPolynomial σ R)]
    exact isHomogeneous_C σ _
  simpa using hC.mul hMonomialHomog

theorem exists_bounded_homogeneous_point_reps {G : ℕ → ℕ} (hG : Good G) (hT : QuantitativeInputs G) (hGrowthAux20 : BoundedSpecializationEquations G) (S : ProductCompatibility)
    {g m : ℕ} (hgm : g ≤ m) (hr : S.r + 1 ≤ g) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    {Z : S.G.RationalPoint2 K₀} {chartIndex4 : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀}
    {T₀ : Finset (Fin (S.r + 1))} (hDataZ : S.PointOfSize g Z chartIndex4 ζ T₀) (Ω : Type) [Field Ω] [CharZero Ω]
    [IsAlgClosed Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Algebra K₀ Ω]
    [IsScalarTower S.E K₀ Ω] {Ψ : S.G.RationalPoint2 Ω} {o' : Fin (S.r + 1)}
    {y : Fin (S.r + 1) → Ω} (hy : S.ω.InChart2 o' y) (hΨ : Ψ.Has2 y)
    (hBoundE2 : ∀ l, AlgOfSize2 m (fun t : T₀ => algebraMap K₀ Ω (ζ t)) (y l))
    (hfix : ∀ σ : Ω ≃ₐ[S.E] Ω, (∀ l, σ (algebraMap K₀ Ω (ζ l)) = algebraMap K₀ Ω (ζ l)) →
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) Ψ = Ψ) :
    ∃ (κ : Type) (_ : Fintype κ) (c : κ → S.E) (d : ℕ) (A : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ κ) ℤ),
      Fintype.card κ ≤ G^[6] m ∧ (∀ i, Exceptional2 (G^[6] m) fun _ : Unit => c i) ∧
      (∀ l, Bounded2 (G^[6] m) (A l)) ∧
      (∀ l, (aeval (Sum.elim X fun i => C (c i)) (A l) : MvPolynomial (Fin (S.r + 1)) S.E).IsHomogeneous d) ∧
      Ψ.Has2 fun l => aeval (Sum.elim (fun j => algebraMap K₀ Ω (ζ j)) fun i => algebraMap S.E Ω (c i)) (A l) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hL := growth_closure_properties_hold G hG
  have hle : ∀ i j, i ≤ j → G^[i] m ≤ G^[j] m := fun i j h => hL.2.2.2.1 i j m m h le_rfl
  have hm1 : m ≤ G m := (hL.1 m).le
  have hr : S.r + 1 ≤ m := hr.trans hgm
  set ξ : Fin (S.r + 1) → Ω := fun l => algebraMap K₀ Ω (ζ l) with hξ
  set xiRestricted : T₀ → Ω := fun t => ξ t with hXiAux9
  have hXiBaseOne : ξ chartIndex4 = 1 := by simp [ξ, hDataZ.1.2.1]
  have hind : AlgebraicIndependent S.E xiRestricted :=
    hDataZ.2.2.1.map' (f := IsScalarTower.toAlgHom S.E K₀ Ω) (algebraMap K₀ Ω).injective
  have hIndepRat : AlgebraicIndependent ℚ xiRestricted := (S.algebraic_independent_iff_rat xiRestricted).1 hind
  have hXiAlgOfSize : ∀ l, AlgOfSize2 g xiRestricted (ξ l) := fun l => by
    have e : (fun o : Option T₀ => o.elim (ξ l) xiRestricted) =
        fun o => algebraMap K₀ Ω (o.elim (ζ l) fun t : T₀ => ζ t) := by
      funext o
      cases o <;> rfl
    change Exceptional2 g _
    rw [e]
    exact exceptional_map2 _ (hDataZ.2.2.2 l)
  have hYAlgebraic : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range xiRestricted)) (y l) := fun l =>
    DifferenceEquationsReduction.is_algebraic_adjoin_of_alg_of_size2 hIndepRat (hBoundE2 l)
  have hFixXiFixY : ∀ σ : Ω ≃ₐ[S.E] Ω, (∀ l, σ (ξ l) = ξ l) → ∀ l, σ (y l) = y l := by
    intro σ hσ l
    have h1 := S.G.map_has_coords S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) hΨ
    rw [hfix σ hσ] at h1
    have h2 := IntegralApproximationReduction.normalized_rep_unique hΨ h1 hy.2.1 (by simp [hy.2.1])
    exact (congrFun h2 l).symm
  set xiCombined : S.E ⊕ Fin (S.r + 1) → Ω := Sum.elim (fun e => algebraMap S.E Ω e) ξ with hValE2
  have hAdjoinLeGen : IntermediateField.adjoin ℚ (Set.range xiRestricted) ≤ gen xiCombined :=
    IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨t, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr t, rfl⟩)
  have hYMemGen : ∀ l, y l ∈ gen xiCombined := fun l =>
    IntegralApproximationReduction.mem_gen_of_algebraic_of_fixed (k := S.E) xiCombined
      (fun c => IntermediateField.subset_adjoin _ _ ⟨Sum.inl c, rfl⟩) (y l)
      (isAlgebraic_of_le2 hAdjoinLeGen (hYAlgebraic l)) (fun σ hσ => hFixXiFixY σ (fun j => hσ (Sum.inr j)) l)
  have hcard : Fintype.card (Fin (S.r + 1) ⊕ Fin (S.r + 1)) + Fintype.card T₀ ≤ G m := by
    have hT : T₀.card ≤ S.r + 1 := by simpa using T₀.card_le_univ
    have := three_mul_add_one_le_growth3 hG m
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  have hsize : ∀ l, AlgOfSize2 (G m) xiRestricted (Sum.elim ξ y l) := by
    intro l
    cases l with
    | inl j => exact (hXiAlgOfSize j).mono (hgm.trans hm1)
    | inr j => exact (hBoundE2 j).mono hm1
  obtain ⟨V, s, hV, -, hs, hspec⟩ :=
    hGrowthAux20 (G m) (Fin (S.r + 1) ⊕ Fin (S.r + 1)) T₀ S.E Ω xiRestricted (Sum.elim ξ y) hcard hind hsize
  have hGaloisFixS : ∀ σ : Ω ≃ₐ[ℚ] Ω, (∀ t ∈ V, σ (algebraMap S.E Ω t) = algebraMap S.E Ω t) → ∀ q ∈ s,
      ∀ x : Fin (S.r + 1) ⊕ Fin (S.r + 1) → Ω, aeval (fun i => σ (x i)) q = σ (aeval x q) := by
    intro σ hσ q hq x
    simp only [aeval_def, eval₂_eq, map_sum, map_mul, map_prod, map_pow]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hσ _ ((hs q hq).2 d)]
  let φ : MvPolynomial (S.E ⊕ Fin (S.r + 1)) ℚ →ₐ[ℚ]
      MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E :=
    aeval (Sum.elim (fun e => C e) fun j => X (Sum.inl j))
  have hφ : ∀ (x : Fin (S.r + 1) ⊕ Fin (S.r + 1) → Ω) (p : MvPolynomial (S.E ⊕ Fin (S.r + 1)) ℚ),
      aeval x (φ p) = aeval (Sum.elim (fun e => algebraMap S.E Ω e) fun j => x (Sum.inl j)) p := by
    intro x p
    have h := AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℚ)
      (Sum.elim (fun e : S.E => (C e : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.E))
        fun j => X (Sum.inl j))
      ((aeval x).restrictScalars ℚ)) p
    rw [AlgHom.comp_apply] at h
    refine h.trans (congrArg (fun F => aeval F p) (funext fun i => ?_))
    cases i <;> simp
  have hFixingAut : ∀ σ : Ω ≃ₐ[ℚ] Ω, (∀ t ∈ V, σ (algebraMap S.E Ω t) = algebraMap S.E Ω t) →
      (∀ j, σ (ξ j) = ξ j) → ∀ l, σ (y l) = y l := by
    intro σ hSigmaFixBase hSigmaFixXi l
    have hSpecializes : SpecializesPolynomialRelations S.E (Sum.elim ξ y) (fun i => σ (Sum.elim ξ y i)) :=
      (hspec Ω _).1 fun q hq => by rw [hGaloisFixS σ hSigmaFixBase q hq, (hspec Ω _).2 (fun _ h => h) q hq, map_zero]
    obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_range_iff ℚ xiCombined (y l)).1 (hYMemGen l)
    by_cases hqEvalZero : aeval xiCombined q = 0
    · rw [hpq, hqEvalZero, div_zero, map_zero]
    have hrel : aeval (Sum.elim ξ y) (φ q * X (Sum.inr l) - φ p) = 0 := by
      rw [map_sub, map_mul, aeval_X, hφ, hφ]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← hValE2]
      have h1 : aeval xiCombined q * (aeval xiCombined p / aeval xiCombined q) = aeval xiCombined p := by field_simp
      rw [← hpq] at h1
      rw [h1, sub_self]
    have hRelEval := hSpecializes _ hrel
    rw [map_sub, map_mul, aeval_X, hφ, hφ] at hRelEval
    simp only [Sum.elim_inl, Sum.elim_inr, hSigmaFixXi] at hRelEval
    rw [← hValE2] at hRelEval
    have hy' : y l * aeval xiCombined q = aeval xiCombined p := by rw [hpq]; field_simp
    apply mul_right_cancel₀ hqEvalZero
    linear_combination hRelEval - hy'
  set w' : Fin (S.r + 1) ⊕ V → Ω := Sum.elim ξ fun t => algebraMap S.E Ω t with hw'
  have hle' : IntermediateField.adjoin ℚ (Set.range xiRestricted) ≤ gen w' :=
    IntermediateField.adjoin_le_iff.2 (by
      rintro _ ⟨t, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl t, rfl⟩)
  have hmem : ∀ l, y l ∈ gen w' := fun l =>
    IntegralApproximationReduction.mem_gen_of_algebraic_of_fixed (k := ℚ) w' (fun q => IntermediateField.algebraMap_mem _ q) (y l)
      (isAlgebraic_of_le2 hle' (hYAlgebraic l))
      (fun σ hσ => hFixingAut σ (fun t ht => hσ (Sum.inr ⟨t, ht⟩)) (fun j => hσ (Sum.inl j)) l)
  let B : IndependentParameterField := { K := Ω, τ := T₀, y := xiRestricted, indep := hIndepRat }
  have hGradedFamily : B.StructuralData (G^[3] m) w' := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card T₀ ≤ _
      rw [Fintype.card_coe]
      have hT : T₀.card ≤ S.r + 1 := by simpa using T₀.card_le_univ
      exact (hT.trans hr).trans (hle 0 3 (by omega))
    · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
      exact (hL.2.2.2.2.1 2 m _ _ (hr.trans (hle 0 2 (by omega))) hV.1).1
    · intro i
      cases i with
      | inl j => exact (hXiAlgOfSize j).mono ((hgm.trans (hle 0 3 (by omega))))
      | inr t =>
        exact AlgOfSize2.mono (hle 2 3 (by omega))
          (algOfSize_of_exceptional2 (exceptional_map2 (algebraMap S.E Ω) (hV.2 t t.2)))
  choose a b ha hb hbNe11 hab using fun l =>
    hT.1.2.2.2.2.1 B (G^[3] m) (Fin (S.r + 1) ⊕ V) w' (y l) hGradedFamily
      ((hBoundE2 l).mono (hle 0 3 (by omega))) (hmem l)
  let A' : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ V) ℤ :=
    fun l => a l * ∏ j ∈ Finset.univ.erase l, b j
  have hu : ∏ j, aeval w' (b j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hbNe11 j
  have hEvalSpec5 : Ψ.Has2 fun l => aeval w' (A' l) := by
    have h1 := hΨ.smul hu
    convert h1 using 1
    funext l
    simp only [A', map_mul, map_prod, Pi.smul_apply, smul_eq_mul, ← hab l]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => aeval w' (b j)) (Finset.mem_univ l)]
    ring
  have hFamilyProp : ∀ l, Bounded2 (G^[5] m) (A' l) := by
    intro l
    have hp := ((polynomial_bound_properties2 (Fin (S.r + 1) ⊕ V) (Fin (S.r + 1)) (G^[4] m) (G^[4] m) (a l)
      (a l)).2.2.2.2.2.2.2.2.2.2.2.2.1 (Finset.univ.erase l) b fun j _ => hb j).2
    have hm := (polynomial_bound_properties2 (Fin (S.r + 1) ⊕ V) (Fin (S.r + 1)) (G^[4] m) _ (a l)
      _).2.2.2.2.2.2.1 (ha l) hp
    refine hm.mono ?_
    have hc : (Finset.univ.erase l).card + 1 ≤ G^[4] m := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
      exact (by omega : S.r + 1 ≤ m).trans (hle 0 4 (by omega))
    have := (hL.2.2.2.2.1 4 m _ _ hc le_rfl).2.1
    nlinarith
  choose Q hQb hQBound37 hQe using fun l => exists_bounded_left_homogenization (κ := V) chartIndex4 (hFamilyProp l)
  refine ⟨V, inferInstance, fun t => t, G^[5] m, Q, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_coe]
    exact hV.1.trans (hle 2 6 (by omega))
  · exact fun i => (hV.2 i i.2).mono (hle 2 6 (by omega))
  · intro l
    refine (hQb l).mono ?_
    have := three_mul_add_one_le_growth3 hG (G^[5] m)
    rwa [← Function.iterate_succ_apply' G 5 m] at this
  · exact fun l => homogeneous_of_left_weight_subst (hQBound37 l) _
  · convert hEvalSpec5 using 2 with l
    exact hQe l Ω w' hXiBaseOne

end ArithmeticResults.LogCotangent2.PolynomialQuotientMapStatement
