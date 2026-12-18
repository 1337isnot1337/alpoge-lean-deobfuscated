/- Reading edition
Transfers algebraic size bounds across embeddings and changes of independent generators,
and obtains bounded solutions of consistent linear systems.
Warning: `hYNonneg` is the defining equation for the lifted generators, not a
nonnegativity fact. `hStrictAtK` is the choice equation for the transcendence basis
coordinates. `hDetEq29` carries two meanings here: a determinant is nonzero in the
linear solution argument, and a determinant equals a logarithmic Jacobian later.
-/

module
public import P.Vojta.P.PlaceSumCompatibilityAndHeightReductions
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.F.FieldTowerDerivationCoordinates
public import P.Vojta.S.SpecialisedTangentFramesPart2
public import P.Vojta.A.AlgebraicSizeUnderBasisChange
public import P.Vojta.B.BoundedLinearSolutionsByMaximalMinors
public import P.Vojta.I.IntegerPolynomialBoundProperties

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Main7.Compatibility.TowerPlaceSumComparison
open StatementData NumberField MvPolynomial Module ArithmeticCore.V.Vojta
open Fintype (card)

theorem aeval_comp_ring_hom5 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (y : τ → K)
    (H : MvPolynomial τ ℤ) : aeval (fun i => f (y i)) H = f (aeval y H) := by
  rw [map_aeval, RingHom.ext_int (f.comp (algebraMap ℤ K)) (algebraMap ℤ L)]
  rfl

theorem alg_of_size_map2 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) {y : τ → K} {x : K} {g : ℕ}
    (h : AlgOfSize2 g y x) : AlgOfSize2 g (fun i => f (y i)) (f x) := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have : (fun o : Option τ => o.elim (f x) fun i => f (y i)) = fun o => f (o.elim x y) := by
    funext o
    cases o <;> rfl
  rw [this, aeval_comp_ring_hom5, he, map_zero]

theorem alg_of_size_of_injective_map2 {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (hf : Function.Injective f)
    {y : τ → K} {x : K} {g : ℕ} (h : AlgOfSize2 g (fun i => f (y i)) (f x)) : AlgOfSize2 g y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, hf ?_⟩
  have : (fun o : Option τ => o.elim (f x) fun i => f (y i)) = fun o => f (o.elim x y) := by
    funext o
    cases o <;> rfl
  rw [this, aeval_comp_ring_hom5] at he
  rw [he, map_zero]

theorem alg_of_size_of_injective_reindex {ρ τ K : Type} [CommRing K] {y' : ρ → K} {y : τ → K} (e : ρ → τ)
    (he : Function.Injective e) (hy : ∀ j, y (e j) = y' j) {x : K} {g : ℕ} (h : AlgOfSize2 g y' x) :
    AlgOfSize2 g y x := by
  obtain ⟨H, hH, hb, hHEq⟩ := h
  refine ⟨rename (Option.map e) H, ?_, ?_, ?_⟩
  · exact fun h0 => hH (rename_injective _ (Option.map_injective he) (h0.trans (map_zero _).symm))
  · exact ArithmeticCore.V.Vojta.ExplicitBoundsAndTwoVarietyInputs.SpecialisedFrameBound.bounded_rename25 (Option.map_injective he) hb
  · have hc : ((fun o : Option τ => o.elim x y) ∘ Option.map e) = fun o => o.elim x y' := by
      funext o
      cases o
      · rfl
      · exact hy _
    rw [aeval_rename, hc]
    exact hHEq

theorem alg_of_size_parameter {τ K : Type} [CommRing K] (y : τ → K) (i : τ) : AlgOfSize2 2 y (y i) := by
  refine ⟨X none + -X (some i), fun h => ?_, PolynomialBoundProperties.bounded_add2 (PolynomialBoundProperties.bounded_X _)
    (PolynomialBoundProperties.bounded_neg2 (PolynomialBoundProperties.bounded_X _)), by simp⟩
  have := congrArg (MvPolynomial.eval fun o : Option τ => o.elim (1 : ℤ) fun _ => 0) h
  simp at this

theorem alg_of_size_one {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize2 2 y 1 := by
  refine ⟨X none + C (-1), fun h => ?_, PolynomialBoundProperties.bounded_add2 (PolynomialBoundProperties.bounded_X _)
    (PolynomialBoundProperties.bounded_c_of_nat_abs_le (by norm_num)), by simp⟩
  have := congrArg (MvPolynomial.eval fun _ : Option τ => (0 : ℤ)) h
  simp at this

theorem coord_ne_zero_of_log_jacobian_det_ne_zero {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {u : ι → K} (h : logJacobianDet d u ≠ 0) (i : ι) : u i ≠ 0 := by
  intro h0
  apply h
  unfold logJacobianDet
  exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0]

theorem exists_bounded_linear_solution {G : ℕ → ℕ} (hG : Good G) (hSizeBounds6 : Size2.ArithmeticSizeBounds G) (hR : Size2.QuotientClosure G) (E : IndependentParameterField)
    (g : ℕ) {μ ι : Type} [Fintype ι] (A : μ → ι → E.K) (b : μ → E.K) (hι : card ι ≤ g)
    (hA : ∀ m j, AlgOfSize2 g E.y (A m j)) (hb : ∀ m, AlgOfSize2 g E.y (b m))
    (hSolvable7 : ∃ c : ι → E.K, ∀ m, ∑ j, A m j * c j = b m) :
    ∃ c : ι → E.K, (∀ j, AlgOfSize2 (G (G (G g))) E.y (c j)) ∧ ∀ m, ∑ j, A m j * c j = b m := by
  classical
  obtain ⟨c', hc'⟩ := hSolvable7
  obtain ⟨r, f, e, hDetEq29, hAEq⟩ := Size2.BoundedLinearSystemSolution.exists_nonsingular_minor_spanning_rows2 A
  set M : Matrix (Fin r) (Fin r) E.K := Matrix.of fun k k' => A (f k) (e k')
  have he : Function.Injective e := by
    intro k k' hIndexRelation
    by_contra hNonzero
    exact hDetEq29 (Matrix.det_zero_of_column_eq hNonzero fun i => by simp [M, hIndexRelation])
  let c0 : Fin r → E.K := M.det⁻¹ • M.cramer (b ∘ f)
  let c : ι → E.K := Function.extend e c0 0
  have hsum : ∀ v : ι → E.K, ∑ j, v j * c j = ∑ k, v (e k) * c0 k := by
    intro v
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨e, he⟩)), Finset.sum_map]
    · simp [c, he.extend_apply]
    · intro j _ hj
      have hj' : ¬∃ k, e k = j := by
        rintro ⟨k, rfl⟩
        exact hj (by simp)
      simp [c, Function.extend_apply' _ _ _ hj']
  have hRowEq : ∀ k, ∑ j, A (f k) j * c j = b (f k) := by
    intro k
    have hmul : M.mulVec c0 = b ∘ f := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, inv_smul_smul₀ hDetEq29]
    have hk := congrFun hmul k
    rw [hsum]
    simpa [M, Matrix.mulVec, dotProduct] using hk
  refine ⟨c, fun j => ?_, fun m => ?_⟩
  · by_cases hj : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := hj
      have hcard : Fintype.card (Fin r) ≤ g := (Fintype.card_le_of_injective e he).trans hι
      have hMSize : ∀ k₁ k₂, AlgOfSize2 g E.y (M k₁ k₂) := fun k₁ k₂ => hA (f k₁) (e k₂)
      have hentry : ∀ k₁ k₂, AlgOfSize2 g E.y (M.updateCol k (b ∘ f) k₁ k₂) := by
        intro k₁ k₂
        rw [Matrix.updateCol_apply]
        split_ifs
        · exact hb (f k₁)
        · exact hMSize k₁ k₂
      have hCramer : c (e k) = M.det⁻¹ * (M.updateCol k (b ∘ f)).det := by
        simp [c, he.extend_apply, c0, Matrix.cramer_apply]
      rw [hCramer]
      have hd := (hR E g (Fin r)).2 M hcard hMSize
      have hn := (hR E g (Fin r)).2 _ hcard hentry
      have hinv := (hSizeBounds6 E (G g) _ _ hd hd).2.2.2.1
      have hn' := Size2.BoundedLinearSystemSolution.alg_of_size_mono2 (Size2.BoundedLinearSystemSolution.le_growth20 hG (G g)) hn
      exact (hSizeBounds6 E (G (G g)) _ _ hinv hn').2.1
    · have hc : c j = 0 := by
        simp [c, Function.extend_apply' _ _ _ hj]
      rw [hc]
      exact Size2.BoundedLinearSystemSolution.alg_of_size_zero _ (by have := hG.add_two_le_growth (G (G g)); omega)
  · obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun E.K).mp (hAEq m)
    have hRowComb : ∀ v : ι → E.K, ∑ j, A m j * v j = ∑ k, l k * ∑ j, A (f k) j * v j := by
      intro v
      rw [← hl]
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    rw [hRowComb, ← hc', hRowComb]
    simp only [hRowEq, hc']

theorem alg_of_size_trans_independent {G : ℕ → ℕ} (hG : Good G) (hD : Size2.HasTranscendenceBound G) {K τ ρ : Type} [Field K] [CharZero K]
    [Fintype τ] [Fintype ρ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {y' : ρ → K}
    (hy' : AlgebraicIndependent ℚ y') {g : ℕ} (hcard : card τ + card ρ + 1 ≤ g)
    (hsize : ∀ j, AlgOfSize2 g y (y' j)) {f : K} (hf : AlgOfSize2 (G g) y' f) : AlgOfSize2 (G (G g)) y f := by
  classical
  set t : Set K := Set.range y' ∪ Set.range y with ht
  have hSetAlgSize : ∀ v ∈ t, AlgOfSize2 g y v := by
    rintro v (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · exact hsize j
    · exact Size2.ScalarExtensionEquiv.alg_of_size_mono2 (by have := Fintype.card_pos_iff.mpr ⟨i⟩; omega) (alg_of_size_parameter y i)
  obtain ⟨u, huSubset, hu⟩ := exists_maximal_algebraicIndependent (R := ℚ) (Set.range y') t Set.subset_union_left
    hy'.to_subtype_range
  have hut : u ⊆ t := hu.prop.2
  have hind : AlgebraicIndependent ℚ ((↑) : u → K) := hu.prop.1
  have hfin : u.Finite := ((Set.finite_range y').union (Set.finite_range y)).subset hut
  let _ : Fintype u := hfin.fintype
  have halg : ∀ v ∈ t, IsAlgebraic (Algebra.adjoin ℚ (Set.range ((↑) : u → K))) v := by
    intro v hWitness
    rw [Subtype.range_coe]
    by_contra h
    have hvu : v ∉ u := fun hvu => h (isAlgebraic_algebraMap
      (⟨v, Algebra.subset_adjoin hvu⟩ : Algebra.adjoin ℚ u))
    have hIndepInsert : AlgebraicIndepOn ℚ id (insert v u) := AlgebraicIndepOn.insert hu.prop.1 (by rw [Set.image_id]; exact h)
    exact hvu (hu.2 ⟨hIndepInsert, Set.insert_subset hWitness hut⟩ (Set.subset_insert v u) (Set.mem_insert v u))
  have hcu : card u ≤ card τ := Size2.ScalarExtensionEquiv.card_le_of_independent_algebraic hy hind fun v =>
    Size2.ScalarExtensionEquiv.is_algebraic_adjoin_of_alg_of_size8 hy (hSetAlgSize v (hut v.2))
  let indepField : IndependentParameterField := { K := K, τ := τ, y := y, indep := hy }
  let baseIndepField : IndependentParameterField := { K := K, τ := u, y := ((↑) : u → K), indep := hind }
  have hySize : ∀ i, AlgOfSize2 (G g) ((↑) : u → K) (y i) := by
    intro i
    refine hD indepField g (Option u) (fun o => o.elim (y i) (↑)) ⟨show card τ ≤ g by omega,
      by rw [Fintype.card_option]; omega, ?_⟩ fun hi => ?_
    · rintro (_ | v)
      · exact hSetAlgSize _ (Set.mem_union_right _ ⟨i, rfl⟩)
      · exact hSetAlgSize _ (hut v.2)
    · exact (hind.option_iff_transcendental (y i)).mp hi (halg _ (Set.mem_union_right _ ⟨i, rfl⟩))
  have hfu : AlgOfSize2 (G g) ((↑) : u → K) f :=
    alg_of_size_of_injective_reindex (y' := y') (y := ((↑) : u → K)) (fun j => ⟨y' j, huSubset ⟨j, rfl⟩⟩)
          (fun j j' h => hy'.injective (congrArg Subtype.val h))
      (fun _ => rfl) hf
  have hgLeG : g ≤ G g := by have := hG.add_two_le_growth g; omega
  refine hD baseIndepField (G g) (Option τ) (fun o => o.elim f y) ⟨show card u ≤ G g by omega,
    by rw [Fintype.card_option]; omega, ?_⟩ fun hi => ?_
  · rintro (_ | i)
    · exact hfu
    · exact hySize i
  · have hle := Size2.ScalarExtensionEquiv.card_le_of_independent_algebraic hind hi fun o => by
      cases o with
      | none => exact Size2.ScalarExtensionEquiv.is_algebraic_adjoin_of_alg_of_size8 hind hfu
      | some i => exact Size2.ScalarExtensionEquiv.is_algebraic_adjoin_of_alg_of_size8 hind (hySize i)
    rw [Fintype.card_option] at hle
    change card τ + 1 ≤ card u at hle
    omega

end ArithmeticCore.V.Main7.Compatibility.TowerPlaceSumComparison

namespace ArithmeticCore.V.Main7.Compatibility
open StatementData NumberField Module MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria.Compatibility TowerPlaceSumComparison
open ArithmeticCore.V.AbcCriteria.Compatibility.TowerPlaceSumComparisonReduction (derivation_map_eq_dual_sum linear_independent_deriv_vectors2 nonempty_lift_int algebraic_independent_comp_of_maps_onto2
  restrictPoint restrict_point_val)
open Fintype (card)

theorem size_comparison_of_derivation_extension : TowerPlaceSumComparisonReduction := by
  intro dual ext compare G G' hL hGrowthAux hquot hcon X g K₁ _ _ _ 𝒯 K₀ μ _ _ _ ι x n shiftDerivation B _ u hX hOver hgen hcard
    hxs hus hjs
  classical
  obtain ⟨hSizeBounds6, hR, hSize, -, hQuot, -, -, hDerivationAux, -, -, -, -⟩ := hGrowthAux
  have hG : Good G := hL.1
  have hLeG : ∀ b, b ≤ G b := fun b => by have := hG.add_two_le_growth b; omega
  have h4 : ∀ b, 4 * b + 2 ≤ G b := fun b => by
    have h1 := hG.2 b
    have h2 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have hIterLe : ∀ {v : ℕ} (i : ℕ), v ≤ G^[i] g → i ≤ 99 → v ≤ G' g := fun i hWitness hi => hL.le hWitness hi
  have hXs : Sized2 g X.toDerivationFrame X.y X.c X.w := hX
  have hCard := hXs.card_le
  set liftedY : Fin X.m ⊕ Fin X.s → K₁ := algebraMap X.K K₁ ∘ X.y with hYNonneg
  have hMappedIndep2 : AlgebraicIndependent ℚ liftedY :=
    hXs.indep.map' (f := IsScalarTower.toAlgHom ℚ X.K K₁) (algebraMap X.K K₁).injective
  let liftedField : IndependentParameterField := { K := K₁, τ := Fin X.m ⊕ Fin X.s, y := liftedY, indep := hMappedIndep2 }
  have hcs : ∀ k, AlgOfSize2 g liftedY (algebraMap X.K K₁ (X.c k)) := fun k =>
    alg_of_size_map2 (algebraMap X.K K₁) (hXs.size.1 k)
  let M : IntermediateField ℚ K₁ := IntermediateField.adjoin ℚ
    (Set.range (fun k => algebraMap X.K K₁ (X.c k)) ∪ Set.range fun l => ι (x l))
  let coeffEmb : X.γ → M := fun k => ⟨algebraMap X.K K₁ (X.c k), IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨k, rfl⟩)⟩
  let xEmb : μ → M := fun l => ⟨ι (x l), IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨l, rfl⟩)⟩
  have hAdjoinSumTop : IntermediateField.adjoin ℚ (Set.range (Sum.elim coeffEmb xEmb)) = ⊤ := by
    have hAdjoinEq : (IntermediateField.adjoin ℚ (Set.range (Sum.elim coeffEmb xEmb))).map M.val = M := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp, Sum.comp_elim, Set.Sum.elim_range]
      rfl
    rw [eq_top_iff]
    intro v _
    have hWitness : (v : K₁) ∈ (IntermediateField.adjoin ℚ (Set.range (Sum.elim coeffEmb xEmb))).map M.val := by
      rw [hAdjoinEq]
      exact v.2
    obtain ⟨w, hw, hwv⟩ := (IntermediateField.mem_map _).mp hWitness
    rwa [show w = v from Subtype.ext hwv] at hw
  let baseField6 : IntermediateField ℚ M := IntermediateField.adjoin ℚ (Set.range coeffEmb)
  have hAdjoinOverBaseTop : IntermediateField.adjoin baseField6 (Set.range xEmb) = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := ℚ), IntermediateField.adjoin_adjoin_left,
      ← Set.Sum.elim_range, hAdjoinSumTop]
  have : Algebra.IsAlgebraic (Algebra.adjoin baseField6 (Set.range xEmb)) M := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hAdjoinOverBaseTop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨transBasis, htS, hTransBasis⟩ := exists_isTranscendenceBasis_subset (R := baseField6) (Set.range xEmb)
  have : Finite transBasis := ((Set.finite_range xEmb).subset htS).to_subtype
  let n' := Nat.card transBasis
  let finEquiv : Fin n' ≃ transBasis := (Finite.equivFin transBasis).symm
  have hpre : ∀ k, ∃ l, xEmb l = (finEquiv k : M) := fun k => htS (finEquiv k).2
  choose t hStrictAtK using hpre
  let YT : Fin n' → M := fun k => xEmb (t k)
  have hYTBasis : IsTranscendenceBasis baseField6 YT := by
    have h := hTransBasis.comp_equiv finEquiv
    convert h using 1
    funext k
    exact hStrictAtK k
  have hLeCardMu : n' ≤ card μ := by
    have hinj : Function.Injective t := fun a b h => hYTBasis.1.injective (by simp only [YT, h])
    simpa using Fintype.card_le_of_injective t hinj
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range (Sum.elim coeffEmb xEmb))) M := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hAdjoinSumTop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨basisSet, htY, hBasis⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range (Sum.elim coeffEmb xEmb))
  have hBasisFinite : basisSet.Finite := (Set.finite_range _).subset htY
  let _ : Fintype basisSet := hBasisFinite.fintype
  have hBasisCard : card basisSet ≤ card X.γ + card μ := by
    have hBasisPre : ∀ v : basisSet, ∃ q, Sum.elim coeffEmb xEmb q = v := fun v => htY v.2
    choose σ hσ using hBasisPre
    have hinj : Function.Injective σ := fun a b h => Subtype.ext ((hσ a).symm.trans ((congrArg _ h).trans (hσ b)))
    simpa using Fintype.card_le_of_injective σ hinj
  have hRangeSize : ∀ v ∈ Set.range (Sum.elim coeffEmb xEmb), AlgOfSize2 g liftedY (v : K₁) := by
    rintro _ ⟨(k | l), rfl⟩
    · exact hcs k
    · exact hxs l
  let basisEmb : basisSet → K₁ := fun v => ((v : M) : K₁)
  have hLiftedIndep : AlgebraicIndependent ℚ basisEmb := hBasis.1.map' (f := M.val) Subtype.val_injective
  have hA1 := hLeG g
  have hA2 := hLeG (G g)
  have hB1 := h4 g
  have hGG := h4 (G g)
  have hAlgSizeTransfer : ∀ v : M, AlgOfSize2 (G g) liftedY (v : K₁) → AlgOfSize2 (G (G g)) ((↑) : basisSet → M) v := by
    intro v hWitness
    refine alg_of_size_of_injective_map2 (algebraMap M K₁) (algebraMap M K₁).injective ?_
    refine hSize liftedField (G g) (Option basisSet) (fun o => o.elim (v : K₁) basisEmb)
      ⟨show card (Fin X.m ⊕ Fin X.s) ≤ G g by omega, by rw [Fintype.card_option]; omega, ?_⟩ fun hi => ?_
    · rintro (_ | w)
      · exact hWitness
      · exact Size2.ScalarExtensionEquiv.alg_of_size_mono2 hA1 (hRangeSize _ (htY w.2))
    · have h' : AlgebraicIndependent ℚ (fun o : Option basisSet => o.elim v (↑)) :=
        AlgebraicIndependent.of_comp M.val (by convert hi using 1; funext o; cases o <;> rfl)
      have := hBasis.isAlgebraic
      exact (hBasis.1.option_iff_transcendental v).mp h' (Algebra.IsAlgebraic.isAlgebraic v)
  obtain ⟨gradedSystem, hScaledEq, hYBound⟩ := dual M baseField6 n' YT hYTBasis
  let Y : DerivationFrame :=
    { K := M, κ := baseField6, finiteSet := IntermediateField.fg_adjoin_of_finite (Set.finite_range coeffEmb)
      fg := ⟨Finset.univ.image xEmb, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hAdjoinOverBaseTop⟩
      s := n', T := YT, basis := hYTBasis, D := gradedSystem, vertical := hScaledEq, dual := hYBound }
  have hSized : Sized2 (G (G g)) Y ((↑) : basisSet → M) coeffEmb xEmb :=
    { indep := hBasis.1
      base := rfl
      top := hAdjoinSumTop
      card_le := by show card basisSet + card X.γ + card μ + n' ≤ G (G g); omega
      size := ⟨fun k => hAlgSizeTransfer _ (Size2.ScalarExtensionEquiv.alg_of_size_mono2 hA1 (hcs k)),
        fun l => hAlgSizeTransfer _ (Size2.ScalarExtensionEquiv.alg_of_size_mono2 hA1 (hxs l)),
        fun k => hAlgSizeTransfer _ (Size2.ScalarExtensionEquiv.alg_of_size_mono2 hA1 (hxs (t k)))⟩ }
  have hIotaMem : ∀ p : K₀, ι p ∈ M := by
    have hle : IntermediateField.adjoin ℚ (Set.range x) ≤ M.comap ι.toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨l, rfl⟩
      exact IntermediateField.subset_adjoin ℚ _ (Or.inr ⟨l, rfl⟩)
    intro p
    have hp : p ∈ IntermediateField.adjoin ℚ (Set.range x) := by
      rw [show IntermediateField.adjoin ℚ (Set.range x) = ⊤ from hgen]
      exact IntermediateField.mem_top
    exact hle hp
  obtain ⟨ι', hι'⟩ := nonempty_lift_int (algebraMap M K₁) ι fun p => ⟨⟨ι p, hIotaMem p⟩, rfl⟩
  have hfg : (⊤ : IntermediateField ℚ K₀).FG :=
    ⟨Finset.univ.image x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact hgen⟩
  have hT : Y.T = ι' ∘ (x ∘ t) := funext fun k => Subtype.ext (hι' (x (t k))).symm
  have hUSize : ∀ a i, AlgOfSize2 (G (G g)) ((↑) : basisSet → M) (ι' (u a i)) := fun a i =>
    hAlgSizeTransfer _ (by rw [show ((ι' (u a i) : M) : K₁) = ι (u a i) from hι' _]
                           exact Size2.ScalarExtensionEquiv.alg_of_size_mono2 hA1 (hus a i))
  have hLogJacNe : ∀ a, logJacobianDet shiftDerivation (u a) ≠ 0 ∧ AlgOfSize2 (G (G g)) ((↑) : basisSet → M) (ι' (logJacobianDet shiftDerivation (u a))) := fun a =>
    ⟨(hjs a).1, hAlgSizeTransfer _ (by rw [show ((ι' (logJacobianDet shiftDerivation (u a)) : M) : K₁) = ι (logJacobianDet shiftDerivation (u a)) from hι' _]
                                       exact Size2.ScalarExtensionEquiv.alg_of_size_mono2 hA1 (hjs a).2)⟩
  obtain ⟨ψ, S, 𝒢, h𝒢, hGenSize, hContract, hC⟩ := hcon (G (G g)) Y basisSet X.γ μ ((↑) : basisSet → M) coeffEmb xEmb hSized K₀ hfg ι' n shiftDerivation
    (x ∘ t) hT B u (by omega) hUSize hLogJacNe
  have hLeGTwo := hLeG (G (G g))
  have hLeGThree := hLeG (G (G (G g)))
  have hLeGFour := hLeG (G (G (G (G g))))
  have hFamilyAlgSize : ∀ f ∈ 𝒢, AlgOfSize2 (G (G (G (G g)))) liftedY (f : K₁) := by
    intro f hf
    have h1 : AlgOfSize2 (G (G (G g))) basisEmb (f : K₁) := alg_of_size_map2 (algebraMap M K₁) (h𝒢.2 f hf)
    exact alg_of_size_trans_independent hG hSize hMappedIndep2 hLiftedIndep (g := G (G g)) (by omega)
      (fun v => Size2.ScalarExtensionEquiv.alg_of_size_mono2 (by omega) (hRangeSize _ (htY v.2))) h1
  have hBaseMapEq : baseField6.map M.val = 𝒯.κ.map (algebraMap X.K K₁).toRatAlgHom := by
    rw [hOver.1, hXs.base]
    simp only [baseField6, IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have hBasePreimage : ∀ c ∈ baseField6, ∃ c₀ ∈ 𝒯.κ, algebraMap X.K K₁ c₀ = (c : K₁) := by
    intro c hc
    have h : (c : K₁) ∈ baseField6.map M.val := (IntermediateField.mem_map _).mpr ⟨c, hc, rfl⟩
    rw [hBaseMapEq] at h
    exact (IntermediateField.mem_map _).mp h
  have hDerivBaseZero : ∀ a, ∀ c ∈ baseField6, 𝒯.D a (algebraMap M K₁ c) = 0 := fun a c hc => by
    obtain ⟨c₀, hc₀, h⟩ := hBasePreimage c hc
    rw [show algebraMap M K₁ c = (c : K₁) from rfl, ← h]
    exact 𝒯.vertical a c₀ hc₀
  have hchain : ∀ a (v : M), 𝒯.D a (algebraMap M K₁ v) =
      ∑ l, 𝒯.D a (algebraMap M K₁ (YT l)) * algebraMap M K₁ (gradedSystem l v) :=
    fun a v => derivation_map_eq_dual_sum ext (algebraMap M K₁) baseField6 YT hYTBasis gradedSystem hScaledEq hYBound (𝒯.D a) (hDerivBaseZero a) v
  have hrows : LinearIndependent K₁ (fun k a => 𝒯.D a (ι (x (t k)))) := by
    have hind := algebraic_independent_comp_of_maps_onto2 (algebraMap M K₁) baseField6 (𝒯.κ.map (algebraMap X.K K₁).toRatAlgHom)
      (fun c hc => by
        obtain ⟨c₀, hc₀, h⟩ := hBasePreimage c hc
        exact (IntermediateField.mem_map _).mpr ⟨c₀, hc₀, h⟩)
      (fun c hc => by
        rw [← hBaseMapEq] at hc
        exact (IntermediateField.mem_map _).mp hc) hYTBasis.1
    have hYTComp : (⇑(algebraMap M K₁) ∘ YT) = fun k => ι (x (t k)) := funext fun k => rfl
    rw [hYTComp] at hind
    exact linear_independent_deriv_vectors2 ext 𝒯 _ hind
  let B' := {p : B × (Fin n' → Fin n) // logJacobianDet gradedSystem (ι' ∘ u p.1 ∘ p.2) ≠ 0}
  let u'' : B' → Fin n' → K₁ := fun p k => ι (u p.1.1 (p.1.2 k))
  let derivMatrix : B' → Matrix (Fin n') (Fin n') K₁ := fun p => Matrix.of fun l k =>
    algebraMap M K₁ (gradedSystem l (ι' (u p.1.1 (p.1.2 k))) / ι' (u p.1.1 (p.1.2 k)))
  have hDetEq29 : ∀ p : B', (derivMatrix p).det = algebraMap M K₁ (logJacobianDet gradedSystem (ι' ∘ u p.1.1 ∘ p.1.2)) := fun p => by
    rw [logJacobianDet, RingHom.map_det]
    rfl
  have hLogDerivSum : ∀ (p : B') k a, 𝒯.D a (u'' p k) / u'' p k = ∑ l, 𝒯.D a (ι (x (t l))) * derivMatrix p l k := by
    intro p k a
    have hu : u'' p k = algebraMap M K₁ (ι' (u p.1.1 (p.1.2 k))) := (hι' _).symm
    rw [hu, hchain a, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [derivMatrix, Matrix.of_apply, map_div₀, mul_div_assoc]
    rfl
  have hDerivFamily : ∀ a, liftedField.StructuralData (G g) (fun i => 𝒯.D a (liftedField.y i)) := by
    intro a
    refine ⟨show card (Fin X.m ⊕ Fin X.s) ≤ G g by omega, show card (Fin X.m ⊕ Fin X.s) ≤ G g by omega, ?_⟩
    rintro (j | b)
    · have hc : X.c (X.j j) ∈ 𝒯.κ := by
        rw [hOver.1, hXs.base]
        exact IntermediateField.subset_adjoin ℚ _ ⟨_, rfl⟩
      have h0 : 𝒯.D a (liftedField.y (Sum.inl j)) = 0 := 𝒯.vertical a _ hc
      beta_reduce
      rw [h0]
      exact Size2.BoundedLinearSystemSolution.alg_of_size_zero _ (by omega)
    · have h1 : 𝒯.D a (liftedField.y (Sum.inr b)) = if a = b then 1 else 0 := by
        have h := 𝒯.dual a b
        rw [hOver.2] at h
        exact h
      beta_reduce
      rw [h1]
      split_ifs
      · exact Size2.ScalarExtensionEquiv.alg_of_size_mono2 (by omega) (alg_of_size_one _)
      · exact Size2.BoundedLinearSystemSolution.alg_of_size_zero _ (by omega)
  have hderiv : ∀ a v, AlgOfSize2 (G g) liftedY v → AlgOfSize2 (G (G g)) liftedY (𝒯.D a v) := fun a v hWitness =>
    hDerivationAux liftedField (G g) (𝒯.D a) v (hDerivFamily a) hWitness
  have hMatSize : ∀ (p : B') k l, AlgOfSize2 (G (G (G (G (G (G g)))))) liftedY (derivMatrix p l k) := by
    intro p k
    have hu0 : AlgOfSize2 g liftedY (u'' p k) := hus _ _
    have hb : ∀ a, AlgOfSize2 (G (G (G g))) liftedY (𝒯.D a (u'' p k) / u'' p k) := fun a => by
      rw [div_eq_mul_inv]
      have h1 := hderiv a _ (Size2.ScalarExtensionEquiv.alg_of_size_mono2 hA1 hu0)
      have h2 := (hSizeBounds6 liftedField g _ _ hu0 hu0).2.2.2.1
      exact (hSizeBounds6 liftedField (G (G g)) _ _ h1 (Size2.ScalarExtensionEquiv.alg_of_size_mono2 hA2 h2)).2.1
    have hN : ∀ a l, AlgOfSize2 (G (G (G g))) liftedY (𝒯.D a (ι (x (t l)))) := fun a l =>
      Size2.ScalarExtensionEquiv.alg_of_size_mono2 hLeGTwo (hderiv a _ (Size2.ScalarExtensionEquiv.alg_of_size_mono2 hA1 (hxs _)))
    obtain ⟨c, hCoeffMem28, hCoeffSpec8⟩ := exists_bounded_linear_solution hG hSizeBounds6 hR liftedField (G (G (G g)))
      (fun a l => 𝒯.D a (ι (x (t l)))) (fun a => 𝒯.D a (u'' p k) / u'' p k) (by simp; omega) hN hb
      ⟨fun l => derivMatrix p l k, fun a => (hLogDerivSum p k a).symm⟩
    have heq : ∀ l, derivMatrix p l k = c l := by
      intro l
      have h0 := Fintype.linearIndependent_iff.mp hrows (fun l => derivMatrix p l k - c l) (by
        funext a
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
          Finset.sum_sub_distrib]
        rw [sub_eq_zero]
        calc ∑ l, derivMatrix p l k * 𝒯.D a (ι (x (t l))) = ∑ l, 𝒯.D a (ι (x (t l))) * derivMatrix p l k :=
              Finset.sum_congr rfl fun _ _ => mul_comm _ _
          _ = ∑ l, 𝒯.D a (ι (x (t l))) * c l := (hLogDerivSum p k a).symm.trans (hCoeffSpec8 a).symm
          _ = ∑ l, c l * 𝒯.D a (ι (x (t l))) := Finset.sum_congr rfl fun _ _ => mul_comm _ _) l
      exact sub_eq_zero.mp h0
    intro l
    rw [heq l]
    exact hCoeffMem28 l
  refine ⟨n', B', inferInstance, t, u'', derivMatrix, hLeCardMu, hrows,
    fun p => ⟨?_, fun k => ⟨?_, hus _ _, fun l => ?_, fun a => hLogDerivSum p k a⟩⟩, ?_⟩
  · rw [hDetEq29]
    exact (map_ne_zero _).mpr p.2
  · exact (map_ne_zero ι).mpr (coord_ne_zero_of_log_jacobian_det_ne_zero (hjs p.1.1).1 _)
  · exact Size2.ScalarExtensionEquiv.alg_of_size_mono2 (hIterLe 6 le_rfl (by norm_num)) (hMatSize p k l)
  intro F _ _ z hz a b
  have hzMem : ∀ v, AlgOfSize2 (G' g) liftedY v → v ∈ z.A := fun v hWitness => hz v hWitness
  have hnz : ∀ (k : ℕ) v, v ≠ 0 → AlgOfSize2 k liftedY v → G k ≤ G' g → v ∈ z.A ∧ z.val v ≠ 0 := by
    intro k v hvSize hWitness hk
    have hinv := (hSizeBounds6 liftedField k v v hWitness hWitness).2.2.2.1
    have hmem := hzMem v (Size2.ScalarExtensionEquiv.alg_of_size_mono2 ((hLeG k).trans hk) hWitness)
    exact ⟨hmem, (ExplicitBoundsAndTwoVarietyInputs.SpecialisedFrameBound.val_inv_properties z hmem (hzMem _ (Size2.ScalarExtensionEquiv.alg_of_size_mono2 hk hinv)) hvSize).1⟩
  have hGLe : G g ≤ G' g := hIterLe 1 le_rfl (by norm_num)
  let extendedRep := restrictPoint (algebraMap M K₁) z
  have hValCompat : ∀ v, extendedRep.val v = z.val (algebraMap M K₁ v) := restrict_point_val _ z
  have hGenMem : ∀ f ∈ 𝒢, f ∈ extendedRep.A := fun f hf =>
    hzMem _ (Size2.ScalarExtensionEquiv.alg_of_size_mono2 (hIterLe 4 le_rfl (by norm_num)) (hFamilyAlgSize f hf))
  obtain ⟨hψ, hNonzero2⟩ := hC F extendedRep hGenMem
  have hj : ∀ β, z.val (ι (logJacobianDet shiftDerivation (u β))) ≠ 0 := fun β =>
    (hnz g _ ((map_ne_zero ι).mpr (hjs β).1) (hjs β).2 hGLe).2
  have hu0 : ∀ β i, z.val (ι (u β i)) ≠ 0 := fun β i =>
    (hnz g _ ((map_ne_zero ι).mpr (coord_ne_zero_of_log_jacobian_det_ne_zero (hjs β).1 i)) (hus β i) hGLe).2
  obtain ⟨a', b', hab⟩ := compare F B B' (Fin n) (Fin n') S (fun β => z.val (ι (logJacobianDet shiftDerivation (u β))))
    (fun β i => z.val (ι (u β i))) (fun β => z.val (derivMatrix β).det) (fun β k => z.val (u'' β k))
    (fun c : S => z.val (algebraMap M K₁ c)) (extendedRep.val ψ) (G (G (G g))) hψ hj hu0 (by
      intro w m hm hy β
      have hS : ∀ c ∈ S, w (extendedRep.val c) ≤ m := fun c hc => by
        rw [hValCompat]
        exact hy ⟨c, hc⟩
      obtain ⟨e, he0, he1, heAux⟩ := hNonzero2 w m hm hS β
      have hNonzero : logJacobianDet gradedSystem (ι' ∘ u β ∘ e) ≠ 0 := fun h0 => he0 (by
        rw [h0]
        exact TowerPlaceSumComparisonReduction.val_zero2 extendedRep)
      have hValEq : extendedRep.val (ι' (logJacobianDet shiftDerivation (u β))) = z.val (ι (logJacobianDet shiftDerivation (u β))) := by rw [hValCompat, hι']
      have hdet' : extendedRep.val (logJacobianDet gradedSystem (ι' ∘ u β ∘ e)) = z.val (derivMatrix ⟨(β, e), hNonzero⟩).det := by
        rw [hValCompat, hDetEq29]
      refine ⟨⟨(β, e), hNonzero⟩, fun i' => ⟨e i', rfl⟩, ?_, fun hw => ?_⟩
      · rw [hValEq, hdet'] at he1
        exact he1
      · have h2 := heAux hw
        rw [hValEq, hdet'] at h2
        exact h2) a b
  refine ⟨a', b', hab.trans ?_⟩
  set sc := ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))) with hScDef
  have hScNonneg : 0 ≤ sc := Finset.sum_nonneg fun k _ => by
    unfold ht
    exact div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have hCoeffMem : ∀ k, algebraMap X.K K₁ (X.c k) ∈ z.A := fun k =>
    hzMem _ (Size2.ScalarExtensionEquiv.alg_of_size_mono2 (hA1.trans hGLe) (hcs k))
  have hHeightBound : ∀ c ∈ S, ht (z.val (algebraMap M K₁ c)) ≤ (G (G (G (G (G (G g))))) : ℝ) * (1 + sc) := by
    intro c hc
    have hcSize := hFamilyAlgSize c (hContract hc)
    have hcGen : (c : K₁) ∈ gen (fun k => algebraMap X.K K₁ (X.c k)) := by
      have h : (c : K₁) ∈ baseField6.map M.val := (IntermediateField.mem_map _).mpr ⟨c, hGenSize c hc, rfl⟩
      rwa [IntermediateField.adjoin_map, ← Set.range_comp] at h
    obtain ⟨p, q, hp, hq, hpqEq, hpq⟩ := hQuot liftedField (G (G (G (G g)))) X.γ (fun k => algebraMap X.K K₁ (X.c k))
      (c : K₁) ⟨show card (Fin X.m ⊕ Fin X.s) ≤ G (G (G (G g))) by omega, by omega,
        fun k => Size2.ScalarExtensionEquiv.alg_of_size_mono2 (by omega) (hcs k)⟩ hcSize hcGen
    have hEvalAlgSize : AlgOfSize2 (G (G (G (G (G (G g)))))) liftedY (aeval (fun k => algebraMap X.K K₁ (X.c k)) q) :=
      (hR liftedField (G (G (G (G (G g))))) X.γ).1 _ _ (fun k => Size2.ScalarExtensionEquiv.alg_of_size_mono2 (by omega) (hcs k))
        ⟨q, 1, hq, ExplicitBoundsAndTwoVarietyInputs.SpecialisedFrameBound.bounded_one _, by simp, by simp⟩
    obtain ⟨hqNe, hqv⟩ := hnz _ _ hpqEq hEvalAlgSize (hIterLe 7 le_rfl (by norm_num))
    have hcMem : (c : K₁) ∈ z.A := hzMem _ (Size2.ScalarExtensionEquiv.alg_of_size_mono2 (hIterLe 4 le_rfl (by norm_num)) hcSize)
    obtain ⟨-, hqHeight⟩ := ExplicitBoundsAndTwoVarietyInputs.SpecialisedFrameBound.aeval_mem_and_val_aeval26 z _ hCoeffMem q
    obtain ⟨-, hpHeight⟩ := ExplicitBoundsAndTwoVarietyInputs.SpecialisedFrameBound.aeval_mem_and_val_aeval26 z _ hCoeffMem p
    have hCoeffSize : QuotOfSize2 (G (G (G (G (G g))))) (fun k => z.val (algebraMap X.K K₁ (X.c k)))
        (z.val (c : K₁)) := by
      refine ⟨p, q, hp, hq, by rw [← hqHeight]; exact hqv, ?_⟩
      rw [← hqHeight, ← hpHeight, ← ExplicitBoundsAndTwoVarietyInputs.SpecialisedFrameBound.mem_and_val_mul z hqNe hcMem, hpq]
    exact hquot _ F X.γ _ _ hCoeffSize
  have hCardLe : (S.card : ℝ) ≤ G (G (G g)) := by exact_mod_cast (Finset.card_le_card hContract).trans h𝒢.1
  have hBoundNonneg : (0 : ℝ) ≤ (G (G (G (G (G (G g))))) : ℝ) * (1 + sc) := by positivity
  have hsum : ∑ c : S, ht (z.val (algebraMap M K₁ c)) ≤
      S.card * ((G (G (G (G (G (G g))))) : ℝ) * (1 + sc)) := by
    rw [Finset.sum_coe_sort S (fun c => ht (z.val (algebraMap M K₁ c))), ← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul S _ _ hHeightBound
  have hSumLe : G (G (G g)) + G (G (G g)) * G (G (G (G (G (G g))))) ≤ G' g := by
    have hGSixLe : G (G (G (G (G (G g))))) ≤ G^[6] g := le_rfl
    have h3 : G (G (G g)) ≤ G^[6] g := hG.up (show G (G (G g)) ≤ G^[3] g from le_rfl) (by norm_num)
    have hm := hG.val_prod_le_add h3 hGSixLe
    exact hIterLe 8 (hG.val_add_le (hG.up h3 (by norm_num)) hm) (by norm_num)
  have hTotalLe : (G (G (G g)) : ℝ) + ∑ c : S, ht (z.val (algebraMap M K₁ c)) ≤ G' g * (1 + sc) := by
    calc (G (G (G g)) : ℝ) + ∑ c : S, ht (z.val (algebraMap M K₁ c))
        ≤ G (G (G g)) * (1 + sc) + G (G (G g)) * ((G (G (G (G (G (G g))))) : ℝ) * (1 + sc)) :=
          add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith))
            (hsum.trans (mul_le_mul_of_nonneg_right hCardLe hBoundNonneg))
      _ = ((G (G (G g)) + G (G (G g)) * G (G (G (G (G (G g))))) : ℕ) : ℝ) * (1 + sc) := by
          push_cast
          ring
      _ ≤ G' g * (1 + sc) := mul_le_mul_of_nonneg_right (by exact_mod_cast hSumLe) (by linarith)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hTotalLe (Nat.cast_nonneg _))

end ArithmeticCore.V.Main7.Compatibility
