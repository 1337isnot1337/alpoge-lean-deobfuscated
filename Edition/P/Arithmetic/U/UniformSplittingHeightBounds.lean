/- Reading edition
Bounds denominators and houses of polynomial evaluations at roots of monic polynomials and
combines these estimates to obtain uniform splitting bounds.
-/

module
public import P.Arithmetic.L.LocalSplittingAndAuxiliaryValueBounds
public import P.Arithmetic.R.RingFiltrationsAndPolynomialBounds
public import P.Arithmetic.N.NumberFieldRootHeightEstimates
public import P.Arithmetic.D.DenominatorClearingAndHouseBounds

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.Loc.Sized2
open Polynomial NumberField IsDedekindDomain ArithmeticCore.UniformSelection.Core TranscendenceBasisAlgSize

def ScaledRootEvaluationBound {γ ι : Type} (m a : (MvPolynomial (γ ⊕ ι) ℤ)[X]) (k e : ℕ) : Prop :=
  ∀ (J : ℝ) (c : γ → ℤ) (t : ι → ℚ), 1 ≤ J → (∀ g, integerLogHeight (c g) ≤ J) → (∀ l, Height.logHeight₁ (t l) ≤ k * J) →
    ∃ V : ℕ, 0 < V ∧ Real.log V ≤ e * J ∧ ∀ (L : Type) [Field L] [NumberField L] (x : L),
      evalConstraintExpr c (fun l => (t l : L)) x m = 0 → IsIntegral ℤ (V * evalConstraintExpr c (fun l => (t l : L)) x a) ∧
        house (V * evalConstraintExpr c (fun l => (t l : L)) x a) ≤ Real.exp (e * J)

def rootEvaluationExponent (G : ℕ) : ℕ := denominatorClearingExponent G G G G G (2 ^ G) (2 ^ G)

theorem scaled_root_evaluation_bound {γ ι : Type} [Fintype γ] [Fintype ι] {m a : (MvPolynomial (γ ⊕ ι) ℤ)[X]} {k G : ℕ} (hm : m.Monic)
    (h₁ : Height4.BoundedCoeffPoly G m) (h₂ : Height4.BoundedCoeffPoly G a) (hk : k ≤ G) (hι : Fintype.card ι ≤ G) :
    ScaledRootEvaluationBound m a k (rootEvaluationExponent G) := by
  intro J c t hIndexJ hc ht
  obtain ⟨V, h0, hl, h⟩ := exists_bounded_clearing_factor γ ι m a k G (2 ^ G) (2 ^ G) hm (fun i => (h₁.2 i).1) (fun i => (h₂.2 i).1)
    (fun i => (h₁.2 i).2) (fun i => (h₂.2 i).2) J c t hIndexJ hc ht
  have le : (denominatorClearingExponent (Fintype.card ι) k G m.natDegree a.natDegree (2 ^ G) (2 ^ G) : ℝ) * J ≤ rootEvaluationExponent G * J := by
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (zero_le_one.trans hIndexJ)
    have := h₁.1
    have := h₂.1
    unfold rootEvaluationExponent denominatorClearingExponent
    gcongr
  exact ⟨V, h0, hl.trans le, fun L _ _ x hx => ⟨(h L x hx).1, (h L x hx).2.trans (Real.exp_le_exp.2 le)⟩⟩

theorem splitting_bounds_of_root_evaluations (hNB : conjugateLowerBound) (hAux76 : integralScaledValuationBound) {γ σ ν η ζ φ : Type} [Fintype η] [Fintype ζ]
    (𝒜 : MonicPolynomialData γ (σ ⊕ ν) η ζ φ) (δ k : ℕ) (g : φ) {expA4 expBound7 eB E e : ℕ} {expEta : η → ℕ} {degs eZ : ζ → ℕ}
    (hX : ScaledRootEvaluationBound 𝒜.W X k expA4) (hD : ScaledRootEvaluationBound 𝒜.W (C 𝒜.D) k expBound7) (hB : ScaledRootEvaluationBound 𝒜.W (𝒜.be g) k eB)
    (hY : ∀ j, ScaledRootEvaluationBound 𝒜.W (𝒜.y g j) k (expEta j)) (hR : ∀ i, ScaledRootEvaluationBound (𝒜.secondaryRate g i) X k (degs i))
    (hDataZ : ∀ i, ScaledRootEvaluationBound (𝒜.secondaryRate g i) (𝒜.extraSets g i) k (eZ i)) (hE : E = expA4 + expBound7 + eB + ∑ j, expEta j + ∑ i, degs i + ∑ i, eZ i)
    (he : E + (3 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * δ * (E + 1) ≤ e) : splittingWithHeightBounds 𝒜 δ k g e := by
  classical
  intro J c t L _ _ _ ϑ hPoint
  obtain ⟨hIndexJ, hc, ht⟩ := hPoint.size
  obtain ⟨hAutCard, hWs, hFamilySplits, hComparison⟩ := hPoint.field
  obtain ⟨htSpec, hD0, hsep⟩ := hPoint.published_result
  have hfin : Module.finrank ℚ L ≤ δ := by rw [← IsGalois.card_aut_eq_finrank ℚ L]; exact hAutCard
  have hJNonneg : (0 : ℝ) ≤ J := by linarith
  obtain ⟨VX, hVXPos, hVXBound, hIndep⟩ := hX J c t hIndexJ hc ht
  obtain ⟨denomD, hDenomPos, hDenomBound, hDenomSpec⟩ := hD J c t hIndexJ hc ht
  obtain ⟨denomB, hBPos, hBBound, hBIntegral⟩ := hB J c t hIndexJ hc ht
  choose hInj2 hFactorJPos hFactorJBound hYAux4 using fun j => hY j J c t hIndexJ hc ht
  choose vol hVolPos2 hVolBound2 hEval90 using fun i => hR i J c t hIndexJ hc ht
  choose hDvd3 hFactorIPos hFactorIBound hValBound2 using fun i => hDataZ i J c t hIndexJ hc ht
  have hEvalCast : evalParameters c (MonicPolynomialData.point2 t L) 𝒜.D = ((evalParameters c t 𝒜.D : ℚ) : L) := eval_specialize_rat_cast c t 𝒜.D
  have hDCastNe : ((evalParameters c t 𝒜.D : ℚ) : L) ≠ 0 := Rat.cast_ne_zero.2 hD0
  have iX : ∀ y : L, evalConstraintExpr c (MonicPolynomialData.point2 t L) y 𝒜.W = 0 →
      IsIntegral ℤ ((VX : L) * y) ∧ house ((VX : L) * y) ≤ Real.exp (expA4 * J) := by
    intro y hy
    have h := hIndep L y hy
    rwa [show evalConstraintExpr c (fun l => (t l : L)) y (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) = y from eval₂_X _ _] at h
  have iR : ∀ i (y : L), evalConstraintExpr c (MonicPolynomialData.point2 t L) y (𝒜.secondaryRate g i) = 0 →
      IsIntegral ℤ ((vol i : L) * y) ∧ house ((vol i : L) * y) ≤ Real.exp (degs i * J) := by
    intro i y hy
    have h := hEval90 i L y hy
    rwa [show evalConstraintExpr c (fun l => (t l : L)) y (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) = y from eval₂_X _ _] at h
  have hIntegral : IsIntegral ℤ ((denomD : L) * ((evalParameters c t 𝒜.D : ℚ) : L)) ∧
      house ((denomD : L) * ((evalParameters c t 𝒜.D : ℚ) : L)) ≤ Real.exp (expBound7 * J) := by
    have h := hDenomSpec L ϑ hComparison
    rwa [show evalConstraintExpr c (fun l => (t l : L)) ϑ (C 𝒜.D) = ((evalParameters c t 𝒜.D : ℚ) : L) from
      (eval₂_C _ _).trans (eval_specialize_rat_cast c t 𝒜.D)] at h
  obtain ⟨polyW, hPolyW⟩ : ∃ P : L[X], P = 𝒜.W.map (evalParameters c (MonicPolynomialData.point2 t L)) := ⟨_, rfl⟩
  obtain ⟨polyFam, hPolyFam⟩ : ∃ P : ζ → L[X], P = fun i => (𝒜.secondaryRate g i).map (evalParameters c (MonicPolynomialData.point2 t L)) := ⟨_, rfl⟩
  have hWMonic : polyW.Monic := by rw [hPolyW]; exact 𝒜.monic.1.map _
  have hFamMonic : ∀ i, (polyFam i).Monic := fun i => by rw [hPolyFam]; exact (𝒜.monic.2 g i).map _
  have hWSplits : polyW.Splits := by rw [hPolyW]; exact hWs
  have hFamSplits : ∀ i, (polyFam i).Splits := fun i => by rw [hPolyFam]; exact hFamilySplits g i
  have hWRoots : ∀ y, y ∈ polyW.roots ↔ evalConstraintExpr c (MonicPolynomialData.point2 t L) y 𝒜.W = 0 := by
    intro y; rw [mem_roots hWMonic.ne_zero, IsRoot.def, hPolyW, eval_map]; rfl
  have hFamRoots : ∀ i y, y ∈ (polyFam i).roots ↔ evalConstraintExpr c (MonicPolynomialData.point2 t L) y (𝒜.secondaryRate g i) = 0 := by
    intro i y; rw [mem_roots (hFamMonic i).ne_zero, IsRoot.def, hPolyFam, eval_map]; rfl
  have hDUnit : IsUnit (evalParameters c (MonicPolynomialData.point2 t L) 𝒜.D) := by rw [hEvalCast]; exact isUnit_iff_ne_zero.2 hDCastNe
  have hWNodup : polyW.roots.Nodup := by
    refine roots_nodup_of_derivative_ne_zero hWMonic.ne_zero fun y hy => ?_
    have hy' : evalConstraintExpr c (MonicPolynomialData.point2 t L) y 𝒜.W = 0 := (hWRoots y).1 ((mem_roots hWMonic.ne_zero).2 hy)
    rw [hPolyW, derivative_map, eval_map]
    exact ((htSpec L (MonicPolynomialData.point2 t L) y hDUnit hy').1).ne_zero
  have hFamNodup : ∀ i, (polyFam i).roots.Nodup := by
    intro i
    refine nodup_roots ?_
    have h := Polynomial.Separable.map (f := algebraMap ℚ L) (hsep g i)
    rw [map_specialize_rat_cast] at h
    rw [hPolyFam]; exact h
  obtain ⟨A, hA⟩ : ∃ s : Finset L, s = polyW.roots.toFinset := ⟨_, rfl⟩
  obtain ⟨rootSets, hRootSets⟩ : ∃ s : ζ → Finset L, s = fun i => (polyFam i).roots.toFinset := ⟨_, rfl⟩
  have hMemA : ∀ y, y ∈ A ↔ evalConstraintExpr c (MonicPolynomialData.point2 t L) y 𝒜.W = 0 := by
    intro y; simp only [hA, Multiset.mem_toFinset, hWRoots]
  have hMemRoots : ∀ i y, y ∈ rootSets i ↔ evalConstraintExpr c (MonicPolynomialData.point2 t L) y (𝒜.secondaryRate g i) = 0 := by
    intro i y; simp only [hRootSets, Multiset.mem_toFinset, hFamRoots]
  have hCardA : Fintype.card A ≤ δ := by
    rw [Fintype.card_coe, hA]
    refine (card_distinct_roots_le_nat_degree polyW).trans ?_
    rw [hPolyW]; exact natDegree_map_le.trans hPoint.deg.1
  have hCardRoots : ∀ i, Fintype.card (rootSets i) ≤ δ := by
    intro i
    rw [Fintype.card_coe, hRootSets]
    refine (card_distinct_roots_le_nat_degree (polyFam i)).trans ?_
    rw [hPolyFam]; exact natDegree_map_le.trans (hPoint.deg.2 g i)
  have hMapsTo : ∀ i (a : A), evalConstraintExpr c (MonicPolynomialData.point2 t L) (a : L) (𝒜.exceptionRateNNReal g i) ∈ rootSets i := fun i a =>
    (hMemRoots i _).2 ((htSpec L (MonicPolynomialData.point2 t L) a hDUnit ((hMemA a).1 a.2)).2 g i)
  obtain ⟨S, hSProp, hSBound⟩ : ∃ S : (specializeLocalPolynomialData 𝒜 g c t).SplittingData (algebraMap ℚ L) A (fun i => rootSets i),
      (∀ a, S.Θ a = a) ∧ (∀ i σ', S.ρ i σ' = σ') := by
    refine ⟨⟨(fun a => (a : L)), (fun i σ' => (σ' : L)), (fun i a => ⟨_, hMapsTo i a⟩),
      ⟨Subtype.val_injective, fun i => Subtype.val_injective⟩, ⟨?_, fun i => ?_⟩,
      (fun i a => eval_map_eval_parameters2 c t (𝒜.exceptionRateNNReal g i) (a : L))⟩, fun _ => rfl, fun _ _ => rfl⟩
    · exact ((map_specialize_rat_cast c t 𝒜.W).trans hPolyW.symm).trans (by subst hA; exact eq_prod_roots_of_monic_split_nodup hWMonic hWSplits hWNodup)
    · exact ((map_specialize_rat_cast c t (𝒜.secondaryRate g i)).trans (congrFun hPolyFam i).symm).trans
        (by subst hRootSets; exact eq_prod_roots_of_monic_split_nodup (hFamMonic i) (hFamSplits i) (hFamNodup i))
  obtain ⟨H, hH⟩ : ∃ H : ℝ, H = ((E : ℝ) + 1) * J := ⟨_, rfl⟩
  have hHNonneg : 0 ≤ H := by rw [hH]; exact mul_nonneg (by positivity) hJNonneg
  have hK0 : 0 ≤ (δ : ℝ) * H := mul_nonneg (Nat.cast_nonneg _) hHNonneg
  have hMulLe : ∀ a : ℕ, a ≤ E → (a : ℝ) * J ≤ E * J := fun a ha =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hJNonneg
  have hExpSum : ∀ a : ℕ, a ≤ E → Real.exp (a * J) + Real.exp (a * J) ≤ Real.exp H := by
    intro a ha
    have h2 : (2 : ℝ) ≤ Real.exp J := by linarith [Real.add_one_le_exp J]
    have h3 : Real.exp (a * J) * Real.exp J ≤ Real.exp H := by
      rw [← Real.exp_add, Real.exp_le_exp, hH]; linarith [hMulLe a ha]
    nlinarith [Real.exp_pos (a * J)]
  have hExpLe : ∀ a : ℕ, a ≤ E → Real.exp (a * J) ≤ Real.exp H := fun a ha =>
    le_trans (by linarith [Real.exp_pos (a * J)]) (hExpSum a ha)
  have hYE : ∀ j, expEta j + expBound7 ≤ E := fun j => by
    have h : expEta j ≤ ∑ j, expEta j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  have hRE : ∀ i, degs i ≤ E := fun i => by
    have h : degs i ≤ ∑ i, degs i := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have heLeE : ∀ i, eZ i + expBound7 ≤ E := fun i => by
    have h : eZ i ≤ ∑ i, eZ i := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hNormPairs : ∀ p : A × A, ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ (p.1 ≠ p.2 →
      IsIntegral ℤ ((N : L) / ((VX : L) * ((p.1 : L) - p.2))) ∧
      ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ ((VX : L) * ((p.1 : L) - p.2))‖) := by
    intro p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, by rw [Nat.cast_one, Real.log_one]; exact hK0, fun h => absurd hp h⟩
    · have h1 := iX p.1 ((hMemA _).1 p.1.2)
      have h2 := iX p.2 ((hMemA _).1 p.2.2)
      have hint : IsIntegral ℤ ((VX : L) * ((p.1 : L) - p.2)) := by rw [mul_sub]; exact h1.1.sub h2.1
      have hNonzero : (VX : L) * ((p.1 : L) - p.2) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 hVXPos.ne') (sub_ne_zero.2 fun h => hp (Subtype.ext h))
      have hHouseLe11 : house ((VX : L) * ((p.1 : L) - p.2)) ≤ Real.exp H := by
        refine house_le_of_forall_norm_le2 (Real.exp_pos _).le fun φ => ?_
        rw [mul_sub, map_sub]
        refine (norm_sub_le _ _).trans ((add_le_add ((norm_embedding_le_house7 _ φ).trans h1.2)
          ((norm_embedding_le_house7 _ φ).trans h2.2)).trans (hExpSum expA4 (by omega)))
      obtain ⟨N, hNPos45, hLogLe75, hSep18, hProp21⟩ := hNB L δ _ H hfin hint hNonzero hHNonneg hHouseLe11
      exact ⟨N, hNPos45, hLogLe75, fun _ => ⟨hSep18, hProp21⟩⟩
  choose nums hPos67 hPairBound11 hNormPairs using hNormPairs
  have hNormRootPairs : ∀ i (p : rootSets i × rootSets i), ∃ N : ℕ, 0 < N ∧ Real.log N ≤ δ * H ∧ (p.1 ≠ p.2 →
      IsIntegral ℤ ((N : L) / ((vol i : L) * ((p.1 : L) - p.2))) ∧
      ∀ τ : L →+* ℂ, Real.exp (-(δ * H)) ≤ ‖τ ((vol i : L) * ((p.1 : L) - p.2))‖) := by
    intro i p
    by_cases hp : p.1 = p.2
    · exact ⟨1, one_pos, by rw [Nat.cast_one, Real.log_one]; exact hK0, fun h => absurd hp h⟩
    · have h1 := iR i p.1 ((hMemRoots i _).1 p.1.2)
      have h2 := iR i p.2 ((hMemRoots i _).1 p.2.2)
      have hint : IsIntegral ℤ ((vol i : L) * ((p.1 : L) - p.2)) := by rw [mul_sub]; exact h1.1.sub h2.1
      have hNonzero : (vol i : L) * ((p.1 : L) - p.2) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 (hVolPos2 i).ne') (sub_ne_zero.2 fun h => hp (Subtype.ext h))
      have hHouseLe11 : house ((vol i : L) * ((p.1 : L) - p.2)) ≤ Real.exp H := by
        refine house_le_of_forall_norm_le2 (Real.exp_pos _).le fun φ => ?_
        rw [mul_sub, map_sub]
        refine (norm_sub_le _ _).trans ((add_le_add ((norm_embedding_le_house7 _ φ).trans h1.2)
          ((norm_embedding_le_house7 _ φ).trans h2.2)).trans (hExpSum (degs i) (hRE i)))
      obtain ⟨N, hNPos45, hLogLe75, hSep18, hProp21⟩ := hNB L δ _ H hfin hint hNonzero hHNonneg hHouseLe11
      exact ⟨N, hNPos45, hLogLe75, fun _ => ⟨hSep18, hProp21⟩⟩
  choose factors3 hProductNonneg5 hIndexedPairBound hNormRootPairs using hNormRootPairs
  obtain ⟨normDenom, hNormDPos, hNormDBound, hNormDAux, hNormDSpec⟩ := hNB L δ _ H hfin hIntegral.1
    (mul_ne_zero (Nat.cast_ne_zero.2 hDenomPos.ne') hDCastNe) hHNonneg (hIntegral.2.trans (hExpLe expBound7 (by omega)))
  have hAvoidPt := hBIntegral L ϑ hComparison
  have hEvalNe : evalConstraintExpr c (MonicPolynomialData.point2 t L) ϑ (𝒜.be g) ≠ 0 := fun h => hPoint.ne g (by
    show evalConstraintExpr c (MonicPolynomialData.point2 t L) ϑ (𝒜.be g) / evalParameters c (MonicPolynomialData.point2 t L) 𝒜.D = 0
    rw [h, zero_div])
  have hDenomExp : (denomD : ℝ) ≤ Real.exp (expBound7 * J) := nat_cast_le_exp_of_log_le hDenomPos hDenomBound
  have hBExp : (denomB : ℝ) ≤ Real.exp (eB * J) := nat_cast_le_exp_of_log_le hBPos hBBound
  have hNormBound : ∀ φ : L →+* ℂ, ‖φ ((denomD : L) * ((denomB : L) * evalConstraintExpr c (MonicPolynomialData.point2 t L) ϑ (𝒜.be g)))‖ ≤
      Real.exp ((expBound7 + eB : ℕ) * J) := by
    intro φ
    rw [norm_embedding_nat_mul, Nat.cast_add, add_mul, Real.exp_add]
    exact mul_le_mul hDenomExp ((norm_embedding_le_house7 _ φ).trans hAvoidPt.2) (norm_nonneg _) (Real.exp_pos _).le
  obtain ⟨normBeDenom, hNormBePos, hNormBeBound, hNormBeAux, hNormBeSpec⟩ := hNB L δ _ H hfin ((isIntegral_natCast denomD : IsIntegral ℤ (denomD : L)).mul hAvoidPt.1)
    (mul_ne_zero (Nat.cast_ne_zero.2 hDenomPos.ne') (mul_ne_zero (Nat.cast_ne_zero.2 hBPos.ne') hEvalNe)) hHNonneg
    (house_le_of_forall_norm_le2 (Real.exp_pos _).le fun φ => (hNormBound φ).trans (hExpLe _ (by omega)))
  obtain ⟨V, hV⟩ : ∃ V : ℕ, V = VX * denomD * denomB * (∏ j, hInj2 j) * (∏ i, vol i) * (∏ i, hDvd3 i) *
      (normDenom * normBeDenom * (∏ p, nums p) * ∏ i, ∏ p, factors3 i p) := ⟨_, rfl⟩
  have hProdJPos : 0 < ∏ j, hInj2 j := Finset.prod_pos fun j _ => hFactorJPos j
  have hProdVolPos : 0 < ∏ i, vol i := Finset.prod_pos fun i _ => hVolPos2 i
  have hProdDvdPos : 0 < ∏ i, hDvd3 i := Finset.prod_pos fun i _ => hFactorIPos i
  have hProdPairPos : 0 < ∏ p, nums p := Finset.prod_pos fun p _ => hPos67 p
  have hInnerProdPos : ∀ i, 0 < ∏ p, factors3 i p := fun i => Finset.prod_pos fun p _ => hProductNonneg5 i p
  have hDoubleProdPos : 0 < ∏ i, ∏ p, factors3 i p := Finset.prod_pos fun i _ => hInnerProdPos i
  have p1 : 0 < VX * denomD := Nat.mul_pos hVXPos hDenomPos
  have p2 : 0 < VX * denomD * denomB := Nat.mul_pos p1 hBPos
  have hPrefixPos : 0 < VX * denomD * denomB * (∏ j, hInj2 j) := Nat.mul_pos p2 hProdJPos
  have hPrefixVolPos : 0 < VX * denomD * denomB * (∏ j, hInj2 j) * (∏ i, vol i) := Nat.mul_pos hPrefixPos hProdVolPos
  have hPrefixAllPos : 0 < VX * denomD * denomB * (∏ j, hInj2 j) * (∏ i, vol i) * (∏ i, hDvd3 i) := Nat.mul_pos hPrefixVolPos hProdDvdPos
  have hNormProdPos : 0 < normDenom * normBeDenom := Nat.mul_pos hNormDPos hNormBePos
  have hNormPairPos : 0 < normDenom * normBeDenom * (∏ p, nums p) := Nat.mul_pos hNormProdPos hProdPairPos
  have hNormAllPos : 0 < normDenom * normBeDenom * (∏ p, nums p) * ∏ i, ∏ p, factors3 i p := Nat.mul_pos hNormPairPos hDoubleProdPos
  have hV0 : 0 < V := by rw [hV]; exact Nat.mul_pos hPrefixAllPos hNormAllPos
  have dX : VX ∣ V := ⟨denomD * denomB * (∏ j, hInj2 j) * (∏ i, vol i) * (∏ i, hDvd3 i) *
      (normDenom * normBeDenom * (∏ p, nums p) * ∏ i, ∏ p, factors3 i p), by rw [hV]; ring⟩
  have hBNDvd : denomB * normDenom ∣ V := ⟨VX * denomD * (∏ j, hInj2 j) * (∏ i, vol i) * (∏ i, hDvd3 i) *
      (normBeDenom * (∏ p, nums p) * ∏ i, ∏ p, factors3 i p), by rw [hV]; ring⟩
  have hBeDvd : normBeDenom ∣ V := ⟨VX * denomD * denomB * (∏ j, hInj2 j) * (∏ i, vol i) * (∏ i, hDvd3 i) *
      (normDenom * (∏ p, nums p) * ∏ i, ∏ p, factors3 i p), by rw [hV]; ring⟩
  have hInjDvd : ∀ j, hInj2 j * normDenom ∣ V := fun j => by
    obtain ⟨m, hm⟩ : hInj2 j ∣ ∏ j, hInj2 j := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    exact ⟨VX * denomD * denomB * m * (∏ i, vol i) * (∏ i, hDvd3 i) * (normBeDenom * (∏ p, nums p) * ∏ i, ∏ p, factors3 i p),
      by rw [hV, hm]; ring⟩
  have hVolDvd : ∀ i, vol i ∣ V := fun i => by
    obtain ⟨m, hm⟩ : vol i ∣ ∏ i, vol i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact ⟨VX * denomD * denomB * (∏ j, hInj2 j) * m * (∏ i, hDvd3 i) * (normDenom * normBeDenom * (∏ p, nums p) * ∏ i, ∏ p, factors3 i p),
      by rw [hV, hm]; ring⟩
  have hDvdDvd : ∀ i, hDvd3 i * normDenom ∣ V := fun i => by
    obtain ⟨m, hm⟩ : hDvd3 i ∣ ∏ i, hDvd3 i := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact ⟨VX * denomD * denomB * (∏ j, hInj2 j) * (∏ i, vol i) * m * (normBeDenom * (∏ p, nums p) * ∏ i, ∏ p, factors3 i p),
      by rw [hV, hm]; ring⟩
  have hPairDvd : ∀ p, nums p ∣ V := fun p => by
    obtain ⟨m, hm⟩ : nums p ∣ ∏ p, nums p := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    exact ⟨VX * denomD * denomB * (∏ j, hInj2 j) * (∏ i, vol i) * (∏ i, hDvd3 i) * (normDenom * normBeDenom * m * ∏ i, ∏ p, factors3 i p),
      by rw [hV, hm]; ring⟩
  have hStepDvd : ∀ i p, factors3 i p ∣ V := fun i p => by
    obtain ⟨m₁, hm₁⟩ : (∏ p, factors3 i p) ∣ ∏ i, ∏ p, factors3 i p := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨m₂, hm₂⟩ : factors3 i p ∣ ∏ p, factors3 i p := Finset.dvd_prod_of_mem _ (Finset.mem_univ p)
    exact ⟨VX * denomD * denomB * (∏ j, hInj2 j) * (∏ i, vol i) * (∏ i, hDvd3 i) * (normDenom * normBeDenom * (∏ p, nums p) * (m₂ * m₁)),
      by rw [hV, hm₁, hm₂]; ring⟩
  have hsq : ∀ s : Finset L, Fintype.card s ≤ δ → ∑ _p : s × s, (δ : ℝ) * H ≤ δ ^ 2 * (δ * H) := by
    intro s hs
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hK0
    rw [sq]; exact_mod_cast Nat.mul_le_mul hs hs
  have hSumLe : ∑ i, ∑ _p : rootSets i × rootSets i, (δ : ℝ) * H ≤ Fintype.card ζ * δ ^ 2 * (δ * H) := by
    calc ∑ i, ∑ _p : rootSets i × rootSets i, (δ : ℝ) * H ≤ ∑ _i : ζ, (δ : ℝ) ^ 2 * (δ * H) :=
          Finset.sum_le_sum fun i _ => hsq (rootSets i) (hCardRoots i)
      _ = Fintype.card ζ * δ ^ 2 * (δ * H) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have hEJExpand : (E : ℝ) * J = expA4 * J + expBound7 * J + eB * J + ∑ j, (expEta j : ℝ) * J + ∑ i, (degs i : ℝ) * J +
      ∑ i, (eZ i : ℝ) * J := by
    rw [hE, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]; push_cast; ring
  have hLogV : Real.log V ≤ E * J + (2 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * (δ * H) := by
    have l1 := log_nat_mul_le_add hPrefixVolPos hProdDvdPos (log_nat_mul_le_add hPrefixPos hProdVolPos (log_nat_mul_le_add p2 hProdJPos (log_nat_mul_le_add p1 hBPos
      (log_nat_mul_le_add hVXPos hDenomPos hVXBound hDenomBound) hBBound) (log_nat_prod_le_sum Finset.univ hFactorJPos hFactorJBound))
      (log_nat_prod_le_sum Finset.univ hVolPos2 hVolBound2)) (log_nat_prod_le_sum Finset.univ hFactorIPos hFactorIBound)
    have hLogProd := log_nat_mul_le_add hNormPairPos hDoubleProdPos (log_nat_mul_le_add hNormProdPos hProdPairPos (log_nat_mul_le_add hNormDPos hNormBePos hNormDBound hNormBeBound)
      (log_nat_prod_le_sum Finset.univ hPos67 hPairBound11))
      (log_nat_prod_le_sum Finset.univ hInnerProdPos fun i => log_nat_prod_le_sum Finset.univ (hProductNonneg5 i) (hIndexedPairBound i))
    have l := log_nat_mul_le_add hPrefixAllPos hNormAllPos l1 hLogProd
    rw [← hV] at l
    have hA2 := hsq A hCardA
    linarith
  have hEJLe : E * J + (3 + δ ^ 2 + Fintype.card ζ * δ ^ 2) * (δ * H) ≤ (e : ℝ) * J := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 he) hJNonneg)
    rw [hH]; push_cast; ring
  have hCoefOne : (1 : ℝ) ≤ 3 + δ ^ 2 + Fintype.card ζ * δ ^ 2 := by
    have h1 : (0 : ℝ) ≤ Fintype.card ζ * δ ^ 2 := by positivity
    nlinarith [sq_nonneg (δ : ℝ)]
  have haJLe : ∀ a : ℕ, a ≤ E → (a : ℝ) * J + δ * H ≤ e * J := by
    intro a ha
    have := mul_le_mul_of_nonneg_right hCoefOne hK0
    linarith [hMulLe a ha]
  have hNormLower : ∀ τ : L →+* ℂ, Real.exp (-(δ * H + expBound7 * J)) ≤ ‖τ ((evalParameters c t 𝒜.D : ℚ) : L)‖ :=
    fun τ => exp_le_norm_of_scaled_lower hDenomExp τ (hNormDSpec τ)
  refine ⟨A, fun i => rootSets i, inferInstance, fun i => inferInstance, fun i => inferInstance, S,
    ⟨ϑ, (hMemA ϑ).2 hComparison⟩, V, hSProp _, hCardA, hCardRoots, hV0, ?_, ?_, ?_⟩
  · linarith [hLogV]
  · intro w q hw
    dsimp only [specializeLocalPolynomialData, Bounded2]
    simp only [hSProp, hSBound, aeval_specialize_eq_eval_constraint]
    refine ⟨⟨fun a => ?_, fun a a' haEqA => ?_⟩, fun i => ⟨fun σ' => ?_, fun σ' σ'' hσ => ?_⟩,
      fun a => ⟨?_, fun j => ?_⟩, fun i σ' => ?_, ?_⟩
    · exact hAux76 L w q V _ hw hV0 (integral_scaled_of_dvd dX (iX a ((hMemA _).1 a.2)).1)
    · exact (valuation_prime_pow_le_of_integral_div hw (hPos67 (a, a')) hV0 (hPairDvd (a, a'))
        (mul_ne_zero (Nat.cast_ne_zero.2 hVXPos.ne') (sub_ne_zero.2 fun h => haEqA (Subtype.ext h)))
        (hNormPairs (a, a') haEqA).1).trans (valuation_mul_le_of_is_integral (isIntegral_natCast VX : IsIntegral ℤ (VX : L)) _)
    · exact hAux76 L w q V _ hw hV0 (integral_scaled_of_dvd (hVolDvd i) (iR i σ' ((hMemRoots i _).1 σ'.2)).1)
    · exact (valuation_prime_pow_le_of_integral_div hw (hProductNonneg5 i (σ', σ'')) hV0 (hStepDvd i (σ', σ''))
        (mul_ne_zero (Nat.cast_ne_zero.2 (hVolPos2 i).ne') (sub_ne_zero.2 fun h => hσ (Subtype.ext h)))
        (hNormRootPairs i (σ', σ'') hσ).1).trans
        (valuation_mul_le_of_is_integral (isIntegral_natCast (vol i) : IsIntegral ℤ (vol i : L)) _)
    · exact hAux76 L w q V _ hw hV0 (integral_scaled_of_dvd hBNDvd
        (integral_scaled_div hDenomPos hDCastNe (hBIntegral L a ((hMemA _).1 a.2)).1 hNormDAux))
    · exact hAux76 L w q V _ hw hV0 (integral_scaled_of_dvd (hInjDvd j)
        (integral_scaled_div hDenomPos hDCastNe (hYAux4 j L a ((hMemA _).1 a.2)).1 hNormDAux))
    · exact hAux76 L w q V _ hw hV0 (integral_scaled_of_dvd (hDvdDvd i)
        (integral_scaled_div hDenomPos hDCastNe (hValBound2 i L σ' ((hMemRoots i _).1 σ'.2)).1 hNormDAux))
    · have h := valuation_prime_pow_le_of_integral_div hw hNormBePos hV0 hBeDvd
        (mul_ne_zero (Nat.cast_ne_zero.2 hDenomPos.ne') (mul_ne_zero (Nat.cast_ne_zero.2 hBPos.ne') hEvalNe)) hNormBeAux
      have e1 : (denomD : L) * ((denomB : L) * evalConstraintExpr c (MonicPolynomialData.point2 t L) ϑ (𝒜.be g)) =
          ((denomB : L) * ((denomD : L) * ((evalParameters c t 𝒜.D : ℚ) : L))) *
            (evalConstraintExpr c (MonicPolynomialData.point2 t L) ϑ (𝒜.be g) / ((evalParameters c t 𝒜.D : ℚ) : L)) := by
        rw [mul_div_assoc', eq_div_iff hDCastNe]; ring
      rw [e1] at h
      exact h.trans (valuation_mul_le_of_is_integral ((isIntegral_natCast denomB : IsIntegral ℤ (denomB : L)).mul hIntegral.1) _)
  · intro τ
    dsimp only [specializeLocalPolynomialData]
    simp only [hSProp, hSBound, aeval_specialize_eq_eval_constraint]
    refine ⟨fun a => ⟨?_, ?_, fun j => ?_, fun a' ha' => ?_⟩, fun i σ' => ⟨?_, ?_, fun σ'' hσ => ?_⟩, ?_⟩
    · exact (norm_embedding_le_of_scaled_house hVXPos (iX a ((hMemA _).1 a.2)).2 τ).trans
        (Real.exp_le_exp.2 ((le_add_of_nonneg_right hK0).trans (haJLe expA4 (by omega))))
    · rw [map_div₀, norm_div]
      refine (div_le_exp_add (norm_embedding_le_of_scaled_house hBPos (hBIntegral L a ((hMemA _).1 a.2)).2 τ) (hNormLower τ)).trans
        (Real.exp_le_exp.2 ?_)
      have := haJLe (eB + expBound7) (by omega); push_cast at this; linarith
    · rw [map_div₀, norm_div]
      refine (div_le_exp_add (norm_embedding_le_of_scaled_house (hFactorJPos j) (hYAux4 j L a ((hMemA _).1 a.2)).2 τ)
        (hNormLower τ)).trans (Real.exp_le_exp.2 ?_)
      have := haJLe (expEta j + expBound7) (hYE j); push_cast at this; linarith
    · have hNonzero : a ≠ a' := fun h => ha' h.symm
      refine le_trans (Real.exp_le_exp.2 ?_)
        (exp_le_norm_of_scaled_lower (nat_cast_le_exp_of_log_le hVXPos hVXBound) τ ((hNormPairs (a, a') hNonzero).2 τ))
      have := haJLe expA4 (by omega); linarith
    · exact (norm_embedding_le_of_scaled_house (hVolPos2 i) (iR i σ' ((hMemRoots i _).1 σ'.2)).2 τ).trans
        (Real.exp_le_exp.2 ((le_add_of_nonneg_right hK0).trans (haJLe (degs i) (hRE i))))
    · rw [map_div₀, norm_div]
      refine (div_le_exp_add (norm_embedding_le_of_scaled_house (hFactorIPos i) (hValBound2 i L σ' ((hMemRoots i _).1 σ'.2)).2 τ)
        (hNormLower τ)).trans (Real.exp_le_exp.2 ?_)
      have := haJLe (eZ i + expBound7) (heLeE i); push_cast at this; linarith
    · have hNonzero : σ' ≠ σ'' := fun h => hσ h.symm
      refine le_trans (Real.exp_le_exp.2 ?_)
        (exp_le_norm_of_scaled_lower (nat_cast_le_exp_of_log_le (hVolPos2 i) (hVolBound2 i)) τ ((hNormRootPairs i (σ', σ'') hNonzero).2 τ))
      have := haJLe (degs i) (hRE i); linarith
    · have hden : (denomB : L) * ((denomD : L) * ((evalParameters c t 𝒜.D : ℚ) : L)) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.2 hBPos.ne') (mul_ne_zero (Nat.cast_ne_zero.2 hDenomPos.ne') hDCastNe)
      have hNormPos : 0 < ‖τ ((denomB : L) * ((denomD : L) * ((evalParameters c t 𝒜.D : ℚ) : L)))‖ :=
        norm_pos_iff.2 ((map_ne_zero τ).2 hden)
      have hTauProductBound : ‖τ ((denomB : L) * ((denomD : L) * ((evalParameters c t 𝒜.D : ℚ) : L)))‖ ≤ Real.exp ((eB + expBound7 : ℕ) * J) := by
        rw [norm_embedding_nat_mul, Nat.cast_add, add_mul, Real.exp_add]
        exact mul_le_mul hBExp ((norm_embedding_le_house7 _ τ).trans hIntegral.2) (norm_nonneg _) (Real.exp_pos _).le
      have e2 : evalConstraintExpr c (MonicPolynomialData.point2 t L) ϑ (𝒜.be g) / ((evalParameters c t 𝒜.D : ℚ) : L) =
          (denomD : L) * ((denomB : L) * evalConstraintExpr c (MonicPolynomialData.point2 t L) ϑ (𝒜.be g)) /
            ((denomB : L) * ((denomD : L) * ((evalParameters c t 𝒜.D : ℚ) : L))) := by
        rw [div_eq_div_iff hDCastNe hden]; ring
      show Real.exp (-(e * J)) ≤ ‖τ (evalConstraintExpr c (MonicPolynomialData.point2 t L) ϑ (𝒜.be g) / ((evalParameters c t 𝒜.D : ℚ) : L))‖
      rw [e2, map_div₀, norm_div]
      refine le_trans (Real.exp_le_exp.2 ?_) (exp_neg_add_le_div (hNormBeSpec τ) hNormPos hTauProductBound)
      have := haJLe (eB + expBound7) (by omega); push_cast at this ⊢; linarith

def uniformSplittingExponent (G : ℕ) : ℕ :=
  (3 + 3 * G) * rootEvaluationExponent (G + 1) + (3 + G ^ 2 + G * G ^ 2) * G * ((3 + 3 * G) * rootEvaluationExponent (G + 1) + 1)

theorem uniform_splitting_bounds (hNB : conjugateLowerBound) (hAux76 : integralScaledValuationBound) : uniformSplittingBounds uniformSplittingExponent := by
  rintro γ σ ν η ζ φ _ _ _ _ _ 𝒜 δ k G g ⟨modularDeriv, exponentialOffset, hDataAux4, hYBound, -, hFamilySpec17, hFamilyLift⟩ hG
  have up : ∀ {q : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]}, Height4.BoundedCoeffPoly G q → Height4.BoundedCoeffPoly (G + 1) q := fun h =>
    ⟨h.1.trans G.le_succ, fun i => (intMvPolynomialFiltration _).mono (h.2 i) G.le_succ⟩
  have hXCoeffBound : Height4.BoundedCoeffPoly (G + 1) (X : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) :=
    ⟨natDegree_X_le.trans (by omega), fun i => (intMvPolynomialFiltration _).mono ((intMvPolynomialFiltration _).poly_X.2 i) (by omega)⟩
  have hDCoeffBound : Height4.BoundedCoeffPoly G (C 𝒜.D) := ⟨by simp, fun i => by
    rw [coeff_C]
    split_ifs
    exacts [modularDeriv, (intMvPolynomialFiltration _).topPath G]⟩
  have val : ∀ {m a : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]}, m.Monic → Height4.BoundedCoeffPoly G m → Height4.BoundedCoeffPoly (G + 1) a →
      ScaledRootEvaluationBound m a k (rootEvaluationExponent (G + 1)) := fun hm h₁ h₂ =>
    scaled_root_evaluation_bound hm (up h₁) h₂ (by omega) (by rw [Fintype.card_sum]; omega)
  refine splitting_bounds_of_root_evaluations hNB hAux76 𝒜 δ k g (val 𝒜.monic.1 exponentialOffset hXCoeffBound) (val 𝒜.monic.1 exponentialOffset (up hDCoeffBound)) (val 𝒜.monic.1 exponentialOffset (up (hDataAux4 g)))
    (fun j => val 𝒜.monic.1 exponentialOffset (up (hYBound g j))) (fun i => val (𝒜.monic.2 g i) (hFamilySpec17 g i) hXCoeffBound)
    (fun i => val (𝒜.monic.2 g i) (hFamilySpec17 g i) (up (hFamilyLift g i))) rfl ?_
  have h₁ : δ ≤ G := by omega
  have h₂ : Fintype.card ζ ≤ G := by omega
  have h₃ := Nat.mul_le_mul_right (rootEvaluationExponent (G + 1)) h₂
  have h₄ := Nat.mul_le_mul_right (rootEvaluationExponent (G + 1)) (by omega : Fintype.card η ≤ G)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, uniformSplittingExponent]
  gcongr <;> linarith

end ArithmeticCore.UniformSelection.Loc.Sized2
