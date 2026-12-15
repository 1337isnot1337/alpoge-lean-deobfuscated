/- Reading edition
Eliminates dependent Witt fiber variables using Jacobian cofactor degree bounds and
two-level polynomial normal forms to deduce an unrestricted Witt-polynomial elimination
bound from an input evaluation bound.
-/

module
public import P.AbelianHeights.E.EffectiveNullstellensatzAndHeightPipeline
public import P.AbelianHeights.Z.ZeroOffsetTowerCriterion
public import P.AbelianHeights.W.WittChartLiftingReduction
public import P.AbelianHeights.W.WeightedWittChartReduction

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore WittChartReduction2

namespace WittElimination

private theorem total_degree_pderiv_le {σ : Type} (f : MvPolynomial σ ℤ) (j : σ) :
    (pderiv j f).totalDegree ≤ f.totalDegree := by
  refine Finset.sup_le fun m hm => ?_
  have hc : f.coeff (m + Finsupp.single j 1) ≠ 0 := by
    intro h
    rw [mem_support_iff, coeff_pderiv, h, zero_mul] at hm
    exact hm rfl
  have h1 := le_totalDegree (mem_support_iff.mpr hc)
  have e : (m + Finsupp.single j 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  simp only [e] at h1
  omega

private theorem total_degree_det_le_card_mul4 {σ n : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ ℤ)) (D : ℕ) (h : ∀ a b, (M a b).totalDegree ≤ D) :
    M.det.totalDegree ≤ Fintype.card n * D := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun σ' _ => ?_)
  rw [Units.smul_def]
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  calc ∑ a, (M (σ' a) a).totalDegree ≤ ∑ _a : n, D := Finset.sum_le_sum fun a _ => h _ _
    _ = Fintype.card n * D := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]

variable {ι : Type}

variable (p : ℕ) [Fact p.Prime]

variable [Fintype ι] [DecidableEq ι] (V : JacobianPresentation ι)

omit [Fintype ι] in
private theorem exists_jacobian_det_factor_degree_le :
    ∃ q : MvPolynomial ι ℤ,
      V.Δ = (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det * q ∧
        q.totalDegree ≤ V.Δ.totalDegree := by
  obtain ⟨q, hq⟩ := V.dvd2
  by_cases hM : (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det = 0
  · exact ⟨0, by rw [hq, hM, zero_mul, mul_zero], by simp⟩
  by_cases hQZero6 : q = 0
  · exact ⟨0, by rw [hq, hQZero6], by simp⟩
  refine ⟨q, hq, ?_⟩
  rw [hq, totalDegree_mul_of_isDomain hM hQZero6]
  omega

private def dependentWittVariables2 : V.dependent → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2) :=
  fun j => X (fiberCoordinate (j : ι))

private theorem exists_bounded_variable_reductions {s : ℕ} (hs : V.HasComplexityAtMost s) :
    ∃ E : ℕ, E ≤ reductionDegreeBound s ∧ ∀ (p : ℕ) [Fact p.Prime] (l : ι),
    ∃ L, IsBoundedIndependentPolynomial p V 1 (p * E) L ∧
      V.frobeniusDelta p * X (fiberCoordinate l) - twoLevelEval _ L ∈ boundedEquationCombinations p V E := by
  obtain ⟨q, hq, hqSpec⟩ := exists_jacobian_det_factor_degree_le V
  set jacobianMat := Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i) with hMz
  set E : ℕ := q.totalDegree + (∑ d, ∑ i, (jacobianMat.adjugate d i).totalDegree) +
    (∑ i, ∑ j, (pderiv j (V.eqn i)).totalDegree) + (∑ i, (V.eqn i).totalDegree) +
    V.Δ.totalDegree with hE
  refine ⟨E, ?_, ?_⟩
  · have hn : Fintype.card V.dependent ≤ s := by
      rw [Fintype.card_coe]
      exact V.dependent.card_le_univ.trans hs.1
    have hm : Fintype.card ι ≤ s := hs.1
    have hDeltaDegLe : V.Δ.totalDegree ≤ s := hs.2.2.1
    have hpd : ∀ i (j : ι), (pderiv j (V.eqn i)).totalDegree ≤ s := fun i j =>
      (total_degree_pderiv_le _ _).trans (hs.2.1 i).1
    have hadj : ∀ d i, (jacobianMat.adjugate d i).totalDegree ≤ Fintype.card V.dependent * s := by
      intro d i
      rw [Matrix.adjugate_apply]
      refine total_degree_det_le_card_mul4 _ _ fun a b => ?_
      rw [Matrix.updateRow_apply]
      split_ifs
      · by_cases hb : b = d
        · subst hb
          simp
        · simp [hb]
      · simpa [hMz] using hpd a b
    have h1 : ∑ d, ∑ i, (jacobianMat.adjugate d i).totalDegree ≤
        Fintype.card V.dependent * (Fintype.card V.dependent * (Fintype.card V.dependent * s)) :=
      calc ∑ d, ∑ i, (jacobianMat.adjugate d i).totalDegree
          ≤ ∑ _d : V.dependent, ∑ _i : V.dependent, Fintype.card V.dependent * s :=
            Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun i _ => hadj d i
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h2 : ∑ i, ∑ j, (pderiv j (V.eqn i)).totalDegree ≤
        Fintype.card V.dependent * (Fintype.card ι * s) :=
      calc ∑ i, ∑ j, (pderiv j (V.eqn i)).totalDegree
          ≤ ∑ _i : V.dependent, ∑ _j : ι, s :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpd i j
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have h3 : ∑ i, (V.eqn i).totalDegree ≤ Fintype.card V.dependent * s :=
      calc ∑ i, (V.eqn i).totalDegree ≤ ∑ _i : V.dependent, s :=
            Finset.sum_le_sum fun i _ => (hs.2.1 i).1
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have g1 := Nat.mul_le_mul hn (Nat.mul_le_mul hn (Nat.mul_le_mul_right s hn))
    have g2 := Nat.mul_le_mul hn (Nat.mul_le_mul_right s hm)
    have hnMulLe := Nat.mul_le_mul_right s hn
    have hqs : q.totalDegree ≤ s := hqSpec.trans hDeltaDegLe
    have hELe : E ≤ s + s * (s * (s * s)) + s * (s * s) + s * s + s := by
      rw [hE]
      omega
    refine hELe.trans ?_
    simp only [reductionDegreeBound]
    nlinarith [Nat.zero_le (s * (s * (s * s))), Nat.zero_le (s * (s * s)), Nat.zero_le (s * s)]
  intro p _ l
  by_cases hl : l ∈ V.dependent
  · set d : V.dependent := ⟨l, hl⟩ with hd
    let φ : MvPolynomial ι ℤ →+* MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p) :=
      (frobenius (MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p)) p).comp (map (Int.castRingHom _))
    have hφ : ∀ g, φ g = map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) g ^ p := fun g => rfl
    have hDegPhi : ∀ g, (φ g).totalDegree ≤ p * g.totalDegree := fun g => by
      rw [hφ]
      exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left p (total_degree_map_le14 _ g))
    let ψ : MvPolynomial ι ℤ →+* CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2) :=
      (baseEmbedding2 (PrimeCoordinates.PrimeFieldClosure p)).toRingHom.comp φ
    have hψ : ∀ g, ψ g = wittFrobeniusSubstitution p _ _ (map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) g) := fun g => by
      rw [frobenius_lift_eq_base_map_pow]
      rfl
    choose h hDegLe46 hrel using fun i => differenceChartEquations_coeff_one p V i
    let liftedEqn : V.dependent → MvPolynomial ι (MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p)) := fun i =>
      ∑ j ∈ (V.dependent)ᶜ, C (φ (pderiv j (V.eqn i))) * X j + C (h i)
    let L := -(C (φ q) * ∑ i, C (φ (jacobianMat.adjugate d i)) * liftedEqn i)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    refine ⟨L, ?_, ?_⟩
    · have hS1 : ∀ i j, (pderiv j (V.eqn i)).totalDegree ≤
          ∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree := fun i j =>
        (Finset.single_le_sum (f := fun j' => (pderiv j' (V.eqn i)).totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' => ∑ j', (pderiv j' (V.eqn i')).totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      have hDegLeSum : ∀ i, (V.eqn i).totalDegree ≤ ∑ i', (V.eqn i').totalDegree := fun i =>
        Finset.single_le_sum (f := fun i' => (V.eqn i').totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hS2 : ∀ i, (jacobianMat.adjugate d i).totalDegree ≤
          ∑ d', ∑ i', (jacobianMat.adjugate d' i').totalDegree := fun i =>
        (Finset.single_le_sum (f := fun i' => (jacobianMat.adjugate d i').totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun d' => ∑ i', (jacobianMat.adjugate d' i').totalDegree)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ d))
      have hLevelBound : ∀ i, IsBoundedIndependentPolynomial p V 1 (p * ((∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree) +
          ∑ i', (V.eqn i').totalDegree)) (liftedEqn i) := by
        intro i
        refine IsBoundedIndependentPolynomial.add p V (IsBoundedIndependentPolynomial.sum2 p V _ _ fun j hj => ?_) ?_
        · refine IsBoundedIndependentPolynomial.mono p V (IsBoundedIndependentPolynomial.mul p V (regular_at_infinity_C p V _)
            (regular_at_infinity_X p V (Finset.mem_compl.1 hj))) le_rfl ?_
          have := (hDegPhi (pderiv j (V.eqn i))).trans (Nat.mul_le_mul_left p (hS1 i j))
          have h2 := Nat.mul_le_mul_left p
            (Nat.le_add_right (∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree)
              (∑ i', (V.eqn i').totalDegree))
          omega
        · refine IsBoundedIndependentPolynomial.mono p V (regular_at_infinity_C p V _) (Nat.zero_le _) ?_
          have := (hDegLe46 i).trans (Nat.mul_le_mul_left p (hDegLeSum i))
          have h2 := Nat.mul_le_mul_left p
            (Nat.le_add_left (∑ i', (V.eqn i').totalDegree)
              (∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree))
          omega
      have hAdjBound : IsBoundedIndependentPolynomial p V 1 (p * (∑ d', ∑ i', (jacobianMat.adjugate d' i').totalDegree) +
          p * ((∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree) + ∑ i', (V.eqn i').totalDegree))
          (∑ i, C (φ (jacobianMat.adjugate d i)) * liftedEqn i) := by
        refine IsBoundedIndependentPolynomial.sum2 p V _ _ fun i _ => ?_
        refine IsBoundedIndependentPolynomial.mono p V (IsBoundedIndependentPolynomial.mul p V (regular_at_infinity_C p V _) (hLevelBound i)) le_rfl ?_
        have := (hDegPhi (jacobianMat.adjugate d i)).trans (Nat.mul_le_mul_left p (hS2 i))
        omega
      refine IsBoundedIndependentPolynomial.mono p V (IsBoundedIndependentPolynomial.neg2 p V
        (IsBoundedIndependentPolynomial.mul p V (regular_at_infinity_C p V (φ q)) hAdjBound)) le_rfl ?_
      have hq' := hDegPhi q
      have : p * q.totalDegree + (p * (∑ d', ∑ i', (jacobianMat.adjugate d' i').totalDegree) +
          p * ((∑ i', ∑ j', (pderiv j' (V.eqn i')).totalDegree) + ∑ i', (V.eqn i').totalDegree))
          ≤ p * E := by
        rw [hE]
        nlinarith
      omega
    · refine ⟨fun i => ψ (q * jacobianMat.adjugate d i), fun i => ?_, ?_⟩
      · refine mem_weight_at_most_mono9 (baseEmbedding_mem_weight p _ (φ (q * jacobianMat.adjugate d i))) ?_
        have hS2 : (jacobianMat.adjugate d i).totalDegree ≤
            ∑ d', ∑ i', (jacobianMat.adjugate d' i').totalDegree :=
          (Finset.single_le_sum (f := fun i' => (jacobianMat.adjugate d i').totalDegree)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
          (Finset.single_le_sum (f := fun d' => ∑ i', (jacobianMat.adjugate d' i').totalDegree)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ d))
        have hDegSumLe : q.totalDegree + (jacobianMat.adjugate d i).totalDegree ≤ E := by rw [hE]; omega
        have hDegLe51 : (φ (q * jacobianMat.adjugate d i)).totalDegree ≤ p * E :=
          (hDegPhi _).trans (Nat.mul_le_mul_left p ((totalDegree_mul _ _).trans hDegSumLe))
        have hDegLe : ((φ (q * jacobianMat.adjugate d i)).totalDegree : ℝ) ≤ p * E := by exact_mod_cast hDegLe51
        rw [div_le_iff₀ hp0]
        linarith
      · set Mat := ψ.mapMatrix jacobianMat with hLinear2
        have hadj : ∀ i, ψ (jacobianMat.adjugate d i) = Mat.adjugate d i := fun i => by
          rw [hLinear2, ← RingHom.map_adjugate]
          rfl
        have hDetFactor : V.frobeniusDelta p = Mat.det * ψ q := by
          rw [JacobianPresentation.frobeniusDelta, ← hψ, hq, map_mul, RingHom.map_det]
        have hCoeffOneEq : ∀ i, (V.differenceChartEquations p i).coeff 1 =
            Matrix.mulVec Mat (dependentWittVariables2 p V) i + twoLevelEval _ (liftedEqn i) := fun i => by
          rw [hrel i]
          simp only [liftedEqn, map_add, map_sum, map_mul, witt_eval_C, Matrix.mulVec, dotProduct,
            dependentWittVariables2, hLinear2, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hMz]
          rw [← Finset.sum_add_sum_compl V.dependent, ← Finset.sum_coe_sort V.dependent]
          simp only [twoLevelEval, eval₂Hom_X', add_assoc, ← hψ]
          rfl
        have hL : twoLevelEval _ L =
            -(ψ q * Matrix.mulVec Mat.adjugate (fun i => twoLevelEval _ (liftedEqn i)) d) := by
          simp only [L, map_neg, map_mul, map_sum, witt_eval_C, Matrix.mulVec, dotProduct, ← hadj]
          rfl
        have key : ∑ i, ψ (q * jacobianMat.adjugate d i) * (V.differenceChartEquations p i).coeff 1 =
            ψ q * Matrix.mulVec Mat.adjugate (fun i => (V.differenceChartEquations p i).coeff 1) d := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, map_mul, hadj]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [key, show (fun i => (V.differenceChartEquations p i).coeff 1) =
            Matrix.mulVec Mat (dependentWittVariables2 p V) + (fun i => twoLevelEval _ (liftedEqn i))
              from funext hCoeffOneEq,
          Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
          Matrix.one_mulVec, hL, hDetFactor]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dependentWittVariables2, hd]
        ring
  · refine ⟨C (map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) V.Δ ^ p) * X l, ?_, ?_⟩
    · refine IsBoundedIndependentPolynomial.mono p V (IsBoundedIndependentPolynomial.mul p V (regular_at_infinity_C p V _) (regular_at_infinity_X p V hl))
        le_rfl ?_
      have h1 := (totalDegree_pow (map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) V.Δ) p).trans
        (Nat.mul_le_mul_left p (total_degree_map_le14 _ V.Δ))
      have h2 : V.Δ.totalDegree ≤ E := by rw [hE]; omega
      have h3 := Nat.mul_le_mul_left p h2
      omega
    · have e : V.frobeniusDelta p * X (fiberCoordinate l) -
          twoLevelEval _ (C (map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) V.Δ ^ p) * X l) = 0 := by
        rw [map_mul, witt_eval_C, frobeniusDelta_eq_pow, map_pow]
        simp [twoLevelEval]
      rw [e]
      exact zero_mem_nilpotent_witt_ideal p V _

omit [Fintype ι] in
private theorem monomial_reduction_of_variable_reductions2 (N₀ : ℕ) (integerShift : ℝ) (hKappaNonneg10 : 0 ≤ integerShift) (k : ℕ)
    (hL : ∀ l, ∃ L, IsBoundedIndependentPolynomial p V 1 (p * N₀) L ∧
      V.frobeniusDelta p * X (fiberCoordinate l) - twoLevelEval _ L ∈ boundedEquationCombinations p V integerShift)
    (a : WittMultiIndex (fun _ : ι => 2)) (ha : indexWeight p 1 a ≤ k) :
    HasBoundedWittReduction p V (secondCoordinateDegree a) (baseCoordinateDegree a + secondCoordinateDegree a * (p * N₀))
      ((baseCoordinateDegree a : ℝ) / p +
        secondCoordinateDegree a * (integerShift + V.Δ.totalDegree + 1 + (k + N₀ * k + k))) (monomial a 1) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  induction a using Finsupp.induction with
  | zero => simpa [baseCoordinateDegree, secondCoordinateDegree] using witt_reduction_one p V
  | single_add v e a _ _ ih =>
    have h1 : indexWeight p 1 (Finsupp.single v e + a) = indexWeight p 1 (Finsupp.single v e) + indexWeight p 1 a :=
      map_add _ _ _
    have hWeightNonneg : 0 ≤ indexWeight p 1 (Finsupp.single v e) := indexWeight_nonneg (fun _ => zero_le_one) _
    have iha := ih (by linarith)
    have hca := index_weight_eq_coordinate_degrees p (Finsupp.single v e + a)
    have e1 : secondCoordinateDegree (Finsupp.single v e + a) = e * v.1.2 + secondCoordinateDegree a := by
      rw [secondCoordinateDegree, secondCoordinateDegree, map_add, Finsupp.weight_single, smul_eq_mul]
    have e2 : baseCoordinateDegree (Finsupp.single v e + a) = e * (1 - v.1.2) + baseCoordinateDegree a := by
      rw [baseCoordinateDegree, baseCoordinateDegree, map_add, Finsupp.weight_single, smul_eq_mul]
    rw [monomial_single_add]
    rw [e1, e2] at hca ⊢
    obtain ⟨⟨l, j⟩, hj⟩ := v
    have hj' : j < 2 := hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · have h2 := HasBoundedWittReduction.base_variable_pow_mul p V iha l e
      simp only [mul_zero, zero_add, Nat.sub_zero, mul_one]
      refine HasBoundedWittReduction.of_le2 p V h2 (le_of_eq (by ring)) (le_of_eq ?_)
      push_cast
      ring
    · obtain ⟨L, hLDegree, hLSpec⟩ := hL l
      simp only [mul_one, Nat.sub_self, mul_zero, zero_add] at hca ⊢
      have hZNonneg3 : (0 : ℝ) ≤ (baseCoordinateDegree a : ℝ) / p := by positivity
      have hR : ((baseCoordinateDegree a + secondCoordinateDegree a * (p * N₀) + e * (p * N₀) : ℕ) : ℝ) / p +
          (secondCoordinateDegree a + e) ≤ (k + N₀ * k + k : ℕ) := by
        have hDegreeAddLe : ((e + secondCoordinateDegree a : ℕ) : ℝ) ≤ k := by push_cast at hca ⊢; linarith
        have hBaseDegDivLe : (baseCoordinateDegree a : ℝ) / p ≤ k := by push_cast at hca; linarith
        have hN : ((e + secondCoordinateDegree a : ℕ) : ℝ) * N₀ ≤ k * N₀ :=
          mul_le_mul_of_nonneg_right hDegreeAddLe (by positivity)
        push_cast at hDegreeAddLe hN ⊢
        rw [add_div, add_div]
        have : ((secondCoordinateDegree a : ℝ) * (p * N₀)) / p = secondCoordinateDegree a * N₀ := by
          field_simp
        have h' : ((e : ℝ) * (p * N₀)) / p = e * N₀ := by field_simp
        rw [this, h']
        nlinarith
      have hκ : (0 : ℝ) ≤ (baseCoordinateDegree a : ℝ) / p +
          secondCoordinateDegree a * (integerShift + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) := by positivity
      have h2 := HasBoundedWittReduction.second_variable_pow_mul p V iha hκ hKappaNonneg10 l L hLDegree hLSpec e hR
      rw [show e + secondCoordinateDegree a = secondCoordinateDegree a + e by ring]
      refine HasBoundedWittReduction.of_le2 p V h2 (le_of_eq (by ring)) (le_of_eq ?_)
      push_cast
      ring

private theorem bounded_witt_reduction_of_is_bounded {s : ℕ} (hs : V.HasComplexityAtMost s) (k : ℕ) :
    ∀ (p : ℕ) [Fact p.Prime] (A : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)), A ∈ weightAtMost p _ _ 1 k →
    ∃ (Q : MvPolynomial ι (MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p)))
      (B : V.dependent → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)),
      (∀ m ∈ Q.support, (∀ j ∈ V.dependent, m j = 0) ∧ m.degree ≤ k ∧
        (Q.coeff m).totalDegree ≤ p * reducedPolynomialDegreeBound s k) ∧
      (∀ i, B i ∈ weightAtMost p _ _ 1 (reductionMultiplierDegreeBound s k)) ∧
      V.frobeniusDelta p ^ k * A = twoLevelEval _ Q + ∑ i, B i * (V.differenceChartEquations p i).coeff 1 := by
  obtain ⟨N₀, hN₀, hL⟩ := exists_bounded_variable_reductions V hs
  have hDeltaDegLe : V.Δ.totalDegree ≤ s := hs.2.2.1
  have hc : k + N₀ * k + k * V.Δ.totalDegree ≤ reducedPolynomialDegreeBound s k := by
    have a := Nat.mul_le_mul_left k hN₀
    have b := Nat.mul_le_mul_left k hDeltaDegLe
    simp only [reducedPolynomialDegreeBound]
    nlinarith
  have hk₂ : k + (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree ≤
      reductionMultiplierDegreeBound s k := by
    have a := Nat.mul_le_mul_left k hN₀
    have b := Nat.mul_le_mul_left k hDeltaDegLe
    have inner : N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k) ≤
        reductionDegreeBound s + s + 1 + reducedPolynomialDegreeBound s k + k := by
      simp only [reducedPolynomialDegreeBound]
      nlinarith
    have c2 := Nat.mul_le_mul_right k inner
    simp only [reductionMultiplierDegreeBound]
    omega
  intro p _ A hA
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hSupportBound : ∀ a ∈ A.support, HasBoundedWittReduction p V k (p * (k + N₀ * k + k * V.Δ.totalDegree))
      ((k + (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree : ℕ) : ℝ)
      (monomial a (A.coeff a)) := by
    intro a ha
    have hda : indexWeight p 1 a ≤ k := (mem_weightAtMost_iff.1 hA) a ha
    have hc := index_weight_eq_coordinate_degrees p a
    have hZNonneg3 : (0 : ℝ) ≤ (baseCoordinateDegree a : ℝ) / p := by positivity
    have hs : (secondCoordinateDegree a : ℝ) ≤ k := by linarith
    have hBaseDegDivLe : (baseCoordinateDegree a : ℝ) / p ≤ k := by
      have : (0 : ℝ) ≤ secondCoordinateDegree a := by positivity
      linarith
    have hz' : baseCoordinateDegree a ≤ p * k := by
      have : (baseCoordinateDegree a : ℝ) ≤ p * k := by
        rw [div_le_iff₀ hp0] at hBaseDegDivLe
        linarith
      exact_mod_cast this
    have hs' : secondCoordinateDegree a ≤ k := by exact_mod_cast hs
    have h1 := monomial_reduction_of_variable_reductions2 p V N₀ N₀ (by positivity) k (hL p) a hda
    have h2 := HasBoundedWittReduction.raise_denominator_power p V h1 (k - secondCoordinateDegree a)
    rw [show secondCoordinateDegree a + (k - secondCoordinateDegree a) = k by omega] at h2
    have h3 := HasBoundedWittReduction.const_mul3 p V h2 (A.coeff a)
    rw [show monomial a (A.coeff a) = C (A.coeff a) * monomial a 1 by
      rw [C_mul_monomial, mul_one]]
    refine HasBoundedWittReduction.of_le2 p V h3 ?_ ?_
    · have a1 : secondCoordinateDegree a * (p * N₀) ≤ k * (p * N₀) := Nat.mul_le_mul_right _ hs'
      have a2 : (k - secondCoordinateDegree a) * (p * V.Δ.totalDegree) ≤ k * (p * V.Δ.totalDegree) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      refine (Nat.add_le_add (Nat.add_le_add hz' a1) a2).trans (le_of_eq ?_)
      ring
    · have hSubLeK : ((k - secondCoordinateDegree a : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le _ _
      have hBoundLe : (secondCoordinateDegree a : ℝ) * (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) ≤
          k * (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) :=
        mul_le_mul_of_nonneg_right hs (by positivity)
      have hSubDegreeLe : ((k - secondCoordinateDegree a : ℕ) : ℝ) * V.Δ.totalDegree ≤ k * V.Δ.totalDegree :=
        mul_le_mul_of_nonneg_right hSubLeK (by positivity)
      push_cast
      linarith
  have hsum : ∀ s : Finset (WittMultiIndex (fun _ : ι => 2)), s ⊆ A.support →
      HasBoundedWittReduction p V k (p * (k + N₀ * k + k * V.Δ.totalDegree))
        ((k + (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k + k * V.Δ.totalDegree : ℕ) : ℝ)
        (∑ a ∈ s, monomial a (A.coeff a)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using witt_reduction_zero p V k _ _
    | insert a s ha ih =>
      intro hs
      rw [Finset.sum_insert ha]
      exact HasBoundedWittReduction.add p V (hSupportBound a (hs (Finset.mem_insert_self _ _)))
        (ih ((Finset.subset_insert _ _).trans hs))
  have hfin := hsum A.support subset_rfl
  rw [← A.as_sum] at hfin
  have hDegSum : ((k + (N₀ + V.Δ.totalDegree + 1 + (k + N₀ * k + k)) * k +
      k * V.Δ.totalDegree : ℕ) : ℝ) ≤ (reductionMultiplierDegreeBound s k : ℝ) := by exact_mod_cast hk₂
  have hRes := HasBoundedWittReduction.of_le2 p V hfin (Nat.mul_le_mul_left p hc) hDegSum
  obtain ⟨Q, hQ, B, hB, hBe⟩ := hRes
  refine ⟨Q, B, fun m hm => ⟨(hQ m hm).1, (hQ m hm).2.1, (hQ m hm).2.2⟩, fun i => hB i, ?_⟩
  rw [← hBe]
  ring

end WittElimination

open WittElimination

theorem witt_elimination_bound : wittNullstellensatzFromAlgebraic := by
  intro T C hM ι _ _ V s k hs p _ _ A hA hAProp
  obtain ⟨Q, B, hQ, hB, hEliminate⟩ := bounded_witt_reduction_of_is_bounded V hs k p A hA
  set c := reducedPolynomialDegreeBound s k with hc
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hDeltaDegLe : V.Δ.totalDegree ≤ s := hs.2.2.1
  have hCoeffDeg : ∀ m, (Q.coeff m).totalDegree ≤ p * c := fun m => by
    by_cases hm : m ∈ Q.support
    · exact (hQ m hm).2.2
    · rw [notMem_support_iff.1 hm, totalDegree_zero]
      exact Nat.zero_le _
  have hQp : ∀ m, (Q.coeff m).totalDegree + 1 ≤ p * (c + 1) := fun m => by
    have := hCoeffDeg m
    rw [Nat.mul_succ]
    omega
  have hm : ∀ m, ∃ c' : V.dependent → MvPolynomial ι (PrimeCoordinates.PrimeFieldClosure p),
      (∀ i, (c' i).totalDegree ≤ C s * ((Q.coeff m).totalDegree + 1)) ∧
      map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) V.Δ ^ (T s * ((Q.coeff m).totalDegree + 1)) *
          Q.coeff m = ∑ i, c' i * map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) (V.eqn i) :=
    fun m => hM ι V s hs (PrimeCoordinates.PrimeFieldClosure p) (Q.coeff m) (fun S _ _ x hx hΔ =>
      coeff_vanishes_of_frobenius_relation p V A hAProp k Q B (fun m hm => (hQ m hm).1) hEliminate m S x hx hΔ)
  choose c' hDegLe7 hCEq2 using hm
  set Δ' := map (Int.castRingHom (PrimeCoordinates.PrimeFieldClosure p)) V.Δ with hDeltaAux
  set N := p * (T s * (c + 1)) with hN
  have hNLarge : ∀ m, T s * ((Q.coeff m).totalDegree + 1) ≤ N := fun m => by
    calc T s * ((Q.coeff m).totalDegree + 1) ≤ T s * (p * (c + 1)) :=
          Nat.mul_le_mul_left _ (hQp m)
      _ = N := by rw [hN]; ring
  have key : ∀ m, V.frobeniusDelta p ^ (T s * (c + 1)) * baseEmbedding2 (PrimeCoordinates.PrimeFieldClosure p) (Q.coeff m) =
      ∑ i, baseEmbedding2 (PrimeCoordinates.PrimeFieldClosure p)
        (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i) *
          (V.differenceChartEquations p i).coeff 0 := by
    intro m
    rw [frobeniusDelta_eq_pow, ← pow_mul, ← map_pow, ← map_mul]
    have e : Δ' ^ (p * (T s * (c + 1))) * Q.coeff m =
        Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) *
          (Δ' ^ (T s * ((Q.coeff m).totalDegree + 1)) * Q.coeff m) := by
      rw [← mul_assoc (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1))), ← pow_add,
        Nat.sub_add_cancel (hNLarge m)]
    rw [e, hCEq2 m, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [differenceChartEquations_coeff_zero, ← map_mul, mul_assoc]
  refine ⟨fun i j => if j = 0 then
      ∑ m ∈ Q.support, firstWittCoordMonomial (PrimeCoordinates.PrimeFieldClosure p) m *
        baseEmbedding2 (PrimeCoordinates.PrimeFieldClosure p) (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i)
    else V.frobeniusDelta p ^ (T s * (c + 1)) * B i, ?_, ?_⟩
  · intro i j
    have hk₂ : (0 : ℝ) ≤ (reductionMultiplierDegreeBound s k : ℝ) := by positivity
    by_cases hj : j = 0
    · simp only [hj, ite_true]
      refine Submodule.sum_mem _ fun m hMemSupport => ?_
      have h1 := eisensteinMonomial_mem_weight p (PrimeCoordinates.PrimeFieldClosure p) m
      have h2 := baseEmbedding_mem_weight p (PrimeCoordinates.PrimeFieldClosure p)
        (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i)
      refine mem_weight_at_most_mono9 (mul_mem_weightAtMost h1 h2) ?_
      have hTermDeg : (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i).totalDegree ≤
          p * ((c + 1) * (s * T s + C s)) := by
        have a1 := totalDegree_mul (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1))) (c' m i)
        have a2 : (Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1))).totalDegree ≤
            (N - T s * ((Q.coeff m).totalDegree + 1)) * V.Δ.totalDegree :=
          (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (total_degree_map_le14 _ _))
        have a3 : (N - T s * ((Q.coeff m).totalDegree + 1)) * V.Δ.totalDegree ≤ N * s :=
          Nat.mul_le_mul (Nat.sub_le _ _) hDeltaDegLe
        have hDegSumLe : (c' m i).totalDegree ≤ C s * (p * (c + 1)) :=
          (hDegLe7 m i).trans (Nat.mul_le_mul_left _ (hQp m))
        have hDegLe51 : N * s + C s * (p * (c + 1)) = p * ((c + 1) * (s * T s + C s)) := by
          rw [hN]; ring
        omega
      have hm' : ((m.degree : ℕ) : ℝ) ≤ k := by exact_mod_cast (hQ m hMemSupport).2.1
      have hq : (((Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i).totalDegree : ℕ) :
          ℝ) / p ≤ ((c + 1) * (s * T s + C s) : ℕ) := by
        rw [div_le_iff₀ hp0]
        have : (((Δ' ^ (N - T s * ((Q.coeff m).totalDegree + 1)) * c' m i).totalDegree : ℕ) :
            ℝ) ≤ (p : ℝ) * (((c + 1) * (s * T s + C s) : ℕ) : ℝ) := by exact_mod_cast hTermDeg
        linarith
      simp only [wittMultiplierWeightBound, ← hc]
      push_cast at hq ⊢
      have : (0 : ℝ) ≤ s := by positivity
      linarith
    · simp only [hj, ite_false]
      have h1 : V.frobeniusDelta p ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 V.Δ.totalDegree := by
        rw [frobeniusDelta_eq_pow]
        refine mem_weight_at_most_mono9 (pow_mem_weight_le (baseEmbedding_mem_weight p _ Δ') p) ?_
        have : ((Δ'.totalDegree : ℕ) : ℝ) ≤ V.Δ.totalDegree := by
          exact_mod_cast total_degree_map_le14 _ _
        rw [mul_div_assoc']
        rw [div_le_iff₀ hp0]
        nlinarith
      refine mem_weight_at_most_mono9 (mul_mem_weightAtMost (pow_mem_weight_le h1 (T s * (c + 1))) (hB i)) ?_
      have hDegBound : T s * (c + 1) * V.Δ.totalDegree + reductionMultiplierDegreeBound s k ≤
          wittMultiplierWeightBound T C s k := by
        have a := Nat.mul_le_mul_left (T s * (c + 1)) hDeltaDegLe
        simp only [wittMultiplierWeightBound, ← hc]
        nlinarith
      have hr : (((T s * (c + 1) * V.Δ.totalDegree + reductionMultiplierDegreeBound s k : ℕ)) : ℝ) ≤
          (wittMultiplierWeightBound T C s k : ℝ) := by exact_mod_cast hDegBound
      push_cast at hr ⊢
      linarith
  · simp only [Fin.sum_univ_two, ite_true, one_ne_zero, ite_false, Fin.val_zero, Fin.val_one,
      Finset.sum_add_distrib]
    rw [show wittDeltaExponentBound T s k = T s * (c + 1) + k by
      simp only [wittDeltaExponentBound, ← hc]; ring]
    rw [pow_add, mul_assoc, hEliminate, mul_add, twoLevelEval_eq_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_assoc, key m, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      ring

end ArithmeticCore.AbelianHeights2
