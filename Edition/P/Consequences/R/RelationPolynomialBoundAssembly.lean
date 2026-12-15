/- Reading edition
Combines a growth comparison and auxiliary hypotheses on two indexed families to establish
the required relation polynomial bounds.
-/

module
public import P.Consequences.F.FinitePolynomialTestsForSpecialization
public import P.Consequences.K.KroneckerSubstitutionAndMonicFactorBounds
public import P.Consequences.U.UniversalRelationPolynomialBounds
public import P.Consequences.A.AlgebraicIndependenceAndConstantSize
public import P.Consequences.I.IteratedLiftAuxiliaryBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.V.Vojta RelationPolynomialBounds

theorem relation_polynomial_bounds2 : RelationPolynomialBounds := by
  intro G G' torusMulJ hT hN _ g ι τ E Ω _ _ _ _ _ _ _ _ v w hcard hv hw
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have hTProp : Size2.BoxEstimates G := hT.1
  obtain ⟨-, hResult, -, -, -, hTAux, -, -, -, -, hInt, -⟩ := hT.1
  have hG : Good G := torusMulJ.1
  obtain ⟨hScaledLe, hTagCapacity, hIndexCardLe, hCostLeSize, hSizeLe2, hFirstBound, hSecondBound, hBBound, nineBlock, hPowLeIterate, kernelProd, hAdGradeZero, topRightBlock⟩ := bounds2 torusMulJ g
  have hGMono : ∀ {a b : ℕ}, a ≤ b → G a ≤ G b := fun h => hG.1 h
  have mono : ∀ {a b : ℕ} {x : Ω}, a ≤ b → AlgOfSize2 a v x → AlgOfSize2 b v x :=
    fun hab h => BoundedTranslatesFromSpecialisation.exceptional_mono h hab
  have hι : Fintype.card ι ≤ g := by omega
  have hτ : Fintype.card τ ≤ g := by omega
  have hvIndep : AlgebraicIndependent ℚ v := (algebraicIndependent_iff_rat v).1 hv
  let B : IndependentParameterField := { K := Ω, τ := τ, y := v, indep := hvIndep }
  let c : Empty → Ω := Empty.elim
  have hcGraded : ∀ m, g ≤ m → B.StructuralData m c := fun m hm => ⟨by simp only [B]; omega, by simp, fun l => l.elim⟩
  have hwGraded : ∀ m, g ≤ m → B.StructuralData m w := fun m hm => ⟨by simp only [B]; omega, by omega, fun l => mono hm (hw l)⟩
  obtain ⟨r, hrLe, hrBound7, hEllBound5, hEllSpec6⟩ := hN B g Empty ι c w (hcGraded g le_rfl) (hwGraded g le_rfl)
  set y : Fin r → Ω := fun k => ∑ i, (hrLe k i : Ω) * w i
  have hr : r ≤ G g := by simpa using hrBound7.2.1
  have hyIndepQ : AlgebraicIndependent ℚ y := independent_rat_of_gen_empty hEllBound5
  have hyIndepE : AlgebraicIndependent E y := (algebraicIndependent_iff_rat y).2 hyIndepQ
  obtain ⟨ρ, hρ⟩ := exists_gen_empty_embedding E Ω
  have hyDecomp : ∀ k, ∃ a : ι → Ω, (∀ j, a j ∈ gen c ∧ AlgOfSize2 (G (G g)) v (a j)) ∧ y k = ∑ j, a j * w j := by
    intro k
    refine hTAux B (G g) Empty ι c w (y k) (hcGraded _ hScaledLe) (hwGraded _ hScaledLe) (hrBound7.2.2 k) ?_
    have e : y k = ∑ i, ((hrLe k i : gen c)) • w i := by
      simp [y, Algebra.smul_def]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  choose a ha hya using hyDecomp
  let ℓ : Fin r → ι → E := fun k j => ρ ⟨a k j, (ha k j).1⟩
  have hℓ : ∀ k, y k = ∑ i, algebraMap E Ω (ℓ k i) * w i := fun k => by
    rw [hya k]
    simp [ℓ, hρ]
  have hEllAlg : ∀ k i, AlgOfSize2 (G (G g)) v (algebraMap E Ω (ℓ k i)) := fun k i => by
    simpa [ℓ, hρ] using (ha k i).2
  have hAevalMap3 : ∀ p : MvPolynomial (Fin r) (gen c), aeval (R := E) y (MvPolynomial.map ρ p) = aeval y p := by
    intro p
    rw [aeval_def, aeval_def, eval₂_map]
    congr 1
    exact RingHom.ext hρ
  have hPolyEval : ∀ (W : Polynomial (MvPolynomial (Fin r) (gen c))) (x : Ω),
      (W.map (MvPolynomial.map ρ)).eval₂ (aeval (R := E) y).toRingHom x = W.eval₂ (aeval y).toRingHom x := by
    intro W x
    rw [Polynomial.eval₂_map]
    congr 1
    exact RingHom.ext hAevalMap3
  have hGLeGG : G g ≤ G (G g) := hGMono hScaledLe
  have hyGraded : B.StructuralData (G (G g)) y := ⟨by simp only [B]; omega, by simp; omega,
    fun k => mono (hGMono hScaledLe) (hrBound7.2.2 k)⟩
  have hint : ∀ i, ∃ W : Polynomial (MvPolynomial (Fin r) E), W.Monic ∧ W.natDegree ≤ tripleGrowth G g ∧
      W.eval₂ (aeval y).toRingHom (w i) = 0 := by
    intro i
    obtain ⟨W, hWAux, hDense, -, hWRest⟩ := hInt B (G (G g)) Empty (Fin r) c y (w i) (hcGraded _ (hScaledLe.trans (hGMono hScaledLe)))
      hyGraded (mono (hScaledLe.trans (hGMono hScaledLe)) (hw i)) (hEllSpec6 i)
    exact ⟨W.map (MvPolynomial.map ρ), hWAux.map _, Polynomial.natDegree_map_le.trans hDense,
      (hPolyEval W (w i)).trans hWRest⟩
  let u : (ι → ℕ) → Ω := fun t => ∑ i, (t i : Ω) * w i
  have huIntegralAdjoin : ∀ t, IsIntegral (Algebra.adjoin (gen c) (Set.range y)) (u t) := fun t =>
    IsIntegral.sum _ fun i _ => by rw [← nsmul_eq_mul]; exact (hEllSpec6 i).nsmul _
  let : Algebra (MvPolynomial (Fin r) E) Ω := (aeval (R := E) y).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin r) E) Ω) :=
    algebraicIndependent_iff_injective_aeval.1 hyIndepE
  have : Module.IsTorsionFree (MvPolynomial (Fin r) E) Ω := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have huIntegralPoly : ∀ t, IsIntegral (MvPolynomial (Fin r) E) (u t) := by
    intro t
    obtain ⟨p, hm, hp⟩ := huIntegralAdjoin t
    refine ⟨(p.map hEllBound5.aevalEquiv.symm.toRingHom).map (MvPolynomial.map ρ), (hm.map _).map _, ?_⟩
    rw [show algebraMap (MvPolynomial (Fin r) E) Ω = (aeval (R := E) y).toRingHom from rfl, hPolyEval,
      Polynomial.eval₂_map]
    convert hp
    ext s
    exact congrArg Subtype.val (hEllBound5.aevalEquiv.apply_symm_apply s)
  let P : (ι → ℕ) → Polynomial (MvPolynomial (Fin r) E) := fun t => minpoly (MvPolynomial (Fin r) E) (u t)
  have hP : ∀ t, (P t).Monic ∧ (P t).eval₂ (aeval y).toRingHom (∑ i, (t i : Ω) * w i) = 0 ∧
      ∀ Q : Polynomial (MvPolynomial (Fin r) E), Q.eval₂ (aeval y).toRingHom (∑ i, (t i : Ω) * w i) = 0 →
        P t ∣ Q := fun t =>
    ⟨minpoly.monic (huIntegralPoly t), by
      have := minpoly.aeval (MvPolynomial (Fin r) E) (u t)
      rw [Polynomial.aeval_def] at this
      exact this,
      fun Q hQ => minpoly.isIntegrallyClosed_dvd (huIntegralPoly t) (by rw [Polynomial.aeval_def]; exact hQ)⟩
  have hDegBound : ∀ t : ι → ℕ, (∀ i, t i ≤ auxiliarySizeBound G g) → (linearFormSubstitution ℓ (P t) t).totalDegree ≤ 2 * combinedStageBound G g ∧
      ∀ β, Exceptional2 (finalRelationBound G g) fun _ : Unit => (linearFormSubstitution ℓ (P t) t).coeff β := by
    intro t ht
    have hSizeLe : auxiliarySizeBound G g + 1 + Fintype.card ι ≤ auxiliarySizeBound G g * g + tripleGrowth G g := by
      have h1 : g < G g := by have := hG.2 g; nlinarith [Nat.lt_pow_self (show 1 < g + 2 by omega) (n := g + 2)]
      rcases Nat.eq_zero_or_pos g with h0 | h0
      · subst h0
        have : auxiliarySizeBound G 0 = 1 := by simp [auxiliarySizeBound]
        have h2 : G 0 < G (G 0) := by have := hG.2 (G 0); nlinarith [Nat.lt_pow_self (show 1 < G 0 + 2 by omega) (n := G 0 + 2)]
        omega
      · have : auxiliarySizeBound G g ≤ auxiliarySizeBound G g * g := Nat.le_mul_of_pos_right _ h0
        omega
    have hb : Bounded2 (auxiliarySizeBound G g + 1 + Fintype.card ι) (∑ i, C (t i : ℤ) * X i : MvPolynomial ι ℤ) := by
      have := AlgebraicRootSizeReduction.bounded_sum5 (g := auxiliarySizeBound G g + 1) Finset.univ (fun i => (C (t i : ℤ) * X i : MvPolynomial ι ℤ))
        fun i _ => AlgebraicRootSizeReduction.bounded_mul46 (BoundedSpecialisation.bounded_C _ (by
          simpa using (ht i).trans (Nat.lt_two_pow_self).le)) (BoundedSpecialisation.bounded_X i)
      simpa using this
    have hq : QuotOfSize2 (auxiliarySizeBound G g * g + tripleGrowth G g) w (u t) :=
      ⟨_, 1, BoundedSpecialisation.bounded_mono91 hSizeLe hb, BoundedSpecialisation.bounded_C 1 (by simpa using Nat.one_le_two_pow), by simp, by simp [u]⟩
    have hu : AlgOfSize2 (relationSizeBound G g) v (u t) := (hResult B _ ι).1 w (u t) (fun l => mono hCostLeSize (hw l)) hq
    have hyGradedBound : B.StructuralData (relationSizeBound G g) y := ⟨by simp only [B]; omega, by simp; omega,
      fun k => mono (by omega) (hrBound7.2.2 k)⟩
    obtain ⟨Q, hQNe, hQDeg, hQEval, hQBound⟩ := hInt B (relationSizeBound G g) Empty (Fin r) c y (u t) (hcGraded _ (by omega)) hyGradedBound hu
      (huIntegralAdjoin t)
    obtain ⟨hPIsHomog, hPc, hPs⟩ := monic_factor_degree_and_coeff_size hTProp hG B (σ := Fin r) (m := nextStageBound G g) (P := P t)
      (Q := Q.map (MvPolynomial.map ρ)) (hP t).1 (hQNe.map _) ((hP t).2.2 _ (by rw [hPolyEval]; exact hQBound))
      (by simp only [B]; omega) (by simp; omega) (Polynomial.natDegree_map_le.trans hQDeg)
      (fun k => by rw [Polynomial.coeff_map]; exact (BoundedTranslatesFromSpecialisation.total_degree_map_le5 _ _).trans (hQEval k).1)
      (fun k α => by rw [Polynomial.coeff_map, MvPolynomial.coeff_map, hρ]; exact (hQEval k).2 α)
    obtain ⟨hDegLe, hPEval⟩ := relation_degree_and_coeff_size hResult B ℓ (P t) t (m := combinedStageBound G g) (by omega) (by omega)
      (fun i => (ht i).trans hBBound) (by omega) (fun k => (hPc k).trans nineBlock) (fun k i => mono hPowLeIterate (hEllAlg k i)) hPs
    exact ⟨hDegLe, fun β => exceptional_of_alg_of_size_constant hv (hPEval β)⟩
  have hD1 : 1 ≤ tripleGrowth G g := hIndexCardLe
  have hPowCardLe2 : tripleGrowth G g ^ Fintype.card ι ≤ auxiliarySizeBound G g := Nat.pow_le_pow_right hD1 hι
  let box : Finset (ι → ℕ) := Fintype.piFinset fun _ => Finset.range (tripleGrowth G g ^ Fintype.card ι + 1)
  have hBoxBound : ∀ t ∈ box, ∀ i, t i ≤ auxiliarySizeBound G g := fun t ht i =>
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 ht i))).trans hPowCardLe2
  let d := 2 * combinedStageBound G g
  let exists_homogeneous_monomial_basis : Finset (ι → ℕ) := Fintype.piFinset fun _ => Finset.range (d + 1)
  let V : Finset E := insert 0 (box.biUnion fun t =>
    exists_homogeneous_monomial_basis.image fun e => (linearFormSubstitution ℓ (P t) t).coeff (Finsupp.equivFunOnFinite.symm e))
  let s : Finset (MvPolynomial ι E) := box.image fun t => linearFormSubstitution ℓ (P t) t
  have hGPos : 1 ≤ G' g := by omega
  have hBoxCardLe : box.card ≤ (auxiliarySizeBound G g + 1) ^ g := by
    simp only [box, Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hι)
  have hMonomialCardLe : exists_homogeneous_monomial_basis.card ≤ (2 * combinedStageBound G g + 1) ^ g := by
    simp only [exists_homogeneous_monomial_basis, d, Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ]
    exact Nat.pow_le_pow_right (by omega) hι
  have hPowPos : 1 ≤ (2 * combinedStageBound G g + 1) ^ g := Nat.one_le_pow _ _ (by omega)
  refine ⟨V, s, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · refine (Finset.card_insert_le _ _).trans ?_
    refine le_trans (Nat.add_le_add_right (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ =>
      Finset.card_image_le)) 1) ?_
    rw [Finset.sum_const, smul_eq_mul]
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul hBoxCardLe hMonomialCardLe) 1) topRightBlock
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact BoundedTranslatesFromSpecialisation.exceptional_mono ⟨X (), X_ne_zero _, BoundedSpecialisation.bounded_X (), by simp⟩ hGPos
    · obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hx
      exact BoundedTranslatesFromSpecialisation.exceptional_mono ((hDegBound t (hBoxBound t ht)).2 _) kernelProd
  · exact Finset.card_image_le.trans (hBoxCardLe.trans (le_trans (Nat.le_mul_of_pos_right _ hPowPos) (by omega)))
  · intro q hq
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    refine ⟨(hDegBound t (hBoxBound t ht)).1.trans hAdGradeZero, fun α => ?_⟩
    by_cases hα : α ∈ (linearFormSubstitution ℓ (P t) t).support
    · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image.2 ⟨α, ?_, by simp⟩⟩)
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
      exact (Finsupp.le_degree i α).trans ((le_totalDegree hα).trans (hDegBound t (hBoxBound t ht)).1)
    · rw [notMem_support_iff.1 hα]
      exact Finset.mem_insert_self _ _
  · intro L _ _ x
    constructor
    · intro hx
      refine specializes_of_bounded_relation_tests hℓ hint P hP fun t ht => hx _ (Finset.mem_image_of_mem _ ?_)
      exact Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le (ht i))
    · intro pt q hq
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
      refine pt _ ?_
      rw [aeval_linear_form_substitution]
      have e : (fun k => ∑ i, algebraMap E Ω (ℓ k i) * w i) = y := funext fun k => (hℓ k).symm
      rw [e]
      exact (hP t).2.1

end ArithmeticResults.LogCotangent2
