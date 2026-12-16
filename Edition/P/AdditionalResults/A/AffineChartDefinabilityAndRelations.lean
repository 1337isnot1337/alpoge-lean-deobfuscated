/- Reading edition
Shows affine charts of the vanishing locus are definable with bounded complexity and
assembles relation, torsion, and coordinate inputs into a product equation bound.
-/

import P.AdditionalResults.D.DynamicalHeightDescentFramework
import P.AdditionalResults.H.HypersurfaceModelStatementsGeneric
import P.AdditionalResults.H.HomogenizationAndHypersurfaceRelations
import P.AdditionalResults.A.AlgebraicHeightsOfDefinableSolutions
import P.AdditionalResults.C.ClosureOfBoundedPolynomialFamilies
import P.AdditionalResults.B.BoundedPolynomialRelationsAndQuotients
set_option autoImplicit false

namespace ValuationHeights3.HomogeneousIdealRelations
end ValuationHeights3.HomogeneousIdealRelations
namespace DynamicalHeightDescent.HomogeneousIdealRelations
open ValuationHeights3 ValuationHeights3.HomogeneousIdealRelations
variable [HeightEliminationData]
open MvPolynomial BoundContext ArithmeticBackground SupplementaryConsequences ArithmeticCore.V.Vojta ArithmeticCore.HeightGrowth DynamicalHeightDescent.M Sum
open DerivationHeights (FinSuccPolynomial)
open SupplementaryConsequences.C (polynomialFromCoefficients)
open SupplementaryConsequences.B.Z (aeval_mem_of_total_degree_le bounded_mono183 bounded_X7 b1 bounded_sub6 bounded_rename23)
open Fintype (card)
attribute [local irreducible] SupplementaryConsequences.slotDegree
variable {M κ δ k G : ℕ} {D : depth4 M κ δ}
theorem aeval_dehomogenize_of_first_one {K B : Type} [Field K] [CommRing B] [Algebra K B] (z : Fin (κ + 2) → B) (h : z 0 = 1) (P : FinSuccPolynomial (κ + 1) K) :
    aeval (fun i : Fin (κ + 1) => z i.succ) (dehomogenize11 P) = aeval z P := by
  rw [dehomogenize11, aeval_bind₁]
  exact congrArg (aeval · P) (funext (Fin.cases (by simp [h]) fun i => by simp))
theorem rankStructure (fr : DynamicalHeightDescent.M.AnalyticFrameCoordinates) (o : D.withinBounds k G) {τ : Type} [Fintype τ] (i : Fin (M + 1)) (f : τ → Fin (M + 1)) : ∃ (ι : Type) (_ : Fintype ι)
    (Y : ι → MvPolynomial ((Qbar ⊕ τ) ⊕ Fin (M + 2)) ℤ), (∀ l, Bounded2 ((k + 2) ^ (M + 3)) (Y l)) ∧
      ∀ (Ω : Type) [Field Ω] [Algebra Qbar Ω] (a : τ → Ω), HasCommonZeroAt Y (Sum.elim (algebraMap Qbar Ω) a) ↔
        ∃ z : Fin (M + 1) → Ω, (∀ P ∈ D.I, aeval z P = 0) ∧ z i = 1 ∧ z ∘ f = a := by
  obtain ⟨s, s1, s2⟩ := cut2 (I := D.I) (S := {P | P ∈ D.I ∧ P.totalDegree ≤ k}) fun x h => o.cut x fun P a b => h P ⟨a, b⟩
  choose u hu using fun P : s => (fr Qbar M k).2.2.1 P (s1 P.2).2
  choose R r1 r2 using fun P : s => SupplementaryConsequences.C.Construction16.bracket2.place_polynomialFromCoefficients (γ := Qbar ⊕ τ) (inl ∘ u P)
  have t : 2 ≤ (k + 2) ^ (M + 3) := le_add_self.trans (Nat.le_self_pow (by omega) _)
  refine ⟨s ⊕ Option (Option τ), inferInstance, Sum.elim (fun P => rename Sum.swap (R P)) fun o => o.elim (X (inr 0) - 1) fun o =>
    o.elim (X (inr i.succ) - 1) fun t => X (inr (f t).succ) - X (inl (inr t)), ?_, fun Ω _ _ a => ?_⟩
  · rintro (P | _ | _ | j)
    exacts [bounded_rename23 (r1 P) _, bounded_mono183 (bounded_sub6 (bounded_X7 _) b1) t, bounded_mono183 (bounded_sub6 (bounded_X7 _) b1) t, bounded_mono183 (bounded_sub6 (bounded_X7 _) (bounded_X7 _)) t]
  have e : ∀ (z : Fin (M + 2) → Ω) (P : s), z 0 = 1 → aeval (Sum.elim (Sum.elim (algebraMap Qbar Ω) a) z) (rename Sum.swap (R P)) =
      aeval (fun i : Fin (M + 1) => z i.succ) P.1 := fun z P h => by
    have := congrArg (eval z) ((((fr Qbar (M + 1) k).1 (u P)).2 Ω (algebraMap Qbar Ω)).trans (r2 P Ω (Sum.elim (algebraMap Qbar Ω) a)))
    rw [eval_map, ← aeval_def, aeval_mem_of_total_degree_le] at this
    rw [← hu P, aeval_dehomogenize_of_first_one z h, this, aeval_rename]
    exact congrArg (aeval · _) (funext (Sum.forall.2 ⟨fun _ => by simp, fun _ => by simp⟩))
  constructor
  · rintro ⟨z, h⟩
    have h0 : z 0 = 1 := by simpa [sub_eq_zero] using h (inr none)
    exact ⟨fun i => z i.succ, s2 Ω _ fun P m => (e z ⟨P, m⟩ h0).symm.trans (h (inl ⟨P, m⟩)),
      by simpa [sub_eq_zero] using h (inr (some none)), funext fun t => by simpa [sub_eq_zero] using h (inr (some (some t)))⟩
  · rintro ⟨z, h, h1, rfl⟩
    refine ⟨Fin.cons 1 z, ?_⟩
    rintro (P | _ | _ | j)
    · exact (e _ P rfl).trans (h _ (s1 P.2).1)
    all_goals simp [h1]

theorem fourPermutations (fr : DynamicalHeightDescent.M.AnalyticFrameCoordinates) : ExistsNormalizedGenericPoint := fun M κ δ D k G o => by
  obtain ⟨L, _, _, _, ξ, hξ⟩ := BoundContext.D.trivialAbelianVariety D.prime
  have m : ∀ P, aeval ξ P = 0 ↔ P ∈ D.I := fun P => hξ ▸ Iff.rfl
  obtain ⟨e, he⟩ := (x_transcendence_basis_of_generators (B := L) D.prime D.hom D.dim).1
  have x0 : ξ (e 0) ≠ 0 := fun z => X_ne_zero 0 (he _ ((m _).1 (by rw [rename_X, aeval_X, z])))
  obtain ⟨x, x1, hx⟩ : ∃ x : Fin (M + 1) → L, x (e 0) = 1 ∧ ∀ P m, P.IsHomogeneous m → (aeval x P = 0 ↔ P ∈ D.I) :=
    ⟨(ξ (e 0))⁻¹ • ξ, inv_mul_cancel₀ x0, fun P n h => by rw [aeval_smul_of_isHomogeneous h, mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero x0)), m]⟩
  have l := o.le
  have t := D.two
  have c := Fintype.card_le_of_embedding e
  rw [Fintype.card_fin, Fintype.card_fin] at c
  have a : ∀ {b}, b ≤ k + 3 → Le 0 (T 0 k) b := fun h => .pairSub (h.trans ((Nat.add_le_add_left (by norm_num) k).trans (exponent_le_slotDegree 0 _)))
  refine ⟨L, inferInstance, inferInstance, x, e, hx, he, x1, algebraicIndependent_iff.2 fun P h => ?_, ?_, fun i => ?_⟩
  · obtain ⟨Q, quotOfSize_one, hDvd28⟩ := exists_homogenization12 (rename Fin.succ P) 0
    have := hDvd28 _ (Fin.cons 1 X : Fin (κ + 1) → MvPolynomial (Fin κ) Qbar) rfl
    rw [he Q ((hx _ _ quotOfSize_one.rename_isHomogeneous).1 (by rw [aeval_rename, hDvd28 L _ x1, aeval_rename]; exact h)), map_zero, aeval_rename] at this
    exact (aeval_X_left_apply P).symm.trans this.symm
  · rw [Fintype.card_fin, Fintype.card_fin]
    exact boostedConfig 1 0 ((a (by omega)).add (a (by omega)))
  obtain ⟨ι, _, Y, hYSpec, y2⟩ := rankStructure fr o (e 0) fun t : Option (Fin κ) => t.elim i fun j => e j.succ
  obtain ⟨Ω, _, _, _, b, hb⟩ := BoundContext.D.trivialAbelianVariety (ι := Option (Fin κ)) (k := Qbar) Ideal.isPrime_bot
  have ib : AlgebraicIndependent Qbar b := algebraicIndependent_iff.2 fun P h => hb.le h
  have := SupplementaryConsequences.C.charZero_of_algebra2 Ω
  have := SupplementaryConsequences.C.charZero_of_algebra2 L
  obtain ⟨μ, R, r1, r2, hSpanR, hEvalFour⟩ := SupplementaryConsequences.exists_basis_rank_le_card_sq _ _ ι Ω _ _ Y (Sum.elim (algebraMap Qbar Ω) b) ((Fintype.card_fin _).trans_le
    ((show M + 2 ≤ k + 2 by omega).trans (Nat.le_self_pow (n := M + 3) (by omega) _))) hYSpec
  have v : ∀ (F : Type) [Field F] [Algebra Qbar F] (w : Option (Fin κ) → F) (r : MvPolynomial (Qbar ⊕ Option (Fin κ)) ℤ),
      aeval w (aeval (Sum.elim C X) r : MvPolynomial (Option (Fin κ)) Qbar) = aeval (Sum.elim (algebraMap Qbar F) w) r := fun F _ _ w r =>
    (aeval_mem_of_total_degree_le (aeval w : MvPolynomial (Option (Fin κ)) Qbar →ₐ[Qbar] F).toRingHom _ r).trans
      (congrArg (aeval · r) (funext (Sum.forall.2 ⟨fun _ => by simp, fun _ => by simp⟩)))
  have dg := totalDegree_aeval_linear_le6 (R := ℤ) (K := Qbar) (τ := Option (Fin κ)) (f := Sum.elim C X) (fun r => by
    rw [eq_intCast, ← map_intCast (C : Qbar →+* MvPolynomial (Option (Fin κ)) Qbar), totalDegree_C]) (Sum.forall.2 ⟨fun _ => by simp, fun _ => by simp⟩) μ
  refine ⟨aeval (Sum.elim C X) μ, fun z => r2 (by rw [← v, z, map_zero]), dg.trans
      ((r1.1.trans (Nat.sub_le _ _)).trans (boostedConfig 7 0 (SupplementaryConsequences.C.le_certificateBound_step (((a (by omega)).pow (a (by omega))).add (.of_nat2 (by norm_num)))))),
    by_contra fun n => ?_⟩
  obtain ⟨z, hTraceBounds, hTopGram, hRatioBound⟩ := (y2 Ω b).1 ((hEvalFour L _ (fun z => n ((v L _ μ).trans z)) fun r q => by
    rw [← v, ib.eq_zero_of_aeval_eq_zero _ ((v Ω b r).trans (hSpanR r q).2), map_zero]).1 ((y2 L _).2 ⟨x, fun P h => by
      rw [← sum_homogeneousComponent P, map_sum]
      exact Finset.sum_eq_zero fun d _ => (hx _ _ (homogeneousComponent_isHomogeneous d P)).2 (D.hom P h d), x1,
        funext fun t => by cases t <;> rfl⟩))
  exact (x_transcendence_basis_of_generators D.prime D.hom D.dim).2 (fun t => t.elim (e 0) fun t => t.elim i fun j => e j.succ) z hTraceBounds hTopGram (hRatioBound ▸ ib)

theorem rel (al : ValuationHeights3.AlgebraicDependenceBound4) {L σ : Type} [Field L] [Algebra Qbar L] [Fintype σ] {x : σ → L} {y : Fin κ → L} {g : ℕ} (h : ModPReduction Qbar g y x) :
    ∃ P : MvPolynomial (Option (σ ⊕ Fin κ)) Qbar, P ≠ 0 ∧ P.totalDegree ≤ T 8 (3 * g + 2) ∧
      aeval (fun o : Option (σ ⊕ Fin κ) => o.elim (∑ j, X j * C (x j)) (Sum.elim X (C ∘ y)) : _ → MvPolynomial σ L) P = 0 := by
  obtain ⟨F, _, _, φ, j⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra Qbar F) (φ : MvPolynomial σ L →ₐ[Qbar] F), Function.Injective φ :=
    ⟨FractionRing (MvPolynomial σ L), inferInstance, inferInstance, IsScalarTower.toAlgHom _ _ _, IsFractionRing.injective _ _⟩
  have c := h.2.1
  obtain ⟨P, p1, p2, dyadic_theta_dependence_of_components⟩ := (al Qbar F (σ ⊕ Fin κ) (σ ⊕ σ) (3 * g + 2) (φ ∘ Sum.elim X (C ∘ y)) (φ ∘ Sum.elim X (C ∘ x))
    ⟨(h.1.sumElim_comp (algebraicIndependent_X σ L)).map' j, by rw [Fintype.card_sum, Fintype.card_sum]; omega, by
      rintro (t | t)
      · exact ⟨X none - X (some (inl t)), X_injective.ne (Option.some_ne_none _).symm ∘ sub_eq_zero.1, (totalDegree_sub _ _).trans (by simp), by simp⟩
      · obtain ⟨Q, quotOfSize_one, hDvd28, hQEval⟩ := h.2.2 t
        refine ⟨rename (Option.map inr) Q, (map_ne_zero_iff _ (rename_injective _ (Option.map_injective inr_injective))).2 quotOfSize_one,
          (totalDegree_rename_le _ _).trans (by omega), ?_⟩
        have := congrArg (φ.comp (IsScalarTower.toAlgHom Qbar L _)) hQEval
        rw [← AlgHom.comp_apply, comp_aeval, map_zero] at this
        rw [aeval_rename, ← this]
        exact congrArg (aeval · Q) (funext fun o => by cases o <;> rfl)⟩).1
    (Polynomial.X - Polynomial.C (∑ t, X (inl t) * X (inr t))) (φ (∑ j, X j * C (x j))) (by rw [Polynomial.natDegree_X_sub_C]; omega)
    (fun i => by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;> split_ifs
      any_goals simp
      exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => (totalDegree_mul _ _).trans (by simp)))
    ((Polynomial.monic_X_sub_C _).map _).ne_zero (by rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]; simp)
  refine ⟨P, p1, p2, j ?_⟩
  rw [← AlgHom.comp_apply, comp_aeval, map_zero, ← dyadic_theta_dependence_of_components]
  exact congrArg (aeval · P) (funext fun o => by cases o <;> rfl)

theorem exists_bounded_hypersurface_presentation (gp : ExistsNormalizedGenericPoint) (al : ValuationHeights3.AlgebraicDependenceBound4) (fr2 : DynamicalHeightDescent.M.IrreducibleRelationDividesVanishing) (fr : DynamicalHeightDescent.M.AnalyticFrameCoordinates) : ExistsBoundedHypersurfacePresentation := fun M κ δ D k G o => by
  obtain ⟨L, _, _, x, e, hx, he, x1, hExtra⟩ := gp M κ δ D k G o
  obtain ⟨P, p1, p2, dyadic_theta_dependence_of_components⟩ := rel al hExtra
  replace p2 : P.totalDegree ≤ T 20 k := p2.trans (T_comp_le (boostedConfig 2 9 (((Le.of_nat2 (by norm_num)).mul (.pairSub le_rfl)).add (.of_nat2 (by norm_num))) le_rfl))
  refine ⟨_, le_rfl, e, ?_⟩
  generalize T 20 k = d at p2
  obtain ⟨n, χ, A, c, w, ⟨hwZero, hwSucc⟩, n1, c1, c2, hFiniteBranch, c0, hA⟩ := exists_scaled_representation x hExtra.1 p1 p2 rfl (fun _ => rfl) (fun _ => rfl) dyadic_theta_dependence_of_components
  have hAlgIndepTail : AlgebraicIndependent Qbar fun j : Fin κ => w j.succ := (funext hwSucc).symm ▸ hExtra.1
  obtain ⟨u, rfl⟩ := (fr Qbar κ d).2.2.1 χ c2
  choose a ha using fun i => (fr Qbar κ d).2.2.1 (A i) (hA i).1
  obtain ⟨α, a1, a2⟩ := exists_support_ne_zero (v := w) (Fin.succ_injective κ) hAlgIndepTail (s := 0) (fun t h => Fin.exists_succ_eq.2 h) c1.ne_zero hFiniteBranch
  obtain ⟨μ, m1, hMuSpec⟩ := ((fr Qbar κ d).2.2.2 u).2.2 α a1
  have v : ∀ R, aeval x (blockProjectionMatrix e (fun i => (n i : Qbar)) R) = aeval w (dehomogenize11 R) := fun R => by
    rw [blockProjectionMatrix, dehomogenize11, aeval_bind₁, aeval_bind₁]
    exact congrArg (aeval · R) (funext (Fin.cases (by simp [x1]) (Fin.cases (by simp [hwZero]) fun j => by simp [hwSucc])))
  have s : (∑ i, C (n i : Qbar) * X i : FinSuccPolynomial M Qbar).IsHomogeneous 1 := .sum _ _ _ fun i _ => (isHomogeneous_X _ i).C_mul _
  have h : ∀ {R : FinSuccPolynomial (κ + 1) Qbar} {m}, R.IsHomogeneous m → (blockProjectionMatrix e (fun i => (n i : Qbar)) R).IsHomogeneous (1 * m) := fun r =>
    r.aeval _ (Fin.cases (isHomogeneous_X _ (e 0)) (Fin.cases s fun j => isHomogeneous_X _ (e j.succ)))
  have f := fun i => h ((fr Qbar (κ + 1) d).1 (a i)).1
  refine ⟨n, u, a, μ, n1, ⟨he, c1, fun R m r => ?_, fun i => (hx _ _ (((f i).mul (isHomogeneous_X _ _)).sub ((f _).mul (isHomogeneous_X _ _)))).1 ?_,
    fun z => c0 ?_⟩, m1, (hMuSpec 0).symm.trans_ne a2, ?_⟩
  · rw [← hx _ _ (h r), v]
    exact ⟨fr2 Qbar L κ _ w c1 hAlgIndepTail hFiniteBranch _, fun ⟨q, b⟩ => by rw [b, map_mul, hFiniteBranch, zero_mul]⟩
  · rw [map_sub, map_mul, map_mul, v, v, ha, ha, (hA _).2, (hA _).2, aeval_X, aeval_X]; ring
  · rwa [← hx _ _ (f _), v, ha, (hA _).2, x1, one_mul] at z
  · rw [← ((fr Qbar κ d).2.2.2 u).2.1 μ m1, show Finsupp.equivFunOnFinite.symm _ = α from Finsupp.ext fun i => (hMuSpec i).symm]
    exact mem_support_iff.1 a1
end DynamicalHeightDescent.HomogeneousIdealRelations
