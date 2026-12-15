/- Reading edition
Combines univariate evaluation and derivative identities with growth estimates and the
simple root hypothesis to obtain the lifted base value criterion.
-/

import P.GeometricBounds.C.ConeHeightDescentRequirements
import P.GeometricBounds.S.SpecializedFrameHeightsAndDiscriminants
import P.Vojta.B.BoundedIntegerPolynomialClosure

noncomputable section

namespace ArithmeticCore.MilnorWood2.Cone
open MvPolynomial ArithmeticCore.V.Vojta CombinedExplicitBoundsForm

private theorem aeval_eq_eval_option_equiv_left5 {σ S : Type} [CommRing S] (t : σ → S) (x : S)
    (R : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim x t) R = (optionEquivLeft ℤ σ R).eval₂ (aeval t).toRingHom x := by
  have h : (aeval (fun o : Option σ => o.elim x t)).toRingHom =
      (Polynomial.eval₂RingHom (aeval t).toRingHom x).comp
        (optionEquivLeft ℤ σ).toAlgHom.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · rintro (_ | i) <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  simpa using RingHom.congr_fun h R

private theorem optionEquivLeft_pderiv_none2 {σ : Type} (R : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none R) = Polynomial.derivative (optionEquivLeft ℤ σ R) := by
  induction R using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rcases i with _ | i <;>
      simp [Derivation.leibniz, hp, optionEquivLeft_X_none, optionEquivLeft_X_some,
        Polynomial.derivative_mul] <;> ring

private theorem add_two_le_apply7 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)

private theorem monotone_iterate2 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : Monotone fun k => G^[k] b :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']
    have := add_two_le_apply7 hG (G^[k] b)
    omega

private theorem twice_two_mul_add_one_le_self_pow (a : ℕ) : 2 * (2 * a + 1) ≤ (a + 2) ^ (a + 2) :=
  calc 2 * (2 * a + 1) ≤ (a + 2) ^ 2 := by nlinarith
    _ ≤ (a + 2) ^ (a + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem base_values_from_simple_roots : BaseValuesFromSimpleRoots := by
  intro hRoot G G' hlift hsize hgen hSignStep s n X F E _ _ _ _ z v hOver hzGeneric hint
  obtain ⟨hGLift, hG'⟩ := hlift
  obtain ⟨hnS, hTauFix, r, w, polyQBasis, hMain, hadj⟩ := hOver
  have mono : ∀ {g g' : ℕ} {x : X.K}, g ≤ g' → AlgOfSize2 g X.τ x → AlgOfSize2 g' X.τ x := by
    rintro g g' x hg ⟨H, hH, hb, he⟩
    exact ⟨H, hH, (polynomial_bound_properties2 (Option (Fin n)) (Option (Fin n)) g g' H 0).1 hg hb, he⟩
  have hzGenericLe : ∀ {e : ℕ}, e ≤ G' s → X.ContainsElementsOfSize z e := fun he f hf => hzGeneric f (mono he hf)
  set a := G s with ha
  have hsa : s + 2 ≤ a := add_two_le_apply7 hGLift s
  have hTwiceLeG : 2 * (2 * a + 1) ≤ G a := (twice_two_mul_add_one_le_self_pow a).trans (hGLift.2 a)
  have hTripleLe : G (G (G a)) ≤ G' s := by
    have h := monotone_iterate2 hGLift s (show 4 ≤ 99 by norm_num)
    exact h.trans (hG' s)
  have hGGLe : G (G (2 * (2 * a + 1))) ≤ G' s := (hGLift.1 (hGLift.1 hTwiceLeG)).trans hTripleLe
  have hGaLe : G a ≤ G' s := (hGLift.1 ((by have := add_two_le_apply7 hGLift a; omega : a ≤ G a).trans
    (by have := add_two_le_apply7 hGLift (G a); omega))).trans hTripleLe
  set S := G (2 * (2 * a + 1)) with hS
  have hSLe : S ≤ G' s := (by have := add_two_le_apply7 hGLift S; omega : S ≤ G S).trans hGGLe
  have haS : a ≤ S := by have := add_two_le_apply7 hGLift (2 * (2 * a + 1)); omega
  let B : IndependentParameterField := { K := X.K, τ := Fin n, y := X.τ, indep := X.basis.1 }
  have hτ : ∀ l, AlgOfSize2 2 X.τ (X.τ l) := by
    intro l
    have hL := polynomial_bound_properties2 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X none) (-MvPolynomial.X (some l))
    have hL' := polynomial_bound_properties2 (Option (Fin n)) (Option (Fin n)) 1 1 (MvPolynomial.X (some l)) 0
    refine ⟨MvPolynomial.X none - MvPolynomial.X (some l),
      sub_ne_zero.mpr fun h => by simpa using MvPolynomial.X_injective (σ := Option (Fin n)) (R := ℤ) h, ?_, by simp⟩
    rw [sub_eq_add_neg]
    exact hL.2.2.2.2.2.1 (hL.2.2.1 none) (hL'.2.2.2.2.1 (hL.2.2.1 (some l)))
  have hB1 : ∀ (σ : Type) (g : ℕ), Bounded2 g (1 : MvPolynomial σ ℤ) := fun σ g => by
    simpa using (polynomial_bound_properties2 σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  obtain ⟨y, W, ⟨hWAux, hWAt, hDense, hyg⟩, hFrame, hCoordReduction⟩ :=
    hgen s X.K n X.τ ⟨X.basis.1, hnS, r, polyQBasis.1, w, polyQBasis.2, hMain⟩
  choose b hb using fun l => RingHom.mem_range.mp (hTauFix l)
  obtain ⟨-, hinv, hValProp⟩ := hSignStep S n X E z (by omega) (hzGenericLe hGGLe)
  have hOptionAlg : ∀ o, AlgOfSize2 S X.τ ((fun o : Option (Fin n) => o.elim y X.τ) o) := by
    rintro (_ | l)
    · exact mono haS hCoordReduction
    · exact mono (by omega) (hτ l)
  obtain ⟨liftedPoly, hLiftSpec⟩ := hValProp (Option (Fin n)) (fun o => o.elim y X.τ) hOptionAlg
  obtain ⟨hTauAlg, -⟩ := hValProp (Fin n) X.τ fun l => mono (by omega) (hτ l)
  have hValOption : (z.val ∘ fun o : Option (Fin n) => o.elim y X.τ) =
      fun o : Option (Fin n) => o.elim (z.val y) (z.val ∘ X.τ) := by
    funext o; cases o <;> rfl
  have hspec : ∀ Q : MvPolynomial (Option (Fin n)) ℤ,
      z.val ((optionEquivLeft ℤ (Fin n) Q).eval₂ (aeval X.τ).toRingHom y) =
        ((optionEquivLeft ℤ (Fin n) Q).map (aeval (z.val ∘ X.τ)).toRingHom).eval (z.val y) := by
    intro Q
    rw [Polynomial.eval_map, ← aeval_eq_eval_option_equiv_left5, ← aeval_eq_eval_option_equiv_left5, (liftedPoly Q).1, hValOption]
  have hValZero : z.val 0 = 0 := by
    have h0 : (0 : X.K) ∈ z.A := z.A.zero_mem
    simp only [ScaledPoint.val, h0, ↓reduceDIte]
    exact map_zero z.φ
  set R := (optionEquivLeft ℤ (Fin n)).symm W with hR
  have hEquivEq : optionEquivLeft ℤ (Fin n) R = W := by simp [hR]
  have hOptionDerivative : optionEquivLeft ℤ (Fin n) (pderiv none R) = W.derivative := by
    rw [optionEquivLeft_pderiv_none2, hEquivEq]
  have hHomogVanish : Bounded2 (2 * a + 1) R :=
    (polynomial_bound_properties2 (Fin n) (Fin n) a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 R (hEquivEq ▸ hFrame)
  have hPderivBound : Bounded2 (2 * (2 * a + 1)) (pderiv none R) :=
    (polynomial_bound_properties2 (Option (Fin n)) (Fin n) (2 * a + 1) 0 R 0).2.2.2.2.2.2.2.2.1 hHomogVanish none
  have hd : aeval (fun o : Option (Fin n) => o.elim y X.τ) (pderiv none R) =
      evalRelation2 X.τ y W.derivative := by
    rw [aeval_eq_eval_option_equiv_left5, hOptionDerivative]; rfl
  have hOptionAlgBound : ∀ o, AlgOfSize2 (2 * (2 * a + 1)) X.τ ((fun o : Option (Fin n) => o.elim y X.τ) o) := by
    rintro (_ | l)
    · exact mono (by omega) hCoordReduction
    · exact mono (by omega) (hτ l)
  have hDerivAlg : AlgOfSize2 S X.τ (evalRelation2 X.τ y W.derivative) :=
    (hsize.2.1 B (2 * (2 * a + 1)) (Option (Fin n))).1 _ _ hOptionAlgBound
      ⟨pderiv none R, 1, hPderivBound, hB1 _ _, by simp, by rw [hd, map_one, one_mul]⟩
  have hDerivInvAlg : AlgOfSize2 S X.τ (evalRelation2 X.τ y W.derivative)⁻¹ :=
    (hsize.2.1 B (2 * (2 * a + 1)) (Option (Fin n))).1 _ _ hOptionAlgBound
      ⟨1, pderiv none R, hB1 _ _, hPderivBound, by rw [hd]; exact hDense, by rw [hd, mul_inv_cancel₀ hDense, map_one]⟩
  obtain ⟨hInvLeft2, hInvRight2⟩ := hinv _ hDense hDerivAlg
  have hValDeriv : v (z.val (evalRelation2 X.τ y W.derivative)) = 1 := by
    have h1 := hint _ (mono hSLe hDerivAlg)
    have h2 := hint _ (mono hSLe hDerivInvAlg)
    rw [hInvRight2, map_inv₀] at h2
    exact le_antisymm h1 ((inv_le_one₀ (NumberField.FinitePlace.pos_iff.mpr hInvLeft2)).mp h2)
  have hcoeff : ∀ i, (W.map (aeval (z.val ∘ X.τ)).toRingHom).coeff i ∈ IntermediateField.adjoin F (∅ : Set E) ∧
      v ((W.map (aeval (z.val ∘ X.τ)).toRingHom).coeff i) ≤ 1 := by
    intro i
    rw [Polynomial.coeff_map]
    refine ⟨?_, ?_⟩
    · have hValTau : z.val ∘ X.τ = algebraMap F E ∘ b := funext fun l => (hb l).symm
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [hValTau, MvPolynomial.aeval_algebraMap_apply]
      exact IntermediateField.algebraMap_mem _ _
    · have hc : AlgOfSize2 (G a) X.τ (aeval X.τ (W.coeff i)) :=
        (hsize.2.1 B a (Fin n)).1 _ _ (fun l => mono (by omega) (hτ l))
          ⟨W.coeff i, 1, hFrame.2 i, hB1 _ _, by simp, by simp⟩
      have := hint _ (mono hGaLe hc)
      simpa [(hTauAlg (W.coeff i)).1] using this
  have heval : (W.map (aeval (z.val ∘ X.τ)).toRingHom).eval (z.val y) = 0 := by
    rw [← hEquivEq, ← hspec R, hEquivEq]
    exact (congrArg z.val hWAt).trans hValZero
  have hderiv : v ((W.map (aeval (z.val ∘ X.τ)).toRingHom).derivative.eval (z.val y)) = 1 := by
    rw [Polynomial.derivative_map, ← hOptionDerivative, ← hspec, hOptionDerivative]
    exact hValDeriv
  have hEmpty4 : HasBaseFieldValues F v (∅ : Set E) := by
    intro x hx
    rw [IntermediateField.adjoin_empty] at hx
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.mp hx
    exact ⟨c, rfl⟩
  have hRootResult := hRoot F E v ∅ (z.val y) _ hEmpty4 (hWAux.map _) hcoeff heval hderiv
  rw [LawfulSingleton.insert_empty_eq] at hRootResult
  have htop : IntermediateField.adjoin F {z.val y} = ⊤ := by
    rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    have hmem := hLiftSpec (by simp; omega) (w j) (by rw [hyg]; trivial) (mono (by omega) (polyQBasis.2 j))
    refine (Subfield.closure_le (t := (IntermediateField.adjoin F {z.val y}).toSubfield)).mpr ?_ hmem
    rintro _ ⟨(_ | l), rfl⟩
    · exact IntermediateField.subset_adjoin F _ rfl
    · show z.val (X.τ l) ∈ _
      rw [← hb l]
      exact IntermediateField.algebraMap_mem _ (b l)
  intro x _
  exact hRootResult x (htop ▸ trivial)

end ArithmeticCore.MilnorWood2.Cone
