/- Reading edition
Extends pole conditions of derivation lifts to arbitrarily large truncation and combines
reduction results to show integral derivation lifts exist for every logarithmically
bounded constant derivation.
-/

import P.Arithmetic.V.VectorFieldLiftArithmetic

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical NNReal

theorem Extension2.exists_good_approx_with_large_pole_bound (cl : FunctionFieldInputs) (co : LaurentExpansionAxioms) (la : DerivationLiftAxioms) (lo : DerivationPoleBounds) {k F : Type} [Field k] [Field F]
    [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F) (d : Derivation ℤ k k) {D : Finset (Place5 k F)} (hD : D.Nonempty)
    {z : Place5 k F → F} (hz : ∀ P ∈ D, P.order3 (z P) = 1) (N₀ : ℕ) : ∃ a, ∃ N ≥ N₀, ExtendsDerivation d a ∧ DerivationLocalBound a D z N := by
  obtain ⟨a₀, ⟨ha₀, -⟩, -⟩ := (la k F X).1 d 0
  obtain ⟨D₁, N₁, hp⟩ := (lo k F X d a₀ ha₀).1
  obtain ⟨Q, hQ⟩ := hD
  obtain ⟨f, h1, h2⟩ := cl.weightEnergy k F ((D₁ ∪ X.K.support).erase Q) Q
    (fun P => -(a₀ P.uniformizer5 / X.D P.uniformizer5)) X.K (by simp)
  refine ⟨a₀ + scaledDerivation2 X f, N₀ + 1 + ∑ x ∈ D, (x.order3 ((a₀ + scaledDerivation2 X f) (z x))).natAbs, by omega, lift_add_vectorField ha₀ f,
    fun P hP => ⟨hz P hP, Or.inr ?_⟩, fun P hP => ?_⟩
  · have := Finset.single_le_sum (f := fun x : Place5 k F => (x.order3 ((a₀ + scaledDerivation2 X f) (z x))).natAbs)
      (fun _ _ => Nat.zero_le _) hP
    omega
  · have hp1 := P.order_uniformizer cl.valNeZero
    have hPNeQ : P ≠ Q := fun h => hP (h ▸ hQ)
    by_cases hS : P ∈ (D₁ ∪ X.K.support).erase Q
    · have h0 := X.derivation_ne_zero_of_order_one3 cl.valZero cl.valMul2 cl.valInv P hp1
      convert (order_shift_mul_differential (X := X) co hp1 0 _).1 (by simpa using h1 P hS) using 1
      simp only [Derivation.add_apply, vectorField_apply]
      field_simp
      ring
    · have h3 : P ∉ D₁ ∧ X.K P = 0 := by simpa [hPNeQ] using hS
      exact cl.dualSpan k F P _ _ _ (hp.2 P h3.1) ((order_shift_mul_differential co hp1 0 f).1 (by simpa [h3.2] using h2 P hS hPNeQ))

theorem integral_lift_exists : IntegralLiftStep := by
  intro cl co la lo resLemma rc boundLemma be fl L Ω F _ _ _ _ _ _ t ht hg X b S M hM d D hd hD
  obtain ⟨N₀, hN₀⟩ := fl L Ω F t ht hg X b S M hM D hD
  have hz : ∀ x ∈ D, x.order3 (centeredParameter2 M x) = 1 := fun x hx => (rc L Ω F t ht hg X b S M hM x (hD.2.1 x hx)).1
  obtain ⟨i₁⟩ := S.pos
  obtain ⟨x₁, hx₁, -⟩ := hD.2.2 i₁
  obtain ⟨a₁, N, hN, ha₁, hp₁⟩ := Extension2.exists_good_approx_with_large_pole_bound cl co la lo X d ⟨x₁, hx₁⟩ hz N₀
  obtain ⟨w₀, hw₀, hBe⟩ := be L Ω F t ht hg X b S M hM (X.R (-1) (∑ x ∈ D, Finsupp.single x ((N : ℤ) - 1)))
    (fun i => a₁ (M.z i)) (fun i => X.D (M.z i)) (cl.finiteDim _ _ _)
  have hp : DerivationLocalBound (a₁ + scaledDerivation2 X (-w₀)) D (centeredParameter2 M) N := hp₁.add cl ((pole_condition_iff_mem_riemannRoch cl co hz _).2 (neg_mem hw₀))
  have ha := lift_add_vectorField (X := X) ha₁ (-w₀)
  have ev : ∀ i, (a₁ + scaledDerivation2 X (-w₀)) (M.z i) = a₁ (M.z i) - w₀ * X.D (M.z i) := fun i => by
    simp [sub_eq_add_neg]
  refine ⟨_, N, hd, ha, hD, hp, ?_⟩
  generalize a₁ + scaledDerivation2 X (-w₀) = a at *
  simp only [← ev] at hBe
  by_contra! hAllLe
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₁, Finset.mem_univ _⟩ fun i => M.v i (a (M.z i))
  obtain ⟨c, hc⟩ := hM.group i₀ (a (M.z i₀))
  have le : ∀ i, M.v i (a (M.z i)) ≤ b.1 c := fun i => by
    rw [← hc, ← hi₀]
    exact Finset.le_sup (f := fun i => M.v i (a (M.z i))) (Finset.mem_univ i)
  have c1 : 1 < b.1 c := hAllLe.elim fun i hi => hi.trans_le (le i)
  have cp : 0 < b.1 c := zero_lt_one.trans c1
  have c0 : c ≠ 0 := by simpa using cp.ne'
  have hScaleLt : ∀ e, b.1 e ≤ 1 → b.1 (c⁻¹ * e) < 1 := fun e he => by
    rw [map_mul, map_inv₀, inv_mul_lt_iff₀ cp, mul_one]
    exact he.trans_lt c1
  have hI : Integral M b.1 (c⁻¹ • d) (algebraMap Ω F c⁻¹ • a) D N := by
    refine ⟨fun e => ?_, good_approx_smul ha _, hD, hp.smul cl _, fun i => ?_⟩
    · rw [Derivation.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_iff₀ cp]
      exact (hd e).trans (le_mul_of_one_le_left' c1.le)
    · rw [Derivation.smul_apply, smul_eq_mul, map_mul, hM.ext, map_inv₀, inv_mul_le_iff₀ cp, mul_one]
      exact le i
  obtain ⟨hs, -, hn⟩ := boundLemma L Ω F t ht hg X b S M hM _ _ D N hI fun l => hScaleLt _ ((hd _).trans (b.valuation_algebra_map_le_one12 l))
  obtain ⟨w, hw, hWProp, hr⟩ := hN₀ N hN _ hs fun β hβ => by
    obtain ⟨e, e0, -, he⟩ := (hM.par β).2.2 hβ
    refine (resLemma L Ω F t ht hg X b S M hM).2.1 _ _ _ (hn β hβ e he) ?_
    rw [LocalCondition2, map_zero, sub_zero, Derivation.smul_apply, smul_eq_mul, mul_div_assoc]
    refine hScaleLt _ ?_
    rw [map_div₀, div_le_one₀ (pos_iff_ne_zero.2 (by simpa using e0))]
    exact hd e
  refine absurd (hBe (w₀ + c • w) (add_mem hw₀ (Submodule.smul_mem _ _ ((pole_condition_iff_mem_riemannRoch cl co hz _).1 hw)))) ?_
  rw [not_le, hi₀, hc, Finset.sup_lt_iff cp]
  intro i _
  have h1 := (hM.toIsReductionModel.red_eq_red_iff (hI.size i) (hWProp i)).1 (congrFun hr i).symm
  have h2 : a₁ (M.z i) - (w₀ + c • w) * X.D (M.z i) =
      c • ((algebraMap Ω F c⁻¹ • a) (M.z i) - scaledDerivation2 X w (M.z i)) := by
    have : algebraMap Ω F c ≠ 0 := by simpa using c0
    simp only [Derivation.smul_apply, ev, vectorField_apply, Algebra.smul_def, map_inv₀, Algebra.algebraMap_self,
      RingHom.id_apply]
    field_simp
    ring
  rw [h2, hM.toIsReductionModel.val_smul3]
  exact mul_lt_of_lt_one_right cp h1

end ArithmeticCore.ValuedFunctionFields.Conjugation
