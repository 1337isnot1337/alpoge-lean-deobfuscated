/- Reading edition
Shows the log discriminant is nonnegative, proves a field enlargement bound, and
constructs a small integer polynomial with simple root at a scaled algebraic number, used
toward a Jacobian place bound.
-/

import P.AdditionalResults.D.DynamicalHeightDescentFramework
import P.AdditionalResults.D.DiscriminantBoundsForCompositumFields
import P.AdditionalResults.D.DiscriminantOfCompositumBound
import P.AdditionalResults.L.LogHeightAndDeterminantBounds
set_option autoImplicit false

namespace DynamicalHeightDescent.Presentation2
open Matrix NumberField MvPolynomial BoundContext ArithmeticBackground SupplementaryConsequences Height Sum ArithmeticCore ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2 ValuationHeights3.SymbolSet
export ValuationHeights3.SymbolSet (shiftDerivation truncatedAnnihilator size2 place_le_one_of_isIntegral bounded_of_le9 bounded_C_of_natAbs_le2 boxFinset hDistLe6 expansionSize)
open Fintype (card)
open Module (finrank)
open SupplementaryConditions (logHouse logHouse_smul finrank_rat_pos)
noncomputable section
attribute [local irreducible] T
theorem logDisc_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ SupplementaryConditions.logDiscr F := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
theorem one_le_height {F : Type} [Field F] [NumberField F] {Δ : ℝ} (h : finrank ℚ F + SupplementaryConditions.logDiscr F ≤ Δ) : 1 ≤ Δ :=
  (le_add_of_le_of_nonneg (Nat.one_le_cast.2 Module.finrank_pos) (logDisc_nonneg F)).trans h
theorem evalRight : FieldEnlargementBound := fun E₀ _ _ j K g Δ d l h => by
  let A := j.toRatAlgHom.fieldRange
  let k : K.F →+* Qbar := algebraMap K.F Qbar
  have : FiniteDimensional ℚ A := (AlgEquiv.ofInjectiveField j.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ k.toRatAlgHom.fieldRange := (AlgEquiv.ofInjectiveField k.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : NumberField ↥(k.toRatAlgHom.fieldRange ⊔ A) := {}
  have m : ∀ a, k a ∈ k.toRatAlgHom.fieldRange ⊔ A := fun a => le_sup_left (b := A) ⟨a, rfl⟩
  have m' : ∀ a, j a ∈ k.toRatAlgHom.fieldRange ⊔ A := fun a => le_sup_right (b := A) ⟨a, rfl⟩
  letI : Algebra K.F ↥(k.toRatAlgHom.fieldRange ⊔ A) := (k.codRestrict _ m).toAlgebra
  obtain ⟨a, b⟩ := DiscriminantDifferent.finrank_and_log_discr_bounds (K := K.F) (j.codRestrict _ m') (top_unique ((sup2 k A fun _ => rfl).ge.trans (Submodule.span_mono (by
    rintro _ ⟨⟨_, a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩))))
  have G : ∀ j, Le j (T 0 g) g := fun _ => .pairSub (self_le_T 0 g)
  have c : g * g + g ≤ T 2 g := boostedConfig 2 0 (((G 0).mul (G 0)).add (G 1))
  exact ⟨⟨k.toRatAlgHom.fieldRange ⊔ A, inferInstance⟩, m', fun x hx => m ⟨x, hx⟩, (DiscriminantDifferent.ratio_scalar_descends a b d l (logDisc_nonneg K.F) h).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) (zero_le_one.trans (one_le_height h)))⟩
theorem exists_small_int_poly_simple_root {F : Type} [Field F] [NumberField F] {g b N : ℕ} {a : F} (d : (minpoly ℚ a).natDegree ≤ g) (base_specialization : 0 < b) (i : IsIntegral ℤ (N * a))
    (h : ∀ v : InfinitePlace F, v (N * a) ≤ b) : ∃ P : Polynomial ℤ, P.natDegree ≤ g ∧ (∀ k, (P.coeff k).natAbs ≤ 2 ^ (b * g + g)) ∧
      Polynomial.aeval (N * a) P = 0 ∧ Polynomial.aeval (N * a) P.derivative ≠ 0 := by
  obtain ⟨A, _, _, f, z, r, e⟩ : ∃ (A : Type) (_ : Field A) (_ : NumberField A) (f : A →+* F) (z : A), finrank ℚ A ≤ g ∧ f z = a :=
    ⟨IntermediateField.adjoin ℚ {a}, inferInstance, inferInstance, algebraMap _ F, IntermediateField.AdjoinSimple.gen ℚ a,
      (IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral a)).trans_le d, rfl⟩
  replace e : N * a = f.toIntAlgHom (N * z) := by rw [map_mul, map_natCast, ← e]; rfl
  rw [e] at i h ⊢
  letI := f.toAlgebra
  obtain ⟨P, p1, p2, dyadic_theta_dependence_of_components, hLinRel⟩ := truncatedAnnihilator (z := N * z) r base_specialization ((isIntegral_algHom_iff f.toIntAlgHom f.injective).1 i) fun v => by
    obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := F) v
    exact h w
  exact ⟨P, p1, p2, by rw [Polynomial.aeval_algHom_apply, dyadic_theta_dependence_of_components, map_zero], by
    rw [Polynomial.aeval_algHom_apply]; exact (map_ne_zero_iff _ f.injective).2 hLinRel⟩
theorem linear_theta_comparison : JacobianLogPlaceBound := fun E Λ B _ _ _ _ n g mu y u H Δ N c dl d hThetaNorm hDominates hm bu H0 hy ne v j hv hj α β => by
  classical
  have n0 : (N : E) ≠ 0 := Nat.cast_ne_zero.2 hThetaNorm.ne'
  have n1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 hThetaNorm
  have infinitePlace_natCast2 : ∀ p : InfinitePlace E, p N = N := fun p => by rw [← p.norm_embedding_eq]; simp
  have vectorToMatrix : ∀ l (p : InfinitePlace E), p (N * mu l) ≤ (N * N : ℕ) := fun l p => by
    rw [map_mul, infinitePlace_natCast2, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left ((hm l).2 p) N.cast_nonneg
  choose P p1 p2 dyadic_theta_dependence_of_components hLinRel using fun l => exists_small_int_poly_simple_root (d l) (mul_pos hThetaNorm hThetaNorm) (hm l).1 (vectorToMatrix l)
  obtain ⟨𝓔, hE, extendModuli⟩ := expansionSize g
  obtain ⟨x, hx⟩ : ∃ x, x = Sum.elim y mu := ⟨_, rfl⟩
  have G : ∀ {a} j, a ≤ g → Le j (T 0 g) a := fun _ h => .pairSub (le_tower3 0 h)
  obtain ⟨ρ, hRhoBounded, r1, t, r2, hImageEq2⟩ : ∃ ρ : Λ → MvPolynomial (Fin n ⊕ Λ) ℤ, (∀ l, Bounded2 (T 4 g) (ρ l)) ∧ (∀ l, aeval x (ρ l) = 0) ∧
      ∃ t : Λ → E, (∀ l, t l ≠ 0) ∧ ∀ l o, aeval x (pderiv o (ρ l)) = if inr l = o then t l else 0 := by
    have q : ∀ l, aeval x (C (N : ℤ) * X (inr l) : MvPolynomial (Fin n ⊕ Λ) ℤ) = N * mu l := fun l => by simp [hx]
    refine ⟨fun l => Polynomial.aeval (C (N : ℤ) * X (inr l)) (P l), fun l => bounded_of_le9 (hDistLe6 (boxFinset (bounded_C_of_natAbs_le2 (g := g) (hDominates.trans Nat.lt_two_pow_self.le))
      ((shiftedVertexProduct _ Λ 0 0 0 0).2.2.1 _)) (p1 l) fun i => (p2 l i).trans (Nat.pow_le_pow_right two_pos (?_ : _ ≤ (N * N + 1) * g))) (le_trans ?_
        (boostedConfig 4 0 ((((G 0 hDominates).mul (G 0 hDominates)).add ((G 0 le_rfl).add (.discriminant_estimates_le_bound (a := 4)))).mul (.mono ((G 0 le_rfl).add (.discriminant_estimates_le_bound (a := 1))))).mono)),
      fun l => (Polynomial.aeval_algHom_apply _ _ _).symm.trans ((q l).symm ▸ dyadic_theta_dependence_of_components l), _, fun l => mul_ne_zero (hLinRel l) n0, fun l o => ?_⟩
    · exact (add_one_mul _ _).ge
    · nlinarith [Nat.zero_le (N * N)]
    rw [shiftDerivation, q, pderiv_C_mul, pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  rw [← hx] at hv hj
  obtain rfl : (fun b => tangentLogMinor (fun k : B × Fin n => v k.1 k.2) (fun s k => aeval x (pderiv (inl s) (u k.1 k.2))) fun i => (b, i)) = j :=
    _root_.funext fun b => (hj b).2.symm
  have cs : card (Fin n ⊕ Λ) ≤ g := by rw [Fintype.card_sum, Fintype.card_fin]; omega
  refine ((extendModuli (T 4 g) _ Λ (B × Fin n) ρ (fun k => u k.1 k.2) (fun _ => 1) (by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact boostedConfig 2 0 ((G 1 cs).add ((G 0 (by omega)).mul (G 0 (by omega)))))
    (fun i => bounded_of_le9 (hRhoBounded i) (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
    (fun k => ⟨bounded_of_le9 (bu _ _) (self_le_T 4 g), bounded_C_of_natAbs_le2 (m := 1) Nat.one_le_two_pow⟩) E x
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) 0) (fun k => v k.1 k.2) (fun s k => aeval x (pderiv (inl s) (u k.1 k.2))) ⟨r1, by
      rw [show (Matrix.of fun i j => aeval x (pderiv (inr j) (ρ i))) = .diagonal t from
        Matrix.ext fun i j => by simp [hImageEq2, diagonal_apply], det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => r2 i, fun _ _ => rfl, fun s i => by simp [Fintype.sum_sum_type, hImageEq2]⟩
    (fun k => by simp [hv]) fun s k => by simp [Fintype.sum_sum_type]).resolve_left
      (fun ⟨Q, q0, hFirstProduct, hSecondProduct⟩ => ne ⟨Q, q0, bounded_of_le9 hFirstProduct (le_T_of_le_T hE), by rwa [hx] at hSecondProduct⟩) (fun w i => (α w, i)) (fun w i => (β w, i))
      (fun _ => (hj _).1) fun _ => (hj _).1).trans ?_
  have d0 := finrank_rat_pos E
  have h1 := Finset.sum_le_card_nsmul .univ (fun l => logHeight₁ (x l)) (finrank ℚ E * (H + (N * N : ℕ))) fun l _ => by
    rw [logHeight₁_eq_logHeight, logHeight_swap, hx]
    refine (div_le_iff₀' d0).1 ?_
    rcases l with i | l
    · exact (hy i).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have := ValuationHeights3.SymbolSet.composeLeft (a := (N : E) • ![1, mu l]) (b := (1 : Unit → E)) (fun z => n0 ((mul_one _).symm.trans (congrFun z 0))) one_ne_zero
      (mul_pos hThetaNorm hThetaNorm) (fun p => Fin.forall_fin_two.2 ⟨⟨(), by simp [infinitePlace_natCast2, hThetaNorm, n1]⟩, (), by simpa using vectorToMatrix l p⟩)
      fun p => Fin.forall_fin_two.2 ⟨⟨(), by simpa using finitePlace_natCast_le_one6 p N⟩, (), by simpa using place_le_one_of_isIntegral p (hm l).1⟩
    rw [logHouse_smul _ n0, logHouse.eq_1 1, logHeight_one, zero_div] at this
    exact this.trans (add_le_add H0 (size2 (Nat.cast_pos.2 (mul_pos hThetaNorm hThetaNorm))))
  have h2 : N * N + 𝓔 (T 4 g) * (𝓔 (T 4 g)).factorial * 3 ≤ T 30 g :=
    have a : ∀ {a} j, a ≤ g → Le j (T 18 g) a := fun _ h => .pairSub (le_tower3 18 h)
    boostedConfig 5 18 (((a 3 hDominates).mul (a 3 hDominates)).add (((Le.pairSub hE).mul (Le.pairSub hE).factorial3).mul .discriminant_estimates_le_bound))
  have D1 := one_le_height dl
  have h3 : ((N * N : ℕ) : ℝ) + (𝓔 (T 4 g) * (𝓔 (T 4 g)).factorial * 3 : ℕ) * Δ ≤ (T 30 g : ℕ) * Δ :=
    (add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) D1) le_rfl).trans ((add_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right ((Nat.cast_add _ _).ge.trans (Nat.cast_le.2 h2)) (zero_le_one.trans D1)))
  refine le_trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ((SupplementaryConsequences.B.FrameRouting.dyadicThreshold _).trans (mul_le_mul_of_nonneg_left
    dl (Nat.cast_nonneg _))) d0.le)) ((mul_add _ (H + (N * N : ℕ)) _).ge.trans
      (mul_le_mul_of_nonneg_left ((add_assoc _ _ _).trans_le (add_le_add le_rfl h3)) d0.le))
  rw [one_div_mul_eq_div, div_le_iff₀' (by positivity), ← Nat.cast_succ, ← nsmul_eq_mul]
  exact h1.trans (nsmul_le_nsmul_left (by positivity) ((le_tower3 4 cs).trans (Nat.le_succ _)))
end
end DynamicalHeightDescent.Presentation2
