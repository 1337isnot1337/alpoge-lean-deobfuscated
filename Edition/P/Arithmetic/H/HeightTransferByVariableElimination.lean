/- Reading edition
Combines weighted elimination and an auxiliary polynomial bound to transfer height
estimates after replacing one selected variable and retaining the remaining variables.
-/

module

public import P.Arithmetic.E.EffectiveEliminationStatements
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Vojta.G.GrowthIterationAndJumpClosure

public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open MvPolynomial ArithmeticCore.V.Vojta

private theorem bounded_mono168 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P 0).1 h hP

private theorem univariate_coefficient_bound_mono {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : g ≤ g') (hq : UnivariateCoefficientBound g q) : UnivariateCoefficientBound g' q :=
  ⟨hq.1.trans h, fun k => bounded_mono168 h (hq.2 k)⟩

private theorem bounded_rename38 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ)
    (hP : Bounded2 g P) : Bounded2 g (rename f P) :=
  (polynomial_bound_properties2 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem bounded_neg2 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g (-P) :=
  (polynomial_bound_properties2 σ σ g g P 0).2.2.2.2.1 hP

private theorem bounded_mul41 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (polynomial_bound_properties2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_X {σ : Type} (l : σ) : Bounded2 1 (X l : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ 1 1 0 0).2.2.1 l

private theorem bounded_zero {σ : Type} (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ g g 0 0).2.1

private theorem bounded_one {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simpa using (polynomial_bound_properties2 σ σ g g 0 0).2.2.2.1 1 (Nat.one_le_two_pow)

private def splitSelectedVariable {ι β : Type} [DecidableEq ι] {T : Finset ι} (i : ι) (b : β) (l : T) :
    β ⊕ T.erase i :=
  if h : l.1 = i then .inl b else .inr ⟨l.1, Finset.mem_erase.2 ⟨h, l.2⟩⟩

private theorem eval_split_selected_variable {ι β F : Type} [DecidableEq ι] {T : Finset ι} {i : ι}
    (b : β) (t : ι → F) (v : β → F) (hWitness : v b = t i) :
    Sum.elim v (fun l : T.erase i => t l) ∘ splitSelectedVariable i b = fun l : T => t l := by
  funext l
  by_cases h : l.1 = i
  · simp [splitSelectedVariable, h, hWitness]
  · simp [splitSelectedVariable, h]

theorem height_transfer_of_elimination : AlgebraicityEraseOfElimination := by
  intro G G' hGG' hDet hGSize ι F _ _ _ g T i t x _ hti hx
  have hGrowthAux := growth_closure_properties_hold G hGG'.1
  have hlt : ∀ b, b < G b := hGrowthAux.1
  set w : T.erase i → F := fun l => t l
  set u : T → F := fun l => t l
  obtain ⟨μ, hSpan, hLogEq, hWitness2, hMuEstimate, -⟩ := hGSize _ F g w (t i) hti
  obtain ⟨ν, hNu, hNuBound, hNuLogBound, hNuVal, -⟩ := hGSize _ F g u x hx
  set a := ν.leadingCoeff
  have hLinearCoeffBound : UnivariateCoefficientBound (G g) (Polynomial.X - Polynomial.C (rename (splitSelectedVariable i ()) a)) := by
    refine ⟨by rw [Polynomial.natDegree_X_sub_C]; have := hlt g; omega, fun k => ?_⟩
    rcases k with _ | _ | k
    · simpa using bounded_neg2 (bounded_rename38 (splitSelectedVariable i ()) (hNu.2 ν.natDegree))
    · simpa using bounded_one (G g)
    · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using bounded_zero (G g)
  obtain ⟨χ, e, hEvaluation, hChar, hChiSpec⟩ := hDet (T.erase i) Unit (G g) (fun _ => μ)
    (Polynomial.X - Polynomial.C (rename (splitSelectedVariable i ()) a)) (by have := hlt g; simp; omega)
    (fun _ => ⟨hSpan, hLogEq⟩) hLinearCoeffBound (Polynomial.monic_X_sub_C _)
  have hEvalRoot : evalNested w (aeval u a) χ = 0 := by
    have hs : Sum.elim (fun _ : Unit => t i) w ∘ splitSelectedVariable i () = u :=
      eval_split_selected_variable () t _ rfl
    refine hChiSpec F w (fun _ => t i) _ (fun _ => hMuEstimate) ?_
    simp [evalNested, aeval_rename, hs]
  have hua : aeval u a ≠ 0 := hNuLogBound
  let _ : Invertible (aeval u a) := invertibleOfNonzero hua
  have hInvBound : isAlgebraicBounded (G (G g)) w (aeval u a)⁻¹ := by
    refine ⟨χ.reverse, ⟨(Polynomial.reverse_natDegree_le χ).trans hEvaluation.1, fun k => ?_⟩, ⟨0, ?_⟩, ?_⟩
    · rw [Polynomial.coeff_reverse]
      exact hEvaluation.2 _
    · simpa [Polynomial.coeff_zero_reverse, hChar] using pow_ne_zero e hWitness2
    · rw [← invOf_eq_inv]
      exact (Polynomial.eval₂_reverse_eq_zero_iff _ _ χ).2 hEvalRoot
  obtain ⟨ρ, hPowerEstimate, hRhoDiff, hSubstAux, hρr, -⟩ := hGSize _ F (G (G g)) w _ hInvBound
  set h : Polynomial (MvPolynomial (Fin 2 ⊕ T.erase i) ℤ) := Polynomial.X ^ ν.natDegree +
    Polynomial.C (X (.inl 1)) * ν.eraseLead.map (rename (splitSelectedVariable i (0 : Fin 2))).toRingHom
  have hGMono : G g ≤ G (G (G g)) := (hlt _).le.trans (hlt _).le
  have hNatDegLe : h.natDegree ≤ ν.natDegree := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_map_le.trans ?_)
    exact (Polynomial.eraseLead_natDegree_le _).trans (Nat.sub_le _ _)
  have hMonic : h.Monic := by
    refine (Polynomial.monic_X_pow _).add_of_left (Polynomial.degree_lt_degree ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans_lt (Polynomial.natDegree_map_le.trans_lt ?_)
    rw [Polynomial.natDegree_X_pow]
    exact (Polynomial.eraseLead_natDegree_le _).trans_lt (Nat.sub_lt hNuBound one_pos)
  have hCoeffBound : UnivariateCoefficientBound (G (G (G g))) h := by
    refine ⟨hNatDegLe.trans (hNu.1.trans hGMono), fun k => ?_⟩
    simp only [h, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_map, Polynomial.eraseLead_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    by_cases hk : k = ν.natDegree
    · simpa [hk] using bounded_one _
    · simp only [hk, ↓reduceIte, zero_add]
      have hle : 1 + G g ≤ G (G (G g)) := by
        have := hlt (G g)
        have := hlt (G (G g))
        omega
      have hX : Bounded2 1 (X (.inl 1) : MvPolynomial (Fin 2 ⊕ T.erase i) ℤ) := bounded_X _
      have hr := bounded_rename38 (splitSelectedVariable i (0 : Fin 2)) (hNu.2 k)
      exact bounded_mono168 hle (bounded_mul41 hX hr)
  obtain ⟨χ', e', hChar1, hChar2, hCharEq⟩ := hDet (T.erase i) (Fin 2) (G (G (G g))) ![μ, ρ] h
    (by have := hlt (G (G g)); have := hlt (G g); have := hlt g; simp; omega)
    (by simp [Fin.forall_fin_two, hLogEq, hRhoDiff, hPowerEstimate, univariate_coefficient_bound_mono hGMono hSpan]) hCoeffBound hMonic
  have hxr : evalNested w x χ' = 0 := by
    refine hCharEq F w ![t i, (aeval u a)⁻¹] x (by simp [Fin.forall_fin_two, hMuEstimate, hρr]) ?_
    have hs : Sum.elim ![t i, (aeval u a)⁻¹] w ∘ splitSelectedVariable i (0 : Fin 2) = u :=
      eval_split_selected_variable 0 t _ rfl
    have hc : (aeval (R := ℤ) (Sum.elim ![t i, (aeval u a)⁻¹] w)).toRingHom.comp
        (rename (R := ℤ) (splitSelectedVariable i (0 : Fin 2))).toRingHom = (aeval (R := ℤ) u).toRingHom :=
      RingHom.ext fun p => by simp [aeval_rename, hs]
    have hν := hNuVal
    rw [evalNested, ← Polynomial.eraseLead_add_C_mul_X_pow ν] at hν
    simp only [evalNested, h, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_map, hc] at hν ⊢
    rw [eq_neg_of_add_eq_zero_left hν]
    simp [a, hua]
  refine ⟨χ', univariate_coefficient_bound_mono ?_ hChar1, ⟨χ'.natDegree, ?_⟩, hxr⟩
  · exact (hGrowthAux.2.2.2.1 4 99 g g (by norm_num) le_rfl).trans (hGG'.2 g)
  · simpa [hChar2, Fin.prod_univ_two] using pow_ne_zero e' (mul_ne_zero hWitness2 hSubstAux)

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
