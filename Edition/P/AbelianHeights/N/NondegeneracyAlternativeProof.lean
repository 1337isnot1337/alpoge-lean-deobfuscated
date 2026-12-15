/- Reading edition
Proves growth iterates dominate their input, derivations of polynomial values expand
through partial derivatives, generic tangent vectors satisfy coordinate identities, and
concludes the nondegeneracy alternative for generic sequences.
-/

module
public import P.AbelianHeights.H.HeightGapAuxiliaryStatements
public import P.AbelianHeights.S.SizeParameterMonotonicity

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ForwardStepReduction3
open MvPolynomial ArithmeticCore.V.Vojta
open scoped Nat

private theorem le_growth28 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem le_iterate_growth5 {G : ℕ → ℕ} (hG : Good G) : ∀ n b, b ≤ G^[n] b
  | 0, _ => le_rfl
  | n + 1, b => by
    rw [Function.iterate_succ_apply]
    exact (le_growth28 hG b).trans (le_iterate_growth5 hG n (G b))

private theorem aeval_pderiv_X2 {σ K : Type} [DecidableEq σ] [CommRing K] (w : σ → K) (l i : σ) :
    aeval w (pderiv l (X i : MvPolynomial σ ℤ)) = if l = i then 1 else 0 := by
  by_cases h : l = i
  · subst h; simp
  · simp [pderiv_X, Pi.single_apply, h, Ne.symm h]

private theorem derivation_aeval_eq_sum_pderiv32 {σ K : Type} [Fintype σ] [DecidableEq σ] [Field K] [CharZero K]
    (D : Derivation ℚ K K) (w : σ → K) (p : MvPolynomial σ ℤ) :
    D (aeval w p) = ∑ l, aeval w (pderiv l p) * D (w l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp [map_add, hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X, aeval_pderiv_X2, add_mul,
      Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, Finset.mul_sum, mul_assoc]

private theorem tangent_sum_pderiv_eq_zero {s : ℕ} {E : IndependentParameterField} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [DecidableEq ι]
    [Field F] {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {shiftDerivation : E.τ → Derivation ℚ E.K E.K} {x : ι → F}
    {v : E.τ → ι → F} (hgen : ForGenericSequence s E w a₀ T shiftDerivation x v) (t : E.τ) (P : MvPolynomial ι ℤ) (hP : aeval w P = 0) :
    ∑ l, v t l * aeval x (pderiv l P) = 0 := by
  have key := hgen.specialises (∑ l, rename Sum.inl (pderiv l P) * X (Sum.inr (t, l))) (by
    simp only [map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl, Sum.elim_inr]
    rw [← derivation_aeval_eq_sum_pderiv32, hP, map_zero])
  simp only [map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl, Sum.elim_inr] at key
  rw [← key]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

private theorem tangent_base_eq_zero {s : ℕ} {E : IndependentParameterField} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F]
    {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {shiftDerivation : E.τ → Derivation ℚ E.K E.K} {x : ι → F} {v : E.τ → ι → F}
    (hgen : ForGenericSequence s E w a₀ T shiftDerivation x v) (t : E.τ) : v t a₀ = 0 := by
  have key := hgen.specialises (X (Sum.inr (t, a₀))) (by
    rw [aeval_X, Sum.elim_inr, hgen.one, Derivation.map_one_eq_zero])
  rwa [aeval_X, Sum.elim_inr] at key

private theorem tangent_coordinate_eq_ite {s : ℕ} {E : IndependentParameterField} [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F]
    {w : ι → E.K} {a₀ : ι} {T : E.τ → ι} {shiftDerivation : E.τ → Derivation ℚ E.K E.K} {x : ι → F} {v : E.τ → ι → F}
    (hgen : ForGenericSequence s E w a₀ T shiftDerivation x v) (t t' : E.τ) : v t (T t') = if t = t' then 1 else 0 := by
  have hy : w (T t') = E.y t' := congrFun hgen.free t'
  have hd := hgen.dual t t'
  rw [← hy] at hd
  by_cases h : t = t'
  · rw [if_pos h] at hd ⊢
    have key := hgen.specialises (X (Sum.inr (t, T t')) - 1) (by
      rw [map_sub, aeval_X, Sum.elim_inr, map_one, hd, sub_self])
    rwa [map_sub, aeval_X, Sum.elim_inr, map_one, sub_eq_zero] at key
  · rw [if_neg h] at hd ⊢
    have key := hgen.specialises (X (Sum.inr (t, T t'))) (by rw [aeval_X, Sum.elim_inr, hd])
    rwa [aeval_X, Sum.elim_inr] at key

private theorem aeval_eq_zero_of_saturated_span {ι K : Type} [Field K] [CharZero K] {s : ℕ} {I : Ideal (MvPolynomial ι ℤ)}
    {f : Fin s → MvPolynomial ι ℤ} (hSaturated6 : ∀ F ∈ I, ∃ a : ℕ, s ! ^ a • F ∈ Ideal.span (Set.range f))
    {w : ι → K} (hRootsEval2 : ∀ j, aeval w (f j) = 0) : ∀ P ∈ I, aeval w P = 0 := by
  have hSpanLeKer : Ideal.span (Set.range f) ≤ RingHom.ker (aeval w : MvPolynomial ι ℤ →ₐ[ℤ] K) :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact RingHom.mem_ker.mpr (hRootsEval2 j))
  intro P hP
  obtain ⟨a, ha⟩ := hSaturated6 P hP
  have h0 := RingHom.mem_ker.mp (hSpanLeKer ha)
  rw [map_nsmul, nsmul_eq_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (pow_ne_zero _ (Nat.factorial_ne_zero s)))

public theorem nondegeneracy_alternative_holds : nondegeneracyAlternative := by
  intro G hG hT s e g 𝒞 𝓗 E _ F _ _ w a₀ T shiftDerivation x v E₀ f₀ hS hSAux hgen hx hD hW
  have hGProp : Size2.SpecialisationVanishingBound G := hT.1.1.2.2.2.2.2.2.2.2.1
  have hWX : Specialises2 w x := by
    have h := specialises_comp Sum.inl hgen.specialises
    rwa [Sum.elim_comp_inl, Sum.elim_comp_inl] at h
  have hNonvanish : ∀ p : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ, aeval x p ≠ 0 → aeval w p ≠ 0 := fun p hp h => hp (hWX p h)
  obtain ⟨f, hf, hSaturated6⟩ := hS.generated
  by_cases hRootsEval2 : ∃ j, aeval w (f j) ≠ 0
  · left
    obtain ⟨j, hj⟩ := hRootsEval2
    obtain ⟨H, hH, hHEval, hHSpec⟩ := hGProp E e (𝒞.θ ⊕ 𝒞.η) w (Sum.inl ∘ T) (f j) hgen.free
      (fun l => hgen.weightedColumnBlocks.2.2 l) (bounded_mono203 hSAux (hf j).2) hj
    have hle : G e ≤ G^[9] e := by
      rw [Function.iterate_succ_apply]
      exact le_iterate_growth5 hG 8 (G e)
    exact ⟨H, hH, bounded_mono203 hle hHEval, hHSpec F x hWX (hx.1 _ (hf j).1)⟩
  · have hI := aeval_eq_zero_of_saturated_span hSaturated6 (w := w) (fun j => not_not.mp fun h => hRootsEval2 ⟨j, h⟩)
    refine Or.inr ⟨⟨hI, ?_⟩, hNonvanish _ hD, hNonvanish _ hW, fun t => ⟨fun P hP => tangent_sum_pderiv_eq_zero hgen t P (hI P hP),
      tangent_base_eq_zero hgen t, fun t' => tangent_coordinate_eq_ite hgen t t'⟩⟩
    obtain ⟨α, hα⟩ := hx.2
    exact ⟨α, (hNonvanish _ hα.ne_zero).isUnit⟩

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ForwardStepReduction3
