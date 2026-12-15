/- Reading edition
Proves that a nonzero wedge of differentials implies algebraic independence in
characteristic zero and constructs linear evaluations of pluriforms as products of
determinants.
-/

import P.Arithmetic.H.HeightBoundReductionChain

noncomputable section

open Polynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.WedgeEvaluation

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem d_aeval_sub_derivative_smul_mem (A : Subalgebra k K) (N : Submodule K Ω[K⁄k])
    (hA : ∀ a ∈ A, KaehlerDifferential.D k K a ∈ N) (x : K) (f : A[X]) :
    KaehlerDifferential.D k K (aeval x f) - aeval x (derivative f) • KaehlerDifferential.D k K x ∈ N := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    convert N.add_mem hf hg using 1
    simp only [map_add, add_smul]
    abel
  | monomial n c =>
    have key : KaehlerDifferential.D k K (aeval x (monomial n c)) -
        aeval x (derivative (monomial n c)) • KaehlerDifferential.D k K x =
          x ^ n • KaehlerDifferential.D k K (algebraMap A K c) := by
      rw [derivative_monomial, aeval_monomial, aeval_monomial, Derivation.leibniz,
        Derivation.leibniz_pow]
      simp only [map_mul, map_natCast]
      module
    rw [key]
    exact N.smul_mem _ (hA _ c.2)

theorem d_mem_of_mem_adjoin {S : Set K} (N : Submodule K Ω[K⁄k])
    (hS : ∀ s ∈ S, KaehlerDifferential.D k K s ∈ N) :
    ∀ a ∈ Algebra.adjoin k S, KaehlerDifferential.D k K a ∈ N := by
  intro a ha
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r => simp
  | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
  | mul x y _ _ hx hy =>
    rw [Derivation.leibniz]
    exact N.add_mem (N.smul_mem _ hy) (N.smul_mem _ hx)

theorem d_mem_of_is_algebraic [CharZero k] (A : Subalgebra k K) (N : Submodule K Ω[K⁄k])
    (hA : ∀ a ∈ A, KaehlerDifferential.D k K a ∈ N) {x : K} (hx : IsAlgebraic A x) :
    KaehlerDifferential.D k K x ∈ N := by
  have : CharZero K := (algebraMap k K).charZero_iff (algebraMap k K).injective |>.mp inferInstance
  have : CharZero A := (algebraMap A K).charZero_iff Subtype.val_injective |>.mpr inferInstance
  classical
  have hex : ∃ n, ∃ f : A[X], f ≠ 0 ∧ aeval x f = 0 ∧ f.natDegree = n := by
    obtain ⟨f, hf, hfx⟩ := hx
    exact ⟨_, f, hf, hfx, rfl⟩
  obtain ⟨f, hfNeZero2, hfx, hermitian_pairing_neg_left⟩ := Nat.find_spec hex
  have hdeg : f.natDegree ≠ 0 := by
    intro h
    obtain ⟨c, rfl⟩ := natDegree_eq_zero.mp h
    rw [aeval_C] at hfx
    exact hfNeZero2 (by rw [(FaithfulSMul.algebraMap_eq_zero_iff A K).mp hfx, C_0])
  have hd : aeval x (derivative f) ≠ 0 := by
    intro h
    have h1 := Nat.find_min' hex ⟨derivative f, derivative_ne_zero.mpr hdeg, h, rfl⟩
    have h2 := natDegree_derivative_lt hdeg
    omega
  have hmem := d_aeval_sub_derivative_smul_mem A N hA x f
  rw [hfx, map_zero, zero_sub, neg_mem_iff] at hmem
  exact (N.smul_mem_iff hd).mp hmem

theorem algebraic_independent_of_independent_diffs [CharZero k] :
    ∀ (n : ℕ) (ι : Type) [Fintype ι], Fintype.card ι = n → ∀ τ : ι → K,
      LinearIndependent K (fun i => KaehlerDifferential.D k K (τ i)) → AlgebraicIndependent k τ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro ι _ hcard τ hLinearCoeff2
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · exact algebraicIndependent_empty_type
  classical
  rw [AlgebraicIndependent.iff_transcendental_adjoin_image i]
  refine ⟨ih _ (hcard ▸ Fintype.card_subtype_lt (p := fun j => j ≠ i) (x := i) (by simp))
    {j // j ≠ i} rfl _ (hLinearCoeff2.comp _ Subtype.val_injective), fun halg => ?_⟩
  refine (linearIndependent_iff_notMem_span.mp hLinearCoeff2 i) (d_mem_of_is_algebraic _ _ ?_ halg)
  refine d_mem_of_mem_adjoin _ ?_
  rintro _ ⟨j, hj, rfl⟩
  exact Submodule.subset_span ⟨j, by simpa using hj, rfl⟩

theorem algebraicIndependent_of_wedgeD_ne_zero [CharZero k] {p : ℕ} (τ : Fin p → K)
    (h : wedgeD2 k p τ ≠ 0) : AlgebraicIndependent k τ := by
  refine algebraic_independent_of_independent_diffs _ (Fin p) rfl τ ?_
  by_contra hLinearCoeff2
  exact h (AlternatingMap.map_linearDependent (exteriorPower.ιMulti K p) _ hLinearCoeff2)

def wedgeEvaluation2 {p : ℕ} (D : Fin p → Derivation k K K) : ⋀[K]^p (Ω[K⁄k]) →ₗ[K] K :=
  exteriorPower.alternatingMapLinearEquiv
    ((Matrix.detRowAlternating : (Fin p → K) [⋀^Fin p]→ₗ[K] K).compLinearMap
      (LinearMap.pi fun a => (D a).liftKaehlerDifferential))

theorem wedge_evaluation_wedgeD {p : ℕ} (D : Fin p → Derivation k K K) (z : Fin p → K) :
    wedgeEvaluation2 D (wedgeD2 k p z) = (Matrix.of fun a i => D a (z i)).det := by
  rw [wedgeEvaluation2, wedgeD2, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    AlternatingMap.compLinearMap_apply, ← Matrix.det_transpose]
  congr 1
  ext i a
  simp [Derivation.liftKaehlerDifferential_comp_D]

def evalPluriForm {p : ℕ} (m : ℕ) (D : Fin p → Derivation k K K) : PluriForm2 k K p m →ₗ[K] K :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra K (Fin m) K).compLinearMap fun _ => wedgeEvaluation2 D)

theorem pluriform_evaluation_tprod {p : ℕ} (m : ℕ) (D : Fin p → Derivation k K K)
    (w : Fin m → ⋀[K]^p (Ω[K⁄k])) :
    evalPluriForm m D (PiTensorProduct.tprod K w) = ∏ e, wedgeEvaluation2 D (w e) := by
  simp [evalPluriForm]

end WedgeEvaluation

theorem wedge_independence_and_evaluation : WedgeIndependenceAndEvaluation := by
  intro k K _ _ _ _ p
  refine ⟨fun τ h => WedgeEvaluation.algebraicIndependent_of_wedgeD_ne_zero τ h,
    fun m D => ⟨WedgeEvaluation.evalPluriForm m D, fun z => ?_⟩⟩
  simp [WedgeEvaluation.pluriform_evaluation_tprod, WedgeEvaluation.wedge_evaluation_wedgeD]

end ArithmeticCore.ImportedLogarithmicSpecialAck
