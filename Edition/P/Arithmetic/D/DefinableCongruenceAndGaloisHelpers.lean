/- Reading edition
Proves congruence for definable functions and relations, computability of natural-number
comparisons, evaluation identities for finite-tuple sequence extensions and homogeneous
components, and complex embedding extensions for conjugate algebraic numbers.
-/

import P.Arithmetic.E.EffectiveConeHeightBoundReduction
import P.AdditionalResults.C.ComplexEmbeddingsAndIndependentTuples

noncomputable section

namespace ArithmeticCore.SearchHeights2.ChartHeightReduction2

open MvPolynomial V.SchemeSetting2

section Laws

variable {α : Type} [Primcodable α]

theorem definable_congr2 {R S : α → (ℕ → ℂ) → Prop} (h : IsDiophantineRel R) (e : ∀ a x, R a x ↔ S a x) :
    IsDiophantineRel S := by
  obtain ⟨E, hE, hR⟩ := h
  exact ⟨E, hE, fun a x => (e a x).symm.trans (hR a x)⟩

theorem definable_fun_congr {φ ψ : α → (ℕ → ℂ) → ℂ} (h : HasDefinableGraph φ) (e : ∀ a x, φ a x = ψ a x) : HasDefinableGraph ψ := by
  have : φ = ψ := funext fun a => funext fun x => e a x
  exact this ▸ h

theorem computablePred_le {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a ≤ g a := by
  obtain ⟨_, h⟩ := Primrec.nat_le
  exact ⟨inferInstance, (h.to_comp.comp (hf.pair hg)).of_eq fun a => by simp⟩

theorem computablePred_lt {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    ComputablePred fun a => f a < g a := by
  obtain ⟨_, h⟩ := Primrec.nat_lt
  exact ⟨inferInstance, (h.to_comp.comp (hf.pair hg)).of_eq fun a => by simp⟩

end Laws

theorem ringHom_map_val3 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : ℕ → R) (p : SignedPolynomialCode) :
    φ (p.val x) = p.val (φ ∘ x) := by
  simp only [SignedPolynomialCode.val, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  obtain ⟨b, l⟩ := m
  cases b <;> simp [map_list_prod, List.map_map]

theorem aeval_const_poly_code {K : Type} [CommRing K] [Algebra ℚ K] (w : SignedPolynomialCode) (u : K) :
    Polynomial.aeval u (w.val fun _ => (Polynomial.X : Polynomial ℚ)) = w.val fun _ => u := by
  have := ringHom_map_val3 (R := Polynomial ℚ) (Polynomial.aeval (R := ℚ) u).toRingHom (fun _ => Polynomial.X) w
  simpa [Function.comp_def] using this

def point2 {R : Type} [Zero R] {N : ℕ} (a : R) (y : Fin N → R) (i : ℕ) : R := (a :: List.ofFn y).getD i 0

@[simp] theorem halfSupportIntegral_eq_zero {R : Type} [Zero R] {N : ℕ} (a : R) (y : Fin N → R) : point2 a y 0 = a := rfl

theorem prepend_fin_succ {R : Type} [Zero R] {N : ℕ} (a : R) (y : Fin N → R) (j : ℕ) :
    point2 a y (j + 1) = if h : j < N then y ⟨j, h⟩ else 0 := by
  simp only [point2, List.getD_cons_succ]
  split_ifs with h
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, not_lt.mp h]

theorem map_prepend_fin {R S : Type} [Zero R] [Zero S] {N : ℕ} (f : R → S) (hf : f 0 = 0) (a : R) (y : Fin N → R)
    (i : ℕ) : f (point2 a y i) = point2 (f a) (f ∘ y) i := by
  cases i with
  | zero => rfl
  | succ j => simp only [prepend_fin_succ]; split_ifs <;> simp [hf]

section Homogeneous

variable {ι : Type} {k : Type} [CommRing k] [Algebra k ℂ]

theorem aeval_smul_of_isHomogeneous15 {P : MvPolynomial ι k} {m : ℕ} (h : P.IsHomogeneous m) (s : ℂ)
    (z : ι → ℂ) : aeval (s • z) P = s ^ m * aeval z P := by
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  simp only [map_sum, Finset.mul_sum, aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdBound := h (mem_support_iff.mp hd)
  have hs : (d.prod fun _ e => s ^ e) = s ^ m := by
    rw [← hdBound]
    simp [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod_mul, hs]
  ring

theorem aeval_homogeneousComponent_eq_zero {P : MvPolynomial ι k} {z : ι → ℂ}
    (h : ∀ s : ℂ, aeval (s • z) P = 0) (a : ℕ) : aeval z (homogeneousComponent a P) = 0 := by
  set Q : Polynomial ℂ := ∑ i ∈ Finset.range (P.totalDegree + 1),
    Polynomial.monomial i (aeval z (homogeneousComponent i P)) with hQDef
  have hQ : Q = 0 := by
    apply Polynomial.funext
    intro s
    rw [Polynomial.eval_zero, ← h s]
    conv_rhs => rw [← sum_homogeneousComponent P]
    simp only [hQDef, Polynomial.eval_finsetSum, Polynomial.eval_monomial, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aeval_smul_of_isHomogeneous15 (homogeneousComponent_isHomogeneous i P), mul_comm]
  by_cases ha : a ≤ P.totalDegree
  · have := congrArg (fun q : Polynomial ℂ => q.coeff a) hQ
    simpa [hQDef, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Nat.lt_succ_iff, ha] using this
  · rw [homogeneousComponent_eq_zero a P (not_le.mp ha), map_zero]

end Homogeneous

theorem aeval_minpoly_eq_zero_of_irreducible {K : Type} [Field K] [Algebra ℚ K] {p : Polynomial ℚ} (hp : Irreducible p) {u : K}
    (hu : Polynomial.aeval u p = 0) {θ : ℂ} (hθ : Polynomial.aeval θ p = 0) :
    Polynomial.aeval θ (minpoly ℚ u) = 0 := by
  rw [← minpoly.eq_of_irreducible hp hu]
  simp [hθ]

theorem exists_ringHom_map_root {F : Type} [Field F] [NumberField F] {p : Polynomial ℚ} (hp : Irreducible p) {t : F}
    (ht : Polynomial.aeval t p = 0) {θ : ℂ} (hθ : Polynomial.aeval θ p = 0) : ∃ σ : F →+* ℂ, σ t = θ := by
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval (F := ℚ) (E := F) (K := ℂ)
    (fun s => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩) (aeval_minpoly_eq_zero_of_irreducible hp ht hθ)
  exact ⟨φ.toRingHom, hφ⟩

theorem exists_ringEquiv_map_root {p : Polynomial ℚ} (hp : Irreducible p) {u θ : ℂ} (hu : Polynomial.aeval u p = 0)
    (hθ : Polynomial.aeval θ p = 0) : ∃ σ : ℂ ≃+* ℂ, σ u = θ := by
  have hint : IsIntegral ℚ u := (show IsAlgebraic ℚ u from ⟨p, hp.ne_zero, hu⟩).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ ({u} : Set ℂ)) :=
    IntermediateField.adjoin.finiteDimensional hint
  have hc : Countable (IntermediateField.adjoin ℚ ({u} : Set ℂ)) :=
    (Module.finBasis ℚ (IntermediateField.adjoin ℚ ({u} : Set ℂ))).equivFun.injective.countable
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval (F := ℚ)
    (E := IntermediateField.adjoin ℚ ({u} : Set ℂ)) (K := ℂ) (x := IntermediateField.AdjoinSimple.gen ℚ u)
    (fun s => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩)
    (by rw [IntermediateField.minpoly_gen]; exact aeval_minpoly_eq_zero_of_irreducible hp hu hθ)
  obtain ⟨σ, hσ⟩ := (Siegel2.F.complex_extensions_and_independence (IntermediateField.adjoin ℚ ({u} : Set ℂ)).toSubfield hc).1 φ.toRingHom
  exact ⟨σ, (hσ (IntermediateField.AdjoinSimple.gen ℚ u)).trans hφ⟩

end ArithmeticCore.SearchHeights2.ChartHeightReduction2
