/- Reading edition
Decomposes derivations along an intermediate field and uses spanning and closedness
hypotheses to prove injectivity and vanishing of derivations preserving the evaluation
image.
-/

module
public import P.Consequences.C.ClosedLogFormsAndInvariantDerivations

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.DeriveBaseSpanFromDescent
open ExactFormsToStableDerivations

section Combination
variable {E C K : Type} [Field E] [Field C] [Field K] [Algebra E C] [Algebra E K] [Algebra C K]
  [IsScalarTower E C K]

theorem sum_derivation_apply3 {n : ℕ} (D : Fin n → Derivation E K K) (x : K) : (∑ i, D i) x = ∑ i, D i x := by
  have := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := E) (A := K) (M := K)) D Finset.univ) x
  simpa [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply] using this

theorem exists_derivation_decomposition [CharZero E] {σ : Type} [Finite σ] {ξ : σ → K}
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) (u : Derivation E K K) :
    ∃ (n : ℕ) (f : Fin n → K) (u' : Fin n → Derivation E C C), ∀ ũ : Fin n → Derivation E K K,
      (∀ i c, ũ i (algebraMap C K c) = algebraMap C K (u' i c)) →
        ∀ c : C, (u - ∑ i, f i • ũ i) (algebraMap C K c) = 0 := by
  classical
  obtain ⟨n, y, hy⟩ := FieldDerivations.exists_finite_transcendence_basis (C := C) hξ
  choose u' hu' using fun i => FieldDerivations.exists_derivation_of_independent (K := C) hy.1 fun j => if i = j then (1 : C) else 0
  refine ⟨n, fun i => u (algebraMap C K (y i)), u', fun ũ huTilde c => ?_⟩
  have hVanishRange : ∀ s ∈ Set.range y, ((u - ∑ i, u (algebraMap C K (y i)) • ũ i).compAlgebraMap C) s = 0 := by
    rintro _ ⟨j, rfl⟩
    rw [Derivation.compAlgebraMap_apply, Derivation.sub_apply, sum_derivation_apply3]
    simp only [Derivation.smul_apply, huTilde, hu', smul_eq_mul, apply_ite (algebraMap C K), map_one, map_zero,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
  haveI := hy.isAlgebraic_field
  have := FieldDerivations.derivation_zero_of_algebraic_adjoin _ hVanishRange (Algebra.IsAlgebraic.isAlgebraic c)
  rwa [Derivation.compAlgebraMap_apply] at this

end Combination

section Descent
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ}
  {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

theorem form_eval_injective_of_spanning [CharZero E] (hSp : ω.Spanning2) (h : ω.InChart2 o ξ)
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) :
    Function.Injective (logFormLinearMap (E := E) ω o ξ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro D hD
  have hl := hSp K o ξ h (D.restrictScalars k) fun a => congrFun hD a
  refine Derivation.ext fun x => ?_
  rw [Derivation.zero_apply]
  have hx : x ∈ IntermediateField.adjoin E (Set.range ξ) := hξ ▸ IntermediateField.mem_top
  exact FieldDerivations.derivation_zero_of_algebraic_adjoin D (S := Set.range ξ) (by rintro _ ⟨l, rfl⟩; exact hl l)
    (isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin E (Set.range ξ)))

theorem derivation_form_eval_linear_combination {m : ℕ} (D : Derivation E K K) (f : Fin m → K) (ũ : Fin m → Derivation E K K)
    (ν : Derivation E K K) (s : Fin m → Derivation E K K) (hSize10 : Derivation E K K) (a : Fin ω.g)
    (ha : ∀ i, D (logFormLinearMap ω o ξ (ũ i) a) = logFormLinearMap ω o ξ (s i) a)
    (hν : D (logFormLinearMap ω o ξ ν a) = logFormLinearMap ω o ξ hSize10 a) :
    D (logFormLinearMap ω o ξ (∑ i, f i • ũ i + ν) a) =
      logFormLinearMap ω o ξ (∑ i, D (f i) • ũ i + ∑ i, f i • s i + hSize10) a := by
  simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Derivation.leibniz, ha, hν, Finset.sum_add_distrib]
  simp only [mul_comm]
  ring

variable [CharZero E] {C : IntermediateField E K}
  (hN : ∀ D : Derivation E K K, PreservesFormImage (logFormLinearMap (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0)
  {p : ℕ} {lam : Fin p → Fin ω.g → E}
  (hLamLowerBound : ∀ t : Fin ω.g → K, (∀ i, ∑ a, lam i a • t a = 0) →
    ∃ D, PreservesFormImage (logFormLinearMap (E := E) ω o ξ) D ∧ logFormLinearMap ω o ξ D = t)
  {w' : Derivation E C C → Fin p → C} {n : ℕ} (hn : 0 < n)
  (hrel : ∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
    ∀ i, algebraMap C K (w' D' i) = n • ∑ a, lam i a • ω.value2 a o ξ D)
include hN

theorem stability_of_derivation_extension {D : Derivation E K K} {D' : Derivation E C C}
    (hD : ∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) (hst : PreservesFormImage (logFormLinearMap (E := E) ω o ξ) D) :
    D' = 0 := by
  refine Derivation.ext fun f => ?_
  rw [Derivation.zero_apply]
  apply (algebraMap C K).injective
  rw [← hD, map_zero]
  exact (hN D).1 hst _ f.2

include hLamLowerBound hn hrel

theorem derivation_eq_zero_of_eval_zero (hSp : ω.Spanning2) (h : ω.InChart2 o ξ)
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) {D' : Derivation E C C} (hw : w' D' = 0) : D' = 0 := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  obtain ⟨D, hD⟩ := FieldDerivations.exists_derivation_extension (K := K) D'
  have h0 : ∀ i, ∑ a, lam i a • ω.value2 a o ξ D = 0 := fun i => by
    have := hrel D D' hD i
    rw [hw, Pi.zero_apply, map_zero] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (Nat.pos_iff_ne_zero.1 hn)
  obtain ⟨derivD, hD0, hEvalEq36⟩ := hLamLowerBound _ h0
  have : derivD = D := form_eval_injective_of_spanning hSp h hξ (hEvalEq36.trans rfl)
  subst this
  exact stability_of_derivation_extension hN hD hD0

theorem derivation_eq_zero_of_stability (hSp : ω.Spanning2) (hC : ω.Closed2) (h : ω.InChart2 o ξ)
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) {D' : Derivation E C C} (hst : PreservesFormImage w' D') :
    D' = 0 := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  obtain ⟨D, hD⟩ := FieldDerivations.exists_derivation_extension (K := K) D'
  refine stability_of_derivation_extension hN hD fun u => ?_
  obtain ⟨m, f, u', huDecomp⟩ := exists_derivation_decomposition (C := C) hξ u
  choose ũ huTilde using fun i => FieldDerivations.exists_derivation_extension (K := K) (u' i)
  have hν := huDecomp ũ huTilde
  have hRemainder : PreservesFormImage (logFormLinearMap (E := E) ω o ξ) (u - ∑ i, f i • ũ i) :=
    (hN _).2 fun x hx => hν ⟨x, hx⟩
  have hs : ∀ i, ∃ s : Derivation E K K, (fun a => D (logFormLinearMap ω o ξ (ũ i) a)) = logFormLinearMap ω o ξ s := by
    intro i
    obtain ⟨s', hs'⟩ := hst (u' i)
    obtain ⟨s, hs⟩ := FieldDerivations.exists_derivation_extension (K := K) s'
    have hδ : ∀ l, ∑ a, lam l a • (D (ω.value2 a o ξ (ũ i)) - ω.value2 a o ξ s) = 0 := by
      intro l
      have h1 := hrel (ũ i) (u' i) (huTilde i) l
      have h2 := hrel s s' hs l
      have h3 : D (algebraMap C K (w' (u' i) l)) = algebraMap C K (w' s' l) := by
        rw [hD, ← congrFun hs' l]
      rw [h1, h2, map_nsmul, map_sum] at h3
      simp only [Derivation.map_smul] at h3
      rw [← sub_eq_zero, ← smul_sub, ← Finset.sum_sub_distrib] at h3
      simp only [← smul_sub] at h3
      exact (smul_eq_zero.1 h3).resolve_left (Nat.pos_iff_ne_zero.1 hn)
    obtain ⟨d, -, hde⟩ := hLamLowerBound _ hδ
    refine ⟨s + d, funext fun a => ?_⟩
    rw [map_add, Pi.add_apply, hde, log_form_linear_map_apply, log_form_linear_map_apply]
    ring
  choose s hs using hs
  obtain ⟨hSize10, hDEq⟩ := (preserves_range_iff_value_derivatives hC h).1 hRemainder D
  have hu : u = ∑ i, f i • ũ i + (u - ∑ i, f i • ũ i) := (add_sub_cancel _ _).symm
  refine ⟨∑ i, D (f i) • ũ i + ∑ i, f i • s i + hSize10, funext fun a => ?_⟩
  have ha : ∀ i, D (logFormLinearMap ω o ξ (ũ i) a) = logFormLinearMap ω o ξ (s i) a := fun i => congrFun (hs i) a
  have hEvalA := congrFun hDEq a
  conv_lhs => rw [hu]
  exact derivation_form_eval_linear_combination D f ũ _ s hSize10 a ha hEvalA

end Descent

end ArithmeticResults.LogCotangent2.DeriveBaseSpanFromDescent
