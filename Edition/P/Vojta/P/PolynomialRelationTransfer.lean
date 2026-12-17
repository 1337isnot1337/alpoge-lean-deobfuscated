/- Reading edition
Proves that polynomial relations transfer through algebraically independent variables and
a monic root presentation by clearing denominators and reducing modulo the defining
polynomial.
-/

import P.Vojta.P.PeriodRepresentationModelData

section

noncomputable section
namespace ArithmeticCore.V.FrameSpecialization
open MvPolynomial
open ArithmeticCore.UniformSelection.Core (ImportedModel)

def differenceChartEquations {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)

def frameValues {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) :
    (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v

def IsMinimalForEvaluation {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → evalCoeffPoly c x ϑ a = 0 → ∀ k, evalParamsVars c x (a.coeff k) = 0

def IndependentRelationsSpecialize : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    (γ ι : Type) (c : γ → K)
  (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x →
      ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S),
    VanishesOnIdeal (differenceChartEquations c) c' → ∀ f, evalParamsVars c x f = 0 → evalParamsVars c' x' f = 0

def FrameRelationsSpecialize : Prop := ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S]
    (dl : MvPolynomial (γ ⊕ ι) ℤ)
  (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))
  (c : γ → K) (x : ι → K)
  (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S), W.Monic → IsMinimalForEvaluation c x ϑ W →
  evalCoeffPoly c x ϑ W = 0 → (∀ f, evalParamsVars c x dl * v f = evalCoeffPoly c x ϑ (el f)) →
  (∀ f, evalParamsVars c x f = 0 → evalParamsVars c' x' f = 0) → IsUnit (evalParamsVars c' x' dl) → evalCoeffPoly c' x' Θ W = 0 →
  (∀ f, evalParamsVars c' x' dl * v' f = evalCoeffPoly c' x' Θ (el f)) →
    VanishesOnIdeal (differenceChartEquations (frameValues c x ϑ v)) (frameValues c' x' Θ v')

end ArithmeticCore.V.FrameSpecialization

end

end

section

noncomputable section
namespace ArithmeticCore.V.FrameSpecialization
open MvPolynomial

theorem int_mv_polynomial_ring_hom_ext {σ A : Type} [CommRing A] {f g : MvPolynomial σ ℤ →+* A}
    (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) r) h

def splitVariables (γ ι : Type) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial ι
    (MvPolynomial γ ℤ) :=
  aeval (Sum.elim (fun g => C (X g)) X)

theorem eval_pair_eq_eval_two_split_variables {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) :
    evalParamsVars c x f = (splitVariables γ ι f).eval₂
        (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x := by
  have h : evalParamsVars c x = (eval₂Hom (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x).comp
      (splitVariables γ ι).toRingHom := by
    apply int_mv_polynomial_ring_hom_ext
    intro i
    cases i <;> simp [evalParamsVars, splitVariables]
  exact RingHom.congr_fun h f

theorem independent_relations_specialize : IndependentRelationsSpecialize := by
  unfold IndependentRelationsSpecialize
  intro K _ _ κ γ ι c x hc hx S _ c' x' hSpecialization f hf
  set F := splitVariables γ ι f with hF
  let φ : MvPolynomial γ ℤ →ₐ[ℤ] κ := aeval fun g => ⟨c g, hc g⟩
  have hcomp : (algebraMap κ K).comp φ.toRingHom =
      (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K).toRingHom := by
    apply int_mv_polynomial_ring_hom_ext
    intro g
    simp [φ]
  have h0 : aeval x (map φ.toRingHom F) = 0 := by
    rw [aeval_def, eval₂_map, hcomp, hF, ← eval_pair_eq_eval_two_split_variables]
    exact hf
  have hMapEq12 : map φ.toRingHom F = 0 := algebraicIndependent_iff.mp hx _ h0
  have hcoeff : ∀ m, aeval c (F.coeff m) = 0 := by
    intro m
    have h1 : φ.toRingHom (F.coeff m) = 0 := by
      have := congrArg (fun p => p.coeff m) hMapEq12
      simpa [coeff_map] using this
    have h2 := RingHom.congr_fun hcomp (F.coeff m)
    rw [RingHom.comp_apply, h1, map_zero] at h2
    exact h2.symm
  rw [eval_pair_eq_eval_two_split_variables, eval₂_eq_eval_map, ← hF]
  have hMapAevalZero : map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom F = 0 := by
    ext m
    rw [coeff_map]
    simpa using hSpecialization _ (RingHom.mem_ker.mpr (hcoeff m))
  rw [hMapAevalZero, map_zero]

end ArithmeticCore.V.FrameSpecialization

end

end

section

noncomputable section
namespace ArithmeticCore.V.FrameSpecialization
open MvPolynomial

variable {γ ι Φ : Type} (dl : MvPolynomial (γ ⊕ ι) ℤ) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))

def HasDenominatorClearing (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : Prop :=
  ∃ (N : ℕ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
      ∀ (S : Type) [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (v : Φ → S), (∀ f, evalParamsVars c x dl * v f = evalCoeffPoly c x Θ (el f)) →
      evalParamsVars c x dl ^ N * aeval (frameValues c x Θ v) g = evalCoeffPoly c x Θ a

theorem has_denominator_clearing_constant (n : ℤ) : HasDenominatorClearing dl el (C n) :=
  ⟨0, Polynomial.C (C n), fun S _ c x Θ v _ => by rw [evalCoeffPoly, Polynomial.eval₂_C]; simp [evalParamsVars]⟩

theorem has_denominator_clearing_variable (n : (γ ⊕ ι) ⊕ Option Φ) : HasDenominatorClearing dl el (X n) := by
  rcases n with m | _ | f
  · exact ⟨0, Polynomial.C (X m), fun S _ c x Θ v _ => by simp [frameValues, evalCoeffPoly, evalParamsVars]⟩
  · exact ⟨0, Polynomial.X, fun S _ c x Θ v _ => by simp [frameValues, evalCoeffPoly]⟩
  · exact ⟨1, el f, fun S _ c x Θ v hWitness => by simpa [frameValues] using hWitness f⟩

theorem has_denominator_clearing_add {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : HasDenominatorClearing dl el g)
    (hh : HasDenominatorClearing dl el h) :
    HasDenominatorClearing dl el (g + h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, Polynomial.C (dl ^ M) * a + Polynomial.C (dl ^ N) * b, fun S _ c x Θ v hWitness => ?_⟩
  have h1 := ha S c x Θ v hWitness
  have h2 := hb S c x Θ v hWitness
  simp only [evalCoeffPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, map_pow,
    map_add] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

theorem has_denominator_clearing_mul {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : HasDenominatorClearing dl el g)
    (hh : HasDenominatorClearing dl el h) :
    HasDenominatorClearing dl el (g * h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, a * b, fun S _ c x Θ v hWitness => ?_⟩
  have h1 := ha S c x Θ v hWitness
  have h2 := hb S c x Θ v hWitness
  simp only [evalCoeffPoly, Polynomial.eval₂_mul, map_mul] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

theorem has_denominator_clearing (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : HasDenominatorClearing dl el g :=
  MvPolynomial.induction_on g (has_denominator_clearing_constant dl el) (fun _ _ => has_denominator_clearing_add dl el)
    (fun _ n hp => has_denominator_clearing_mul dl el hp (has_denominator_clearing_variable dl el n))

theorem eval_coeff_poly_mod_by_monic {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hW : evalCoeffPoly c x Θ W = 0) :
    evalCoeffPoly c x Θ (a %ₘ W) = evalCoeffPoly c x Θ a := by
  conv_rhs => rw [← Polynomial.modByMonic_add_div a W]
  simp only [evalCoeffPoly, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hW ⊢
  rw [hW, zero_mul, add_zero]

theorem eval_coeff_poly_eq_zero_of_coeff_eq_zero {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (r : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hr : ∀ k, evalParamsVars c x (r.coeff k) = 0) :
        evalCoeffPoly c x Θ r = 0 := by
  have hMapEq12 : r.map (evalParamsVars c x) = 0 := Polynomial.ext fun k => by simp [Polynomial.coeff_map, hr k]
  rw [evalCoeffPoly, ← Polynomial.eval_map, hMapEq12, Polynomial.eval_zero]

theorem frame_relations_specialize : FrameRelationsSpecialize := by
  unfold FrameRelationsSpecialize VanishesOnIdeal
  intro K S γ ι Φ _ _ dl W el c x ϑ v c' x' Θ v' hW hMinimal hWEvalZero hWitness hrel hunit hΘ hv' g hg
  rw [differenceChartEquations, RingHom.mem_ker] at hg
  obtain ⟨N, a, ha⟩ := has_denominator_clearing dl el g
  have hK := ha K c x ϑ v hWitness
  have hS := ha S c' x' Θ v' hv'
  rw [hg, mul_zero] at hK
  have hr : evalCoeffPoly c x ϑ (a %ₘ W) = 0 := (eval_coeff_poly_mod_by_monic c x ϑ a W hWEvalZero).trans hK.symm
  have hCoeffVanish := hMinimal (a %ₘ W) (Polynomial.degree_modByMonic_lt a hW) hr
  have hr' : evalCoeffPoly c' x' Θ (a %ₘ W) = 0 := eval_coeff_poly_eq_zero_of_coeff_eq_zero c' x' Θ _ fun k => hrel _ (hCoeffVanish k)
  rw [eval_coeff_poly_mod_by_monic c' x' Θ a W hΘ, ← hS] at hr'
  exact ((hunit.pow N).mul_right_eq_zero).mp hr'

end ArithmeticCore.V.FrameSpecialization

end

end
