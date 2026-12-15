/- Reading edition
Constructs uniform plane presentations and rational evaluation formulas for distinguished
differential forms in families of standard filtrations with common gap data.
-/

import P.GeometricBounds.U.UniversalFiberSeparabilityPolynomial
import P.GeometricBounds.F.FiltrationDifferentialDescent

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.FiltrationDifferentials
open Genus2 LaurentBasics
open Hyperbolic2 (ComplexVec)

def pointEvalRingHom {P : Type} (S : Subalgebra ℂ (P → ℂ)) (p : P) : S →+* ℂ :=
  (Pi.evalRingHom (fun _ => ℂ) p).comp S.val.toRingHom

theorem etaOfScale_mem_forms (hWeightNorm4 : FormRepresentationInput) {g : ℕ} {C : SaturatedFiltration ℂ g} (hC : C.IsStandard) (i : Fin g) : gapDifferential C i ∈ forms2 C.ring :=
  ((hWeightNorm4 g C hC).2.1 _).2 (by simp [(hWeightNorm4 g C hC).1])

theorem exists_uniform_period_point_expansion (e : FieldArithmeticInputs) (hWeightNorm4 : FormRepresentationInput) (du : ResidueDualityAndRepresentation) {g : ℕ} (hg : 0 < g) {P : Type}
    (S : Subalgebra ℂ (P → ℂ)) {G : Finset ℕ} {C : P → SaturatedFiltration ℂ g}
    (hC : ∀ p, (C p).IsStandard ∧ (C p).MatchedGenerated ∧ (C p).order_nonpos_and_gap_encard_eq = G) (hc : ∀ j w, (fun p => (C p).c j w) ∈ S) :
    ∃ (u : P → WeightedPlaneAndMonicCoefficients (2 * g) (4 * g - 1)) (E : S[X]) (Q : Fin g → S[X]) (N : Fin g → Fin (2 * g) → S[X]),
      (∀ i, (fun p => (u p).1 i) ∈ S) ∧ ∀ p, ∃ (φ f : (C p).ring) (a : Fin g → (C p).ring) (D : ℂ[X]),
        IsPlaneModel2 φ f (u p) ∧ (∀ i, RepresentsDifferential φ (a i) D (gapDifferential (C p) i)) ∧ (∃ T, E.eval₂ (pointEvalRingHom S p) T ≠ 0) ∧
        ∀ T, E.eval₂ (pointEvalRingHom S p) T ≠ 0 → ((u p).F T).Separable ∧ ∀ i, (Q i).eval₂ (pointEvalRingHom S p) T ≠ 0 ∧
          ∀ w ∈ periodPoints2 φ T, (∑ j, (N i j).eval₂ (pointEvalRingHom S p) T * w f ^ (j : ℕ)) / (Q i).eval₂ (pointEvalRingHom S p) T =
            w (a i) / D.eval T := by
  rcases isEmpty_or_nonempty P with hP | hP
  · have hS : ∀ F : P → ℂ, F ∈ S := fun F => Subsingleton.elim 0 F ▸ S.zero_mem
    exact ⟨isEmptyElim, 0, 0, 0, fun _ => hS _, fun p => isEmptyElim p⟩
  have hk : 0 < 2 * g := by omega
  obtain ⟨u, hu₁, hu₂, -, hu⟩ := e.familySpan g (2 * g) (4 * g - 1) P S G C 0 0 hk le_rfl (by omega)
    (fun p => ⟨(hC p).1, (hC p).2.2⟩) hc (fun _ => S.zero_mem) fun _ => S.zero_mem
  obtain ⟨C₀, hV, hFamily⟩ := e.family g P S G C (fun p => ⟨(hC p).1, (hC p).2.2⟩) hc
  obtain rfl : C = fun p => C₀.map (pointEvalRingHom S p) := funext fun p => (hFamily p).symm
  let φ (p : P) : (C₀.map (pointEvalRingHom S p)).ring := ⟨_, f_mem_ring5 _ (2 * g)⟩
  let f (p : P) : (C₀.map (pointEvalRingHom S p)).ring := ⟨_, f_mem_ring5 _ (2 * g + 1)⟩
  have hU : ∀ p, IsPlaneModel2 (φ p) (f p) (u p) := fun p =>
    (hu p (φ p) (f p) (by simp [shift, φ]) (by simp [shift, f]) _).2 rfl
  let b : Fin (4 * g - 1) → S := fun i => ⟨_, hu₂ i⟩
  let D : S[X] := X ^ (4 * g - 1) + ∑ i, Polynomial.C (b i) * X ^ (i : ℕ)
  have hD : ∀ p, D.map (pointEvalRingHom S p) = monicPolyOfCoeffs (u p).2 := fun p => by
    simp only [D, monicPolyOfCoeffs, Polynomial.map_add, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C]
    rfl
  have hA := fun p => e.coordinates3.1 g _ (hC p).1
  have hrep : ∀ i p, ∃ a, RepresentsDifferential (φ p) a (D.map (pointEvalRingHom S p)) (gapDifferential (C₀.map (pointEvalRingHom S p)) i) := fun i p =>
    ((du _ g _ (φ p) (f p) _ (hA p) hk (hU p).1 (hU p).2.1).1 (etaOfScale_mem_forms hWeightNorm4 (hC p).1 i).2).1 _
      (hD p ▸ (hU p).2.2.2)
  choose a ha using hrep
  have hunit : IsUnit ((2 * g : ℕ) : S) := by
    rw [← map_natCast (algebraMap ℂ S)]
    exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 hk.ne')).map _
  have hinj : ∀ r, (∀ p, pointEvalRingHom S p r = 0) → r = 0 := fun r hr => Subtype.ext (_root_.funext hr)
  choose a₀ hmem hlift using fun i => exists_common_witt_numerator e.coordinateData3 hinj hV hunit D i φ (a i) (fun p => (hC p).2.1.1) (ha i)
  obtain ⟨c, -, hF⟩ := e.leadingCoefficients g (2 * g) (4 * g - 1) hk
  choose I Q N hQ using fun i => hF S C₀ _ _ (fun _ => a₀ i) hV (f_mem_ring5 _ _) (f_mem_ring5 _ _)
    (isMonicPole_f e.coordinateData3 hV le_rfl) (isMonicPole_f e.coordinateData3 hV (Nat.le_succ _)) fun _ => hmem i
  obtain ⟨E, hE⟩ := exists_fiber_separability_polynomial hk fun i => (⟨_, hu₁ i⟩ : S)
  refine ⟨u, E * D, fun i => Q i * D, fun i => N i ⟨0, hk⟩, hu₁, fun p => ?_⟩
  obtain ⟨hsep, hSpec⟩ := (e.equationData _ g _ (φ p) (f p) (hA p) hk (hU p).1 (hU p).2.1).2.2.2 _ (u p) (hU p).2.2.1
  have hE2 := fun T => hE (pointEvalRingHom S p) _ (u p) T rfl (hSpec T).2.1
  refine ⟨φ p, f p, fun i => a i p, _, hU p, fun i => ha i p, ?_, fun T hT => ?_⟩
  · obtain ⟨T, hT, hT'⟩ := (hsep.and
      ((monicPolyOfCoeffs (u p).2).finite_setOfPred_isRoot (monicPolynomial_monic _).ne_zero).compl_mem_cofinite).exists
    refine ⟨T, ?_⟩
    rw [eval₂_mul, ← eval_map (p := D), hD]
    exact mul_ne_zero ((hE2 T).2 hT) hT'
  · rw [eval₂_mul, mul_ne_zero_iff, hE2] at hT
    refine ⟨hT.1, fun i => ?_⟩
    obtain ⟨-, h0, hw⟩ := hQ i (pointEvalRingHom S p) (φ p) (f p) (fun _ => a i p) (u p) rfl rfl (fun _ => hlift i p) (hU p) T hT.1
    rw [eval₂_mul]
    refine ⟨mul_ne_zero h0 hT.2, fun w hw' => ?_⟩
    rw [← hw w hw', mul_div_mul_left _ _ h0, eval_map]

end ArithmeticCore.MilnorWood2.FiltrationDifferentials
