/- Reading edition
A parallel copy of the bounded definability closure results for parametric polynomial
families, including radical membership and divisibility criteria via zeros over
algebraically closed fields.
-/

import P.AdditionalResults.D.DynamicalHeightDescentFramework
import P.AdditionalResults.H.HypersurfaceModelStatementsGeneric
import P.AdditionalResults.C.ClosureOfBoundedPolynomialFamilies
import P.AdditionalResults.C.ClosureOfBoundedDefinablePredicates
set_option autoImplicit false

namespace ValuationHeights3.GradientModel
end ValuationHeights3.GradientModel
namespace DynamicalHeightDescent.GradientModel
open ValuationHeights3 ValuationHeights3.GradientModel
variable [HeightEliminationData]
open MvPolynomial DynamicalHeightDescent.M SupplementaryConsequences
open SupplementaryConsequences.C (polynomialFromCoefficients Definable3 FieldPredicate2 Place2)
open SupplementaryConsequences.C.Construction16 (bracket2 coefficientDescent_holds)
open Fintype (card)
attribute [local irreducible] SupplementaryConsequences.slotDegree
variable {α γ τ τ' : Type} {B a j k κ : ℕ} {p q : C.PolynomialFamilyOverFields α τ}

theorem bind_const_eq_const_eval {Ω : Type} [Field Ω] (x : τ → Ω) (P : MvPolynomial τ Ω) : bind₁ (fun t => (C (x t) : MvPolynomial Empty Ω)) P = C (eval x P) := by
  induction P using MvPolynomial.induction_on <;> simp [*]
theorem hDist7 (h : Place2 a p) (w : τ → α) : Definable3 (a * (1 + 2)) fun Ω _ c => eval (c ∘ w) (p Ω c) = 0 :=
  coefficientDescent_holds.iff (fun Ω _ c => by rw [bind_const_eq_const_eval, C_eq_zero]; rfl) (coefficientDescent_holds.zero (bracket2.bind h fun t => bracket2.par (τ := Empty) (w t)))
theorem down2 (h : Place2 a p) (w : τ → α) : Definable3 (a * (1 + 2) + card Empty + 2) fun Ω _ c => eval (c ∘ w) (p Ω c) ≠ 0 :=
  coefficientDescent_holds.iff (fun Ω _ c => by simp only [bind_const_eq_const_eval, eval_C, exists_const]; rfl) (coefficientDescent_holds.ne (bracket2.bind h fun t => bracket2.par (τ := Empty) (w t)))
theorem radius2 {Ω : Type} [Field Ω] [IsAlgClosed Ω] {χ R : MvPolynomial (Fin κ) Ω} (h : ¬ ∃ w, eval w χ = 0 ∧ eval w R ≠ 0) :
    R ∈ (Ideal.span {χ}).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := Ω), mem_vanishingIdeal_iff]
  exact fun x m => by_contra fun n => h ⟨x, m χ (Ideal.mem_span_singleton_self χ), n⟩
theorem coordWeight {Ω : Type} [Field Ω] [IsAlgClosed Ω] {χ R : MvPolynomial (Fin κ) Ω} (i : Irreducible χ) :
    χ ∣ R ↔ ¬ ∃ w, eval w χ = 0 ∧ eval w R ≠ 0 :=
  ⟨fun ⟨s, e⟩ ⟨w, u, v⟩ => v (by rw [e, map_mul, u, zero_mul]), fun h => Ideal.mem_span_singleton.1
    (((Ideal.span_singleton_prime i.ne_zero).2 i.prime).radical ▸ radius2 h)⟩
theorem nu2 {Ω : Type} [Field Ω] [IsAlgClosed Ω] {χ : MvPolynomial (Fin κ) Ω} : ¬ IsUnit χ ↔ ∃ w, eval w χ = 0 :=
  ⟨fun n => by_contra fun h => n (Ideal.span_singleton_eq_top.1 (Ideal.radical_eq_top.1 ((Ideal.eq_top_iff_one _).2
    (radius2 fun ⟨w, u, _⟩ => h ⟨w, u⟩)))), fun ⟨w, u⟩ h => (h.map (eval w)).ne_zero u⟩

def Q (a : ℕ) (p : C.PolynomialFamilyOverFields α τ) : Prop := ∀ (γ : Type) (ι : α → γ), Place2 a fun Ω _ c => p Ω (c ∘ ι)
theorem point2 [Fintype τ] (l : card τ + 2 ≤ a) (h : Q a p) (h' : Q a q) :
    Definable3 (20 * a) fun Ω _ c => ∃ w, eval w (p Ω c) = 0 ∧ eval w (q Ω c) ≠ 0 :=
  have := coefficientDescent_holds.ex (coefficientDescent_holds.and (hDist7 (h (α ⊕ τ) .inl) .inr) (down2 (h' (α ⊕ τ) .inl) .inr))
  coefficientDescent_holds.mono (by simp only [Fintype.card_empty]; omega) (coefficientDescent_holds.iff (fun _ _ _ => exists_congr fun _ => Iff.rfl) this)
theorem branchSelector [Fintype τ] [Fintype γ] {r : C.PolynomialFamilyOverFields γ τ} (l : card τ + 2 ≤ a) (l' : card γ ≤ a) (h : Q a p) (U : Q a r) :
    Definable3 (20 * a) fun Ω _ c => ∃ u v, p Ω c = r Ω u * r Ω v ∧ (∃ w, eval w (r Ω u) = 0) ∧ ∃ w, eval w (r Ω v) = 0 :=
  have U := U (α ⊕ (γ ⊕ γ) ⊕ τ ⊕ τ)
  have := coefficientDescent_holds.ex (coefficientDescent_holds.and (coefficientDescent_holds.zero (bracket2.sub (bracket2.mono (a.le_add_left a) (h _ .inl)) (bracket2.mul (U fun i => .inr (.inl (.inl i)))
    (U fun i => .inr (.inl (.inr i)))))) (coefficientDescent_holds.and (hDist7 (U fun i => .inr (.inl (.inl i))) fun i => .inr (.inr (.inl i)))
    (hDist7 (U fun i => .inr (.inl (.inr i))) fun i => .inr (.inr (.inr i)))))
  coefficientDescent_holds.mono (by simp only [Fintype.card_sum]; omega) (coefficientDescent_holds.iff (fun _ _ _ => ⟨fun ⟨_, e, x, y⟩ => ⟨_, _, sub_eq_zero.1 e, ⟨_, x⟩, _, y⟩,
    fun ⟨u, v, e, ⟨w, x⟩, w', y⟩ => ⟨Sum.elim (Sum.elim u v) (Sum.elim w w'), sub_eq_zero.2 e, x, y⟩⟩) this)
def G (B k : ℕ) (p : C.PolynomialFamilyOverFields α τ) : Prop := 4 ≤ B → Q (B ^ k) p
theorem scale2 (h : 4 ≤ B) (j k : ℕ) : B ^ j + B ^ k + 2 ≤ B ^ (j + k + 1) ∧ B ^ j * (B ^ k + 2) ≤ B ^ (j + k + 1) := by
  have u := Nat.one_le_pow j B (by omega)
  have v := Nat.one_le_pow k B (by omega)
  have w := Nat.mul_le_mul_left (B ^ j * B ^ k) h
  rw [pow_succ, pow_add]
  exact ⟨by nlinarith, by nlinarith⟩
theorem up (h : G B j p) (l : j ≤ k := by decide) : G B k p := fun b γ ι => bracket2.mono (Nat.pow_le_pow_right (by omega) l) (h b γ ι)
theorem coord3 (t : τ) : G (α := α) B 0 fun _ _ _ => X t := fun _ _ _ => bracket2.var t
theorem constant_parameter_polynomial (i : α) : G (τ := τ) B 0 fun _ _ c => C (c i) := fun _ _ ι => bracket2.par (ι i)
theorem one2 : G (α := α) (τ := τ) B 0 fun _ _ _ => 1 := fun _ _ _ => bracket2.mono zero_le_one bracket2.one
theorem mul (h : G B j p) (h' : G B k q) : G B (j + k + 1) fun Ω _ c => p Ω c * q Ω c := fun b γ ι =>
  bracket2.mono (le_trans (by omega) (scale2 b j k).1) (bracket2.mul (h b γ ι) (h' b γ ι))
theorem sub2 (h : G B j p) (h' : G B k q) : G B (j + k + 1) fun Ω _ c => p Ω c - q Ω c := fun b γ ι =>
  bracket2.mono (le_trans (by omega) (scale2 b j k).1) (bracket2.sub (bracket2.mono (Nat.le_add_right _ (B ^ k)) (h b γ ι)) (bracket2.mono (Nat.le_add_left _ _) (h' b γ ι)))
theorem sum2 {r : Fin a → C.PolynomialFamilyOverFields α τ} (l : a ≤ B) (h : ∀ i, G B k (r i)) : G B (k + 1 + 1) fun Ω _ c => ∑ i, r i Ω c := fun b γ ι =>
  bracket2.mono (le_trans (by rw [Fintype.card_fin, pow_one]; omega) (scale2 b k 1).1) (bracket2.sum fun i => h i b γ ι)
theorem compose_sum {r : τ → C.PolynomialFamilyOverFields α τ'} (h : G B j p) (h' : ∀ t, G B k (r t)) :
    G B (j + k + 1) fun Ω _ c => bind₁ (fun t => r t Ω c) (p Ω c) := fun b γ ι => bracket2.mono (scale2 b j k).2 (bracket2.bind (h b γ ι) fun t => h' t b γ ι)
theorem coordForm {N e : ℕ} (l : (e + 2) ^ (N + 2) ≤ B) (i : ExponentVector N e → α) : G B 1 fun _ _ c => polynomialFromCoefficients (c ∘ i) := fun _ _ ι =>
  bracket2.mono (l.trans (pow_one B).ge) (bracket2.place_polynomialFromCoefficients (ι ∘ i))
theorem complexity_dehomogenize {p : C.PolynomialFamilyOverFields α (Fin (κ + 1 + 1))} (h : G B k p) : G B (k + 0 + 1) fun Ω _ c => dehomogenize11 (p Ω c) :=
  compose_sum (k := 0) (r := fun t Ω _ _ => (Fin.cons 1 X : Fin (κ + 1 + 1) → MvPolynomial (Fin (κ + 1)) Ω) t) h (Fin.cases one2 fun t => coord3 t)
theorem complexity_block_projection {M δ : ℕ} (σ : TaggedSlotIndex M κ δ) (l : M + 1 ≤ B) {p : C.PolynomialFamilyOverFields (Fin σ.s) (Fin (κ + 1 + 1))} (h : G B k p) :
    G B (k + 3 + 1) fun Ω _ c => σ.π c (p Ω c) :=
  compose_sum (r := fun t Ω _ c => (Fin.cons (X (σ.e 0)) (Fin.cons (∑ i, C (c (σ.n i)) * X i) fun j => X (σ.e j.succ)) :
    Fin (κ + 1 + 1) → MvPolynomial (Fin (M + 1)) Ω) t) h
    (Fin.cases (up (coord3 _)) (Fin.cases (sum2 l fun i => mul (constant_parameter_polynomial (σ.n i)) (coord3 i)) fun _ => up (coord3 _)))

theorem presentation_conditions_lift_of_transfer (type_invariant_specialisation_transfer : TypeInvariantSpecialisationTransfer) (fr : AnalyticFrameCoordinates) : PresentationConditionsLift := by
  intro M κ δ σ K F _ _ _ _ _ _ g β b le ty hy
  have km : κ + 1 ≤ M + 1 := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding σ.e
  unfold TaggedSlotIndex.Le at le
  have sz : ∀ e N, e ≤ g → N ≤ g + 1 → (e + 2) ^ (N + 2) ≤ T 2 g := fun e N u v =>
    boostedConfig 2 0 ((Le.pairSub (le_trans (by omega) (exponent_le_slotDegree 0 _))).pow (Le.pairSub (le_trans (by omega) (exponent_le_slotDegree 0 _))))
  have tr : ∀ {a} {P : FieldPredicate2 (Fin σ.s)}, Definable3 a P → a ≤ 20 * T 2 g ^ 59 → (P K β ↔ P F b) := fun d l =>
    type_invariant_specialisation_transfer _ K F _ β b _ ⟨ty.1, fun R r => have e := T_comp_le (j := 8) (l.trans (boostedConfig (n := 11) 3 2 ((Le.discriminant_estimates_le_bound (a := 20)).mul ((Le.pairSub le_rfl).pow Le.discriminant_estimates_le_bound))))
      ty.2 R ⟨r.1.trans e, r.2.trans (Nat.pow_le_pow_right two_pos e)⟩⟩ d
  have hTowerGe : g + 65536 ≤ T 2 g := exponent_le_slotDegree 2 _
  generalize T 2 g = B at sz tr hTowerGe
  have hBGe : 4 ≤ B := by omega
  have Z : B ≤ B ^ 59 := Nat.le_self_pow (by omega) B
  have cf : card (Fin (κ + 1)) + 2 ≤ B ^ 59 := le_trans (by rw [Fintype.card_fin]; clear Z; omega) Z
  have hPowLeMul : B ^ 59 ≤ 20 * B ^ 59 := Nat.le_mul_of_pos_left _ (by decide)
  have sd := sz σ.d (κ + 1) (by omega) (by omega)
  have H := coordForm sd σ.h
  have A := fun i => coordForm sd (σ.a i)
  have Φ := fun i => coordForm (sz δ M (by omega) (by omega)) (σ.f i)
  have χ := up (k := 59) (complexity_dehomogenize H) (by decide) hBGe
  have nd : ∀ {R : C.PolynomialFamilyOverFields (Fin σ.s) (Fin (κ + 1))}, G B 59 R → ((∃ w, eval w (dehomogenize11 (σ.H β)) = 0 ∧ eval w (R K β) ≠ 0) ↔
      ∃ w, eval w (dehomogenize11 (σ.H b)) = 0 ∧ eval w (R F b) ≠ 0) := fun h =>
    have := tr (point2 cf χ (h hBGe)) le_rfl; this
  have dehomogenization_irreducible : Irreducible (dehomogenize11 (σ.H β)) := by
    have z := mt (tr (coefficientDescent_holds.zero (χ _ id)) hPowLeMul).1 hy.dehomogenization_irreducible.ne_zero
    refine ⟨nu2.2 (((nd (up one2)).2 ((nu2.1 hy.dehomogenization_irreducible.1).imp fun w h => ⟨h, by simp⟩)).imp fun w h => h.1), fun u v e => by_contra fun n => ?_⟩
    have dg := ((fr K κ σ.d).2.2.2 (β ∘ σ.h)).1
    obtain ⟨u, rfl⟩ := (fr K κ σ.d).2.2.1 u ((totalDegree_le_of_dvd_of_isDomain ⟨v, e⟩ z).trans dg)
    obtain ⟨v, rfl⟩ := (fr K κ σ.d).2.2.1 v ((totalDegree_le_of_dvd_of_isDomain ⟨_, e.trans (mul_comm _ _)⟩ z).trans dg)
    have c : (σ.d + 1) ^ (κ + 1 + 1) ≤ B := ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))).trans sd
    obtain ⟨x, y, hXMem, y2, hYSpec⟩ := (tr (branchSelector cf (le_trans (by simpa only [Fintype.card_fun, Fintype.card_fin] using c) Z) χ
      (up (k := 59) (complexity_dehomogenize (coordForm sd id)) (by decide) hBGe)) le_rfl).1 ⟨u, v, e, nu2.1 (not_or.1 n).1, nu2.1 (not_or.1 n).2⟩
    exact (hy.dehomogenization_irreducible.isUnit_or_isUnit hXMem).elim (nu2.2 y2) (nu2.2 hYSpec)
  have hDvdIff : ∀ {R : C.PolynomialFamilyOverFields (Fin σ.s) (Fin (κ + 1))}, G B 59 R → (dehomogenize11 (σ.H β) ∣ R K β ↔ dehomogenize11 (σ.H b) ∣ R F b) := fun h =>
    (coordWeight dehomogenization_irreducible).trans ((not_congr (nd h)).trans (coordWeight hy.dehomogenization_irreducible).symm)
  have hMemIff : ∀ {R : C.PolynomialFamilyOverFields (Fin σ.s) (Fin (M + 1))}, G B 50 R → (σ.IsMember2 β (R K β) ↔ σ.IsMember2 b (R F b)) := fun h =>
    hDvdIff (up (compose_sum h fun i => complexity_dehomogenize (A i)))
  have π := fun i => complexity_block_projection σ (by omega) (A i)
  have o : β (σ.h σ.μ) = 1 := by
    simpa [sub_eq_zero, hy.one] using tr (hDist7 (τ := Empty) (bracket2.sub (bracket2.par (σ.h σ.μ)) (bracket2.mono zero_le_one bracket2.one)) Empty.elim)
      (le_trans (le_trans (by decide) ((Nat.le_add_left 65536 g).trans hTowerGe)) (Z.trans hPowLeMul))
  have hPowGen : ∀ i : Fin (M + 1), G (α := Fin σ.s) B 1 fun _ _ _ => X i ^ (σ.t + δ) := fun i _ _ _ =>
    bracket2.mono (by rw [pow_one]; omega) (bracket2.pow _ (bracket2.var i))
  exact ⟨o, dehomogenization_irreducible, mt (hMemIff (up (coord3 _))).1 hy.del, fun j => (hDvdIff (up (sub2 (complexity_dehomogenize (A _)) (mul (complexity_dehomogenize (A _)) (coord3 _))))).2 (hy.boundedPolyCount_bound j),
    (hMemIff (up (compose_sum (complexity_block_projection σ (by omega) H) Φ))).2 hy.on, fun i => (hMemIff (up (compose_sum (sub2 (mul (π i) (coord3 _)) (mul (π _) (coord3 i))) Φ))).2 (hy.eq i),
    mt (hMemIff (up (compose_sum (mul (coord3 _) (π _)) Φ))).1 hy.off, fun i => (hMemIff (up (sub2 (hPowGen i) (sum2 (by omega) fun l =>
      mul (coordForm (sz σ.t M (by omega) (by omega)) (σ.c i l)) (Φ l))))).2 (hy.bounded_integral_coefficient_space i)⟩

end DynamicalHeightDescent.GradientModel
