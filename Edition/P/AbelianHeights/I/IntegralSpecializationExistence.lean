/- Reading edition
Shows roots of monic integral polynomials are integral and evaluations of integral
polynomials stay integral, then constructs an evaluation homomorphism from the chart ring
with integral values at a specialization point.
-/

module
public import P.AbelianHeights.D.DerivationChartComponentStatements
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Valuation.Integral
public import Mathlib.RingTheory.Polynomial.Subring
public import Mathlib.RingTheory.Localization.Away.Basic

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Neron2.derivationChartImpliesScaled
open NumberField IsDedekindDomain Polynomial

namespace integralSpecializationExists

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

theorem valuation_le_one_of_monic_root4 {f : L[X]} (hf : f.Monic)
    (hc : ∀ n, w.valuation L (f.coeff n) ≤ 1) {y : L} (hy : f.eval y = 0) :
    w.valuation L y ≤ 1 := by
  let T := (w.valuation L).integer
  have hT : (↑f.coeffs : Set L) ⊆ T := fun c hc' => by
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc'
    exact hc n
  have hint : IsIntegral T y := ⟨f.toSubring T hT, (monic_toSubring _ _ _).2 hf, by
    rw [Polynomial.eval₂_eq_eval_map]
    change ((f.toSubring T hT).map T.subtype).eval y = 0
    rw [map_toSubring]; exact hy⟩
  exact (Valuation.integer.integers (w.valuation L)).mem_of_integral hint

theorem valuation_eval_le_one {g : ℕ} {f : MvPolynomial (Fin g) L}
    (hf : ∀ d, w.valuation L (f.coeff d) ≤ 1) {x : Fin g → L} (hx : ∀ i, w.valuation L (x i) ≤ 1) :
    w.valuation L (MvPolynomial.eval x f) ≤ 1 :=
  MvPolynomial.eval_mem (s := (w.valuation L).integer) (fun d _ => hf d) hx

end integralSpecializationExists

open integralSpecializationExists in
public theorem integral_specialization_holds : integralSpecializationExists := by
  intro L K _ _ _ _ g m w u h b P u₀ hu _ hUData hHEvalNe hP
  have h0 : h ≠ 0 := by rintro rfl; simp at hHEvalNe
  have hs0 : MvPolynomial.aeval u h ≠ 0 := fun e => h0 ((algebraicIndependent_iff.1 hu) h e)
  have he0 : MvPolynomial.eval u₀ h ≠ 0 := fun e => by simp [e] at hHEvalNe
  let A := Localization.Away h
  let μ : A →+* K := IsLocalization.Away.lift h (g := (MvPolynomial.aeval u).toRingHom)
    (isUnit_iff_ne_zero.2 hs0)
  let ρ : A →+* L := IsLocalization.Away.lift h (g := MvPolynomial.eval u₀) (isUnit_iff_ne_zero.2 he0)
  have hμ : ∀ f, μ (algebraMap _ A f) = MvPolynomial.aeval u f := IsLocalization.Away.lift_eq h _
  have hρ : ∀ f, ρ (algebraMap _ A f) = MvPolynomial.eval u₀ f := IsLocalization.Away.lift_eq h _
  have hInj17 : Function.Injective μ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨⟨f, t⟩, rfl⟩ := IsLocalization.mk'_surjective (S := A) (Submonoid.powers h) a
    dsimp only at ha ⊢
    have e := congrArg μ (IsLocalization.mk'_spec A f t)
    rw [map_mul, ha, zero_mul, hμ] at e
    rw [(algebraicIndependent_iff.1 hu) f e.symm, IsLocalization.mk'_zero]
  have hinv : μ (IsLocalization.Away.invSelf (S := A) h) = (MvPolynomial.aeval u h)⁻¹ := by
    have e := congrArg μ (IsLocalization.Away.mul_invSelf (S := A) h)
    rw [map_mul, map_one, hμ] at e
    exact (inv_eq_of_mul_eq_one_right e).symm
  have hRhoInv : ρ (IsLocalization.Away.invSelf (S := A) h) = (MvPolynomial.eval u₀ h)⁻¹ := by
    have e := congrArg ρ (IsLocalization.Away.mul_invSelf (S := A) h)
    rw [map_mul, map_one, hρ] at e
    exact (inv_eq_of_mul_eq_one_right e).symm
  letI : Algebra A K := μ.toAlgebra
  let B : Subalgebra A K := Algebra.adjoin A (Set.range b)
  have hc : (algebraMap A K).comp (algebraMap (MvPolynomial (Fin g) L) A) =
      (MvPolynomial.aeval u).toRingHom := RingHom.ext hμ
  have hIntegral : ∀ k, IsIntegral A (b k) := fun k => ⟨(P k).map (algebraMap _ A), (hP k).1.map _, by
    rw [Polynomial.eval₂_map, hc, ← Polynomial.eval_map]; exact (hP k).2.2.1⟩
  haveI : Algebra.IsIntegral A B := Algebra.IsIntegral.adjoin (by rintro _ ⟨k, rfl⟩; exact hIntegral k)
  haveI : (RingHom.ker ρ).IsPrime := RingHom.ker_isPrime ρ
  obtain ⟨Q, -, hQ, hQComap⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (R := A) (S := B)
    (RingHom.ker ρ) ⊥ (by
      intro a ha
      change algebraMap A B a ∈ (⊥ : Ideal B) at ha
      rw [Ideal.mem_bot] at ha
      have e : μ a = 0 := congrArg Subtype.val ha
      rw [hInj17 (e.trans μ.map_zero.symm)]; exact zero_mem _)
  have hp : Q.comap (algebraMap A B) = RingHom.ker ρ := hQComap
  let j : A ⧸ Q.comap (algebraMap A B) →+* L :=
    Ideal.Quotient.lift _ ρ (fun a ha => (RingHom.mem_ker).1 (hp ▸ ha))
  have hj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.lift_mk] at hx
    rw [Ideal.Quotient.eq_zero_iff_mem, hp]; exact hx
  let Ω := AlgebraicClosure L
  letI : Algebra (A ⧸ Q.comap (algebraMap A B)) Ω := ((algebraMap L Ω).comp j).toAlgebra
  haveI : Module.IsTorsionFree (A ⧸ Q.comap (algebraMap A B)) Ω :=
    Module.isTorsionFree_iff_algebraMap_injective.2 ((algebraMap L Ω).injective.comp hj)
  haveI : (Q.comap (algebraMap A B)).IsPrime := Ideal.comap_isPrime _ _
  haveI : IsDomain (A ⧸ Q.comap (algebraMap A B)) := Ideal.Quotient.isDomain _
  haveI : IsDomain (B ⧸ Q) := Ideal.Quotient.isDomain _
  letI iq : Algebra (A ⧸ Q.comap (algebraMap A B)) (B ⧸ Q) := Ideal.quotientAlgebra
  letI : Module (A ⧸ Q.comap (algebraMap A B)) (B ⧸ Q) := iq.toModule
  haveI : Algebra.IsIntegral (A ⧸ Q.comap (algebraMap A B)) (B ⧸ Q) := Algebra.IsIntegral.quotient
  haveI : Algebra.IsAlgebraic (A ⧸ Q.comap (algebraMap A B)) (B ⧸ Q) :=
    Algebra.IsIntegral.isAlgebraic
  haveI : Module.IsTorsionFree (A ⧸ Q.comap (algebraMap A B)) (B ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 Ideal.algebraMap_quotient_injective
  let φ : (B ⧸ Q) →ₐ[A ⧸ Q.comap (algebraMap A B)] Ω := IsAlgClosed.lift
  let quotHom : B →+* Ω := φ.toRingHom.comp (Ideal.Quotient.mk Q)
  have hCompat : ∀ a, quotHom (algebraMap A B a) = algebraMap L Ω (ρ a) := fun a => by
    have e : Ideal.Quotient.mk Q (algebraMap A B a) =
        algebraMap (A ⧸ Q.comap (algebraMap A B)) (B ⧸ Q) (Ideal.Quotient.mk _ a) := rfl
    change φ (Ideal.Quotient.mk Q (algebraMap A B a)) = _
    rw [e, AlgHom.commutes]
    rfl
  have key : ∀ (f : (MvPolynomial (Fin g) L)[X]) (x : B),
      quotHom ((f.map ((algebraMap A B).comp (algebraMap _ A))).eval x) =
        (f.map ((algebraMap L Ω).comp (MvPolynomial.eval u₀))).eval (quotHom x) := by
    intro f x
    have e : quotHom.comp ((algebraMap A B).comp (algebraMap _ A)) =
        (algebraMap L Ω).comp (MvPolynomial.eval u₀) :=
      RingHom.ext fun f => by simp only [RingHom.comp_apply, hCompat, hρ]
    rw [Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂, e]
  have hBMem : ∀ k, b k ∈ B := fun k => Algebra.subset_adjoin ⟨k, rfl⟩
  have hEvalZero : ∀ k, ((P k).map ((algebraMap A B).comp (algebraMap _ A))).eval ⟨b k, hBMem k⟩ = 0 := by
    intro k
    apply Subtype.val_injective
    change B.val.toRingHom _ = B.val.toRingHom 0
    rw [map_zero, Polynomial.eval_map, Polynomial.hom_eval₂]
    have e : B.val.toRingHom.comp ((algebraMap A B).comp (algebraMap _ A)) =
        (MvPolynomial.aeval u).toRingHom := RingHom.ext hμ
    rw [e, ← Polynomial.eval_map]; exact (hP k).2.2.1
  have hrange : ∀ x : B, quotHom x ∈ (algebraMap L Ω).range := by
    rintro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      have hz := key (P k) ⟨b k, hBMem k⟩
      rw [hEvalZero k, map_zero] at hz
      exact ((hP k).2.2.2).mem_range_of_isRoot ((hP k).1.map _).ne_zero
        (by rw [Polynomial.IsRoot, Polynomial.map_map]; exact hz.symm)
    | algebraMap a => exact ⟨ρ a, (hCompat a).symm⟩
    | add x y hx hy ihx ihy =>
      change quotHom (⟨x, hx⟩ + ⟨y, hy⟩) ∈ _
      rw [map_add]; exact add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      change quotHom (⟨x, hx⟩ * ⟨y, hy⟩) ∈ _
      rw [map_mul]; exact mul_mem ihx ihy
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun (algebraMap L Ω).injective)
  let E : B →+* L := e.symm.toRingHom.comp (quotHom.codRestrict _ hrange)
  have hE : ∀ x, algebraMap L Ω (E x) = quotHom x := fun x =>
    congrArg Subtype.val (e.apply_symm_apply (quotHom.codRestrict _ hrange x))
  have hEq : ∀ a (x : B), (x : K) = μ a → E x = ρ a := fun a x hx =>
    (algebraMap L Ω).injective (by rw [hE, ← hCompat]; congr 1; exact Subtype.ext hx)
  have hle : chartRing4 w u (MvPolynomial.aeval u h) b ≤ B.toSubring := by
    refine Subring.closure_le.2 ?_
    rintro x (((⟨c, -, rfl⟩ | ⟨i, rfl⟩) | rfl) | ⟨k, rfl⟩)
    · have h1 := B.algebraMap_mem (algebraMap (MvPolynomial (Fin g) L) A (MvPolynomial.C c))
      change μ _ ∈ B at h1
      rwa [hμ, MvPolynomial.aeval_C] at h1
    · have h1 := B.algebraMap_mem (algebraMap (MvPolynomial (Fin g) L) A (MvPolynomial.X i))
      change μ _ ∈ B at h1
      rwa [hμ, MvPolynomial.aeval_X] at h1
    · have h1 := B.algebraMap_mem (IsLocalization.Away.invSelf (S := A) h)
      change μ _ ∈ B at h1
      rwa [hinv] at h1
    · exact hBMem k
  let ev : chartRing4 w u (MvPolynomial.aeval u h) b →+* L := E.comp (Subring.inclusion hle)
  refine ⟨ev, fun c _ hc => ?_, fun i hi => ?_, ?_⟩
  · refine (hEq (algebraMap (MvPolynomial (Fin g) L) A (MvPolynomial.C c)) _ ?_).trans (by rw [hρ, MvPolynomial.eval_C])
    change algebraMap L K c = μ _
    rw [hμ, MvPolynomial.aeval_C]
  · refine (hEq (algebraMap (MvPolynomial (Fin g) L) A (MvPolynomial.X i)) _ ?_).trans (by rw [hρ, MvPolynomial.eval_X])
    change u i = μ _
    rw [hμ, MvPolynomial.aeval_X]
  · rintro ⟨x, hx⟩
    refine Subring.closure_induction
      (p := fun x hx => w.valuation L (ev ⟨x, hx⟩) ≤ 1) ?_ ?_ ?_ ?_ ?_ ?_ hx
    · intro x hx'
      rcases hx' with (((⟨c, hc1, rfl⟩ | ⟨i, rfl⟩) | rfl) | ⟨k, rfl⟩)
      · refine le_of_eq_of_le (congrArg _ (hEq (algebraMap (MvPolynomial (Fin g) L) A (MvPolynomial.C c)) _ ?_)) ?_
        · change algebraMap L K c = μ _
          rw [hμ, MvPolynomial.aeval_C]
        · rwa [hρ, MvPolynomial.eval_C]
      · refine le_of_eq_of_le (congrArg _ (hEq (algebraMap (MvPolynomial (Fin g) L) A (MvPolynomial.X i)) _ ?_)) ?_
        · change u i = μ _
          rw [hμ, MvPolynomial.aeval_X]
        · rw [hρ, MvPolynomial.eval_X]; exact hUData i
      · refine le_of_eq_of_le (congrArg _ (hEq (IsLocalization.Away.invSelf (S := A) h) _ ?_)) ?_
        · exact hinv.symm
        · rw [hRhoInv, map_inv₀, hHEvalNe, inv_one]
      · change w.valuation L (E ⟨b k, hBMem k⟩) ≤ 1
        have hz := key (P k) ⟨b k, hBMem k⟩
        rw [hEvalZero k, map_zero, ← hE, ← Polynomial.map_map, Polynomial.eval_map,
          Polynomial.eval₂_hom] at hz
        refine valuation_le_one_of_monic_root4 w ((hP k).1.map _) (fun n => ?_)
          ((algebraMap L Ω).injective (hz.symm.trans (map_zero _).symm))
        rw [Polynomial.coeff_map]
        exact valuation_eval_le_one w (fun d => (hP k).2.1 n d) hUData
    · change w.valuation L (ev 0) ≤ 1
      rw [map_zero, map_zero]; exact zero_le'
    · change w.valuation L (ev 1) ≤ 1
      rw [map_one, map_one]
    · intro x y hx hy ihx ihy
      change w.valuation L (ev (⟨x, hx⟩ + ⟨y, hy⟩)) ≤ 1
      rw [map_add]; exact (Valuation.map_add _ _ _).trans (max_le ihx ihy)
    · intro x hx ih
      change w.valuation L (ev (-⟨x, hx⟩)) ≤ 1
      rw [map_neg, Valuation.map_neg]; exact ih
    · intro x y hx hy ihx ihy
      change w.valuation L (ev (⟨x, hx⟩ * ⟨y, hy⟩)) ≤ 1
      rw [map_mul, map_mul]; exact mul_le_one' ihx ihy

end ArithmeticCore.AbelianHeights2.Neron2.derivationChartImpliesScaled
