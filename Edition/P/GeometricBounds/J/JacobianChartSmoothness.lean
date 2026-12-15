/- Reading edition
Translates bivariate polynomials into iterated univariate ones, then proves localizing the
ring at the derivative of a monic pole relation yields a smooth algebra.
-/

import P.GeometricBounds.P.PlaneCurveHeightReductionFramework

noncomputable section

open scoped LaurentSeries
open Polynomial

namespace ArithmeticCore.MilnorWood2.PlaneCurveHeights.Expansion2.SmoothnessOfNormalFiltration.SmoothnessProof
open Genus2 Genus2.LaurentFiltrations

variable {R : Type} [CommRing R]

private def toIterated : MvPolynomial (Fin 2) R →ₐ[R] R[X][X] := MvPolynomial.aeval ![C X, X]

private def fromIterated : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private theorem to_iterated_from_iterated2 (p : R[X][X]) : toIterated (fromIterated p) = p := by
  have h : (toIterated.toRingHom.comp fromIterated : R[X][X] →+* R[X][X]) = RingHom.id _ := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
    · ext r
      simp [fromIterated, toIterated, Polynomial.algebraMap_apply]
    · simp [fromIterated, toIterated]
    · simp [fromIterated, toIterated]
  exact RingHom.congr_fun h p

private theorem to_iter_poly_pderiv (G : MvPolynomial (Fin 2) R) :
    toIterated (MvPolynomial.pderiv 1 G) = derivative (toIterated G) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [toIterated, Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul, derivative_mul, hp]
    fin_cases n <;> simp [toIterated, MvPolynomial.pderiv_X] <;> ring

private theorem eval_to_iter_poly {T : Type} [CommRing T] [Algebra R T] (y z : T) (G : MvPolynomial (Fin 2) R) :
    eval₂ (eval₂RingHom (algebraMap R T) y) z (toIterated G) = MvPolynomial.aeval ![y, z] G := by
  have h : ((eval₂RingHom (eval₂RingHom (algebraMap R T) y) z).comp toIterated.toRingHom :
      MvPolynomial (Fin 2) R →+* T) = (MvPolynomial.aeval ![y, z]).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [toIterated, Polynomial.algebraMap_apply]
    · fin_cases i <;> simp [toIterated]
  exact RingHom.congr_fun h G

private theorem aeval_from_iter_poly {T : Type} [CommRing T] [Algebra R T] (y z : T) (p : R[X][X]) :
    MvPolynomial.aeval ![y, z] (fromIterated p) = eval₂ (eval₂RingHom (algebraMap R T) y) z p := by
  have h : ((MvPolynomial.aeval ![y, z]).toRingHom.comp fromIterated : R[X][X] →+* T) =
      eval₂RingHom (eval₂RingHom (algebraMap R T) y) z := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
    · ext r
      simp [fromIterated]
    · simp [fromIterated]
    · simp [fromIterated]
  exact RingHom.congr_fun h p

private theorem to_iterated_monomial (m : Fin 2 →₀ ℕ) (c : R) :
    toIterated (MvPolynomial.monomial m c) = C (C c * X ^ (m 0)) * X ^ (m 1) := by
  simp only [toIterated, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_apply, C_mul, C_pow,
    Algebra.algebraMap_self, RingHom.id_apply]
  ring

private theorem to_iter_poly_monic {a b : ℕ} (ha : 0 < a) {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R}
    (hF : IsMonicPairRelation a b y z F) : (toIterated F).Monic := by
  classical
  obtain ⟨G, hG⟩ : ∃ G, G = F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b := ⟨_, rfl⟩
  have hFG : F = MvPolynomial.X 1 ^ a + (G - MvPolynomial.X 0 ^ b) := by rw [hG]; ring
  have hDegreeLt : (toIterated G).degree < a := by
    rw [G.as_sum, map_sum]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 ?_)
    intro m hm
    have hw := hF.2 m (hG ▸ hm)
    have hm1 : m 1 < a := by
      by_contra h
      push Not at h
      have : a * b ≤ m 1 * b := Nat.mul_le_mul_right _ h
      omega
    rw [to_iterated_monomial]
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by exact_mod_cast hm1)
  have hMonoDegLt : (toIterated (MvPolynomial.X 0 ^ b : MvPolynomial (Fin 2) R)).degree < a := by
    have : toIterated (MvPolynomial.X 0 ^ b : MvPolynomial (Fin 2) R) = C (X ^ b) := by simp [toIterated, C_pow]
    rw [this]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast ha)
  have hX1 : toIterated (MvPolynomial.X 1 ^ a : MvPolynomial (Fin 2) R) = X ^ a := by
    simp [toIterated]
  rw [hFG, map_add, map_sub, hX1]
  exact monic_X_pow_add (lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hDegreeLt hMonoDegLt))

private theorem smooth_of_subsingleton (T : Type) [CommRing T] [Algebra R T] [Subsingleton T] :
    Algebra.Smooth R T := by
  rw [← RingHom.smooth_algebraMap]
  let ψ : Localization.Away (0 : R) →+* T :=
    IsLocalization.Away.lift (0 : R) (g := algebraMap R T) (isUnit_of_subsingleton _)
  have hψ : Function.Bijective ψ := by
    have : Subsingleton (Localization.Away (0 : R)) :=
      IsLocalization.subsingleton (M := Submonoid.powers (0 : R)) ⟨1, pow_one _⟩
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun t => ⟨0, Subsingleton.elim _ _⟩⟩
  have h : algebraMap R T = ψ.comp (algebraMap R (Localization.Away (0 : R))) :=
    RingHom.ext fun _ => Subsingleton.elim _ _
  rw [h]
  exact (RingHom.Smooth.holdsForLocalizationAway _ (0 : R)).comp (RingHom.Smooth.of_bijective hψ)

set_option maxHeartbeats 800000 in
theorem smooth_localization_away_jacobian (hS : FiltrationProperties) [IsDomain R] {g : ℕ} {D : SaturatedFiltration R g} {a b : ℕ} (ha : 0 < a)
    (hb : 0 < b) (hab : a.Coprime b) {y z : R⸨X⸩} (hy : y ∈ D.ring) (hz : z ∈ D.ring) (hyMonicPole : IsMonicPole a y)
    (hzMonicPole : IsMonicPole b z) {F : MvPolynomial (Fin 2) R} (hF : IsMonicPairRelation a b y z F)
    (hDerivMulMem : ∀ x ∈ D.ring, MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 F) * x ∈
      Algebra.adjoin R ({y, z} : Set R⸨X⸩)) :
    Algebra.Smooth R (Localization.Away
      (MvPolynomial.aeval ![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] (MvPolynomial.pderiv 1 F))) := by
  classical
  set P : D.ring := MvPolynomial.aeval ![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] (MvPolynomial.pderiv 1 F) with hPEq
  have hcoe : ∀ G : MvPolynomial (Fin 2) R,
      ((MvPolynomial.aeval ![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] G : D.ring) : R⸨X⸩) = MvPolynomial.aeval ![y, z] G := by
    intro G
    have hPairEval : (fun i => D.ring.val (![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] i)) = ![y, z] := by
      funext i
      fin_cases i <;> rfl
    change D.ring.val _ = _
    rw [MvPolynomial.comp_aeval_apply, hPairEval]
  by_cases hP0 : P = 0
  · have : Subsingleton (Localization.Away P) :=
      IsLocalization.subsingleton (M := Submonoid.powers P) ⟨1, by simp [hP0]⟩
    exact smooth_of_subsingleton _
  set T := Localization.Away P
  set yImage : T := algebraMap D.ring T ⟨y, hy⟩
  set zImage : T := algebraMap D.ring T ⟨z, hz⟩
  let _ : Algebra R[X] T := (eval₂RingHom (algebraMap R T) yImage).toAlgebra
  have hST : algebraMap R[X] T = eval₂RingHom (algebraMap R T) yImage := rfl
  have : IsScalarTower R R[X] T := IsScalarTower.of_algebraMap_eq fun r => by
    rw [hST, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, coe_eval₂RingHom, eval₂_C]
  let ev : R[X][X] →+* D.ring := eval₂RingHom (eval₂RingHom (algebraMap R D.ring) ⟨y, hy⟩) ⟨z, hz⟩
  have hcomp : (algebraMap D.ring T).comp (eval₂RingHom (algebraMap R D.ring) ⟨y, hy⟩) = algebraMap R[X] T := by
    refine Polynomial.ringHom_ext' ?_ ?_
    · ext r
      simp [hST, ← IsScalarTower.algebraMap_apply]
    · simp [hST, yImage]
  have key : ∀ p : R[X][X], aeval zImage p = algebraMap D.ring T (ev p) := by
    intro p
    rw [aeval_def, ← hcomp]
    exact (Polynomial.hom_eval₂ p _ _ _).symm
  have hEvEq : ∀ G : MvPolynomial (Fin 2) R, ev (toIterated G) = MvPolynomial.aeval ![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] G :=
    fun G => eval_to_iter_poly _ _ G
  let etalePair : StandardEtalePair R[X] :=
    { f := toIterated F, monic_f := to_iter_poly_monic ha hF, g := derivative (toIterated F), cond := ⟨1, 0, 1, by ring⟩ }
  have hEvalG : aeval zImage etalePair.g = algebraMap D.ring T P := by
    change aeval zImage (derivative (toIterated F)) = _
    rw [key, ← to_iter_poly_pderiv, hEvEq]
  have hHasMap : etalePair.HasMap zImage := by
    refine ⟨?_, ?_⟩
    · change aeval zImage (toIterated F) = 0
      rw [key, hEvEq]
      have h0 : MvPolynomial.aeval ![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] F = 0 := Subtype.ext (by rw [hcoe]; exact hF.1)
      rw [h0, map_zero]
    · rw [hEvalG]
      exact IsLocalization.Away.algebraMap_isUnit P
  let φ := etalePair.lift zImage hHasMap
  have hAlgebraMapInjective2 : Function.Injective (algebraMap D.ring T) :=
    IsLocalization.injective T (powers_le_nonZeroDivisors_of_noZeroDivisors hP0)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    let etalePresentation : StandardEtalePresentation R[X] etalePair.Ring :=
      { P := etalePair, x := etalePair.X, hasMap := etalePair.hasMap_X, lift_bijective := by
          rw [etalePair.lift_X_left]
          exact Function.bijective_id }
    obtain ⟨p, n, hpn⟩ := etalePresentation.exists_mul_aeval_x_g_pow_eq_aeval_x w
    have h1 : aeval zImage p = 0 := by
      have := congrArg φ hpn
      rw [map_mul, hw, zero_mul, ← Polynomial.aeval_algHom_apply] at this
      have hx : φ etalePresentation.x = zImage := etalePair.lift_X zImage hHasMap
      rw [hx] at this
      exact this.symm
    rw [key] at h1
    have h2 : ev p = 0 := hAlgebraMapInjective2 (by rw [h1, map_zero])
    have h3 : MvPolynomial.aeval ![y, z] (fromIterated p) = 0 := by
      rw [← hcoe, aeval_from_iter_poly]
      exact congrArg Subtype.val h2
    have h4 : toIterated F ∣ p := by
      have := (hS.relation R a b y z ha hb hab hyMonicPole hzMonicPole).2.2.1 F (fromIterated p) hF h3
      simpa [to_iterated_from_iterated2] using map_dvd toIterated this
    obtain ⟨c, rfl⟩ := h4
    have h5 : aeval etalePair.X (toIterated F * c) = 0 := by
      rw [map_mul]
      have : aeval etalePair.X etalePair.f = 0 := etalePair.hasMap_X.1
      rw [show etalePair.f = toIterated F from rfl] at this
      rw [this, zero_mul]
    have hPowZero : w * aeval etalePair.X etalePair.g ^ n = 0 := by rw [show etalePresentation.g = etalePair.g from rfl, show etalePresentation.x = etalePair.X from rfl] at hpn; rw [hpn, h5]
    exact ((etalePair.hasMap_X.2.pow n).mul_left_eq_zero).1 hPowZero
  have hsurj : Function.Surjective φ := by
    have hAB : Algebra.adjoin R ({y, z} : Set R⸨X⸩) ≤ D.ring :=
      Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨hy, Set.singleton_subset_iff.2 hz⟩)
    have hA : ∀ c (hc : c ∈ Algebra.adjoin R ({y, z} : Set R⸨X⸩)),
        algebraMap D.ring T ⟨c, hAB hc⟩ ∈ φ.range := by
      intro c hc
      induction hc using Algebra.adjoin_induction with
      | mem c hc =>
        rcases hc with rfl | rfl
        · exact ⟨algebraMap R[X] etalePair.Ring X, (φ.commutes X).trans (by rw [hST, coe_eval₂RingHom, eval₂_X])⟩
        · exact ⟨etalePair.X, etalePair.lift_X zImage hHasMap⟩
      | algebraMap r =>
        refine ⟨algebraMap R[X] etalePair.Ring (C r), (φ.commutes (C r)).trans ?_⟩
        rw [hST, coe_eval₂RingHom, eval₂_C, IsScalarTower.algebraMap_apply R D.ring T]
        rfl
      | add c d hc hd hInduction hIH =>
        have : (⟨c + d, hAB (add_mem hc hd)⟩ : D.ring) = ⟨c, hAB hc⟩ + ⟨d, hAB hd⟩ := rfl
        rw [this, map_add]
        exact add_mem hInduction hIH
      | mul c d hc hd hInduction hIH =>
        have : (⟨c * d, hAB (mul_mem hc hd)⟩ : D.ring) = ⟨c, hAB hc⟩ * ⟨d, hAB hd⟩ := rfl
        rw [this, map_mul]
        exact mul_mem hInduction hIH
    obtain ⟨L, hL⟩ : ∃ L, algebraMap D.ring T P * L = 1 ∧ L ∈ φ.range := by
      refine ⟨φ ↑etalePair.hasMap_X.2.unit⁻¹, ?_, ⟨_, rfl⟩⟩
      rw [← hEvalG]
      have hx : φ etalePair.X = zImage := etalePair.lift_X zImage hHasMap
      rw [← hx, Polynomial.aeval_algHom_apply, ← map_mul, IsUnit.mul_val_inv, map_one]
    have hb' : ∀ x : D.ring, algebraMap D.ring T x ∈ φ.range := by
      intro x
      have hx := hDerivMulMem x x.2
      have hPx : (⟨_, hAB hx⟩ : D.ring) = P * x :=
        Subtype.ext (by rw [Subalgebra.coe_mul, hPEq, hcoe])
      have h1 := hA _ hx
      rw [hPx] at h1
      have : algebraMap D.ring T x = algebraMap D.ring T (P * x) * L := by
        rw [map_mul, mul_comm (algebraMap D.ring T P), mul_assoc, hL.1, mul_one]
      rw [this]
      exact mul_mem h1 hL.2
    intro t
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers P) t
    obtain ⟨n, hn⟩ := s.2
    have : IsLocalization.mk' T x s = algebraMap D.ring T x * L ^ n := by
      rw [IsLocalization.mk'_eq_iff_eq_mul, ← hn, mul_assoc, map_pow, ← mul_pow, mul_comm L, hL.1, one_pow,
        mul_one]
    change ∃ a, φ a = IsLocalization.mk' T x s
    rw [this]
    exact mul_mem (hb' x) (pow_mem hL.2 n)
  have e : etalePair.Ring ≃ₐ[R[X]] T := AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩
  have : Algebra.Smooth R[X] T := Algebra.Smooth.of_equiv e
  have : Algebra.Smooth R R[X] := Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv R Unit)
  exact Algebra.Smooth.comp R R[X] T

end ArithmeticCore.MilnorWood2.PlaneCurveHeights.Expansion2.SmoothnessOfNormalFiltration.SmoothnessProof
