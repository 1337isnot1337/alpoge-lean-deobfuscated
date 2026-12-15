/- Reading edition
Gathers lemmas on extending homomorphisms along integral extensions, roots of monic
polynomials in valuation rings, residue nonvanishing and derivations of algebraic elements
staying integral.
-/

import Mathlib
set_option autoImplicit false

noncomputable section
open Polynomial IsLocalRing

namespace ProjectiveVarieties2.B.TangentLift
variable {R A E Ω : Type} [CommRing R] [CommRing A] [Field E] [Field Ω] {O : ValuationSubring Ω}

theorem exists_extension_of_integral3 {B : Type} [CommRing B] [IsAlgClosed E] [Algebra A B] [Algebra.IsIntegral A B] (φ : A →+* E)
    (h : ∀ a, algebraMap A B a = 0 → φ a = 0) : ∃ ψ : B →+* E, ∀ a, ψ (algebraMap A B a) = φ a := by
  have := RingHom.ker_isPrime φ
  obtain ⟨Q, -, hQ, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := B) (RingHom.ker φ) ⊥ h
  let _ : Algebra (A ⧸ Q.comap (algebraMap A B)) E := (Ideal.Quotient.lift _ φ fun a h => e.le h).toAlgebra
  have : Module.IsTorsionFree (A ⧸ Q.comap (algebraMap A B)) E := Module.isTorsionFree_iff_algebraMap_injective.2
    (RingHom.lift_injective_of_ker_le_ideal _ _ e.ge)
  have : Module.IsTorsionFree (A ⧸ Q.comap (algebraMap A B)) (B ⧸ Q) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 Ideal.algebraMap_quotient_injective
  let L : (B ⧸ Q) →ₐ[A ⧸ Q.comap (algebraMap A B)] E := IsAlgClosed.lift
  exact ⟨L.toRingHom.comp (Ideal.Quotient.mk Q), fun a => L.commutes (Ideal.Quotient.mk _ a)⟩

theorem exists_integral_subring_hom_extension [IsAlgClosed E] (Φ : A →+* Ω) (Ψ : A →+* E) (h : ∀ a, Φ a = 0 → Ψ a = 0) {r : A} (n : Ψ r ≠ 0) :
    ∃ (I : Subring Ω) (ψ : I →+* E), (∀ x, Φ.IsIntegralElem (Φ r * x) → x ∈ I) ∧ ∀ a, ∃ m : Φ a ∈ I, ψ ⟨_, m⟩ = Ψ a := by
  have n' : Φ r ≠ 0 := mt (h r) n
  let _ := (IsLocalization.Away.lift (S := Localization.Away r) r n'.isUnit).toAlgebra
  have e : ∀ a, algebraMap (Localization.Away r) Ω (algebraMap A _ a) = Φ a := IsLocalization.Away.lift_eq r n'.isUnit
  obtain ⟨ψ, hψ⟩ := exists_extension_of_integral3 (A := Localization.Away r) (B := integralClosure (Localization.Away r) Ω)
      (IsLocalization.Away.lift r n.isUnit) fun z m => by
    obtain ⟨l, a, q⟩ := IsLocalization.Away.surj (S := Localization.Away r) r z
    have m' : algebraMap (Localization.Away r) Ω z = 0 := congrArg Subtype.val m
    have := congrArg (IsLocalization.Away.lift (S := Localization.Away r) r n.isUnit) q
    rw [map_mul, map_pow, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq,
      h a (by rw [← e, ← q, map_mul, m', zero_mul])] at this
    exact (mul_eq_zero.1 this).resolve_right (pow_ne_zero _ n)
  refine ⟨(integralClosure (Localization.Away r) Ω).toSubring, ψ, fun x ⟨p, hMonic53, z⟩ => ?_, fun a =>
    ⟨e a ▸ Subalgebra.algebraMap_mem _ _, ?_⟩⟩
  · have i : IsIntegral (Localization.Away r) (Φ r * x) :=
      ⟨p.map (algebraMap A _), hMonic53.map _, by rwa [eval₂_map, RingHom.ext (f := RingHom.comp _ _) e]⟩
    have := (isIntegral_algebraMap (x := IsLocalization.Away.invSelf (S := Localization.Away r) r)).mul i
    rwa [← e, ← mul_assoc, ← map_mul, mul_comm _ (algebraMap A _ r), IsLocalization.Away.mul_invSelf, map_one, one_mul] at this
  · exact (congrArg ψ (Subtype.ext (e a).symm)).trans ((hψ (algebraMap A _ a)).trans (IsLocalization.Away.lift_eq _ _ a))

theorem nonempty_algHom_of_finiteType2 [IsAlgClosed E] [Algebra E A] [Nontrivial A] (fg : Algebra.FiniteType E A) : Nonempty (A →ₐ[E] E) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let _ := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing E (A ⧸ m)
  have : Module.IsTorsionFree E (A ⧸ m) := Module.isTorsionFree_iff_algebraMap_injective.2 (algebraMap E _).injective
  exact ⟨(IsAlgClosed.lift : A ⧸ m →ₐ[E] E).comp (Ideal.Quotient.mkₐ E m)⟩

theorem pm {T : Type} [SetLike T Ω] [SubringClass T Ω] {S : T} {ρ : R →+* Ω} (h : ∀ a, ρ a ∈ S) {x : Ω} (m : x ∈ S)
    (f : R[X]) : f.eval₂ ρ x ∈ S := by
  rw [eval₂_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (h _) (pow_mem m i)

theorem mem_of_monic_root4 {ρ : R →+* Ω} (h : ∀ a, ρ a ∈ O) {f : R[X]} (hMonic53 : f.Monic) {x : Ω} (z : f.eval₂ ρ x = 0) : x ∈ O := by
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := Ω) (x := x)).1
    ⟨f.map (ρ.codRestrict O h), hMonic53.map _, (eval₂_map _ _ _).trans z⟩
  exact y.2

theorem one_le_valuation_iff {y : Ω} : 1 ≤ O.valuation y ↔ y ≠ 0 ∧ y⁻¹ ∈ O := by
  by_cases z : y = 0
  · simp [z]
  rw [← O.valuation_le_one_iff, map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 z)), and_iff_right z]

theorem residue_ne_zero_iff2 {y : O} : residue O y ≠ 0 ↔ (y : Ω) ≠ 0 ∧ (y : Ω)⁻¹ ∈ O := by
  rw [residue_ne_zero_iff_isUnit, O.valuation_eq_one_iff, ← one_le_valuation_iff, (O.valuation_le_one y).ge_iff_eq]

theorem shiftDerivation [Algebra ℚ Ω] (D : Derivation ℚ Ω Ω) {ρ : R →+* Ω} (h : ∀ a, D (ρ a) ∈ O) {x : Ω} (m : x ∈ O) {f : R[X]}
    (z : f.eval₂ ρ x = 0) (n : f.derivative.eval₂ ρ x ≠ 0) (u : (f.derivative.eval₂ ρ x)⁻¹ ∈ O) : D x ∈ O := by
  have : ∀ f : R[X], D (f.eval₂ ρ x) - f.derivative.eval₂ ρ x * D x ∈ O := fun f => by
    induction f using Polynomial.induction_on' with
    | add p q a b => rw [eval₂_add, map_add, map_add, eval₂_add, add_mul, add_sub_add_comm]; exact add_mem a b
    | monomial l a =>
      convert mul_mem (pow_mem m l) (h a) using 1
      simp only [eval₂_monomial, derivative_monomial, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
        map_mul, map_natCast]
      ring
  have k := mul_mem u (neg_mem (this f))
  rwa [z, map_zero, zero_sub, neg_neg, inv_mul_cancel_left₀ n] at k

theorem map_residue_dvd_pow [IsAlgClosed Ω] (g : O[X]) (n : ℕ) : ∀ f : O[X], f.Monic → f.natDegree = n →
    (∀ x, f.IsRoot x → residue O (g.eval x) = 0) → f.map (residue O) ∣ g.map (residue O) ^ n := by
  induction n with
  | zero => exact fun f hMonic53 e _ => by simp [hMonic53.natDegree_eq_zero.1 e]
  | succ n ih =>
    intro f hMonic53 e h
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_eval₂_eq_zero_of_injective O.subtype Subtype.val_injective f
      (degree_ne_of_natDegree_ne (e.trans_ne n.succ_ne_zero))
    lift x to O using mem_of_monic_root4 (ρ := O.subtype) (fun a => a.2) hMonic53 hx
    have r : f.IsRoot x := Subtype.ext ((eval₂_at_apply O.subtype x).symm.trans hx)
    obtain ⟨f, rfl⟩ := dvd_iff_isRoot.2 r
    have m := (monic_X_sub_C x).of_mul_monic_left hMonic53
    rw [(monic_X_sub_C x).natDegree_mul m, natDegree_X_sub_C, add_comm] at e
    rw [Polynomial.map_mul, pow_succ', Polynomial.map_sub, map_X, map_C]
    exact mul_dvd_mul (dvd_iff_isRoot.2 ((eval_map_apply _ _).trans (h x r)))
      (ih f m (Nat.succ_injective e) fun y q => h y (root_mul_left_of_isRoot _ q))

theorem exists_rational_poly_vanishing_on_naturals {σ : Type} [CharZero E] {P : MvPolynomial σ E} (n : P ≠ 0) : ∃ P₀ : MvPolynomial σ ℚ, P₀ ≠ 0 ∧
    ∀ c : σ → ℕ, MvPolynomial.eval (fun i => (c i : E)) P = 0 → MvPolynomial.eval (fun i => (c i : ℚ)) P₀ = 0 := by
  classical
  obtain ⟨α, a⟩ := MvPolynomial.ne_zero_iff.1 n
  obtain ⟨l, hl⟩ := not_forall.1 (mt (Module.forall_dual_apply_eq_zero_iff ℚ _).1 a)
  refine ⟨∑ β ∈ P.support, MvPolynomial.monomial β (l (P.coeff β)), MvPolynomial.ne_zero_iff.2 ⟨α, ?_⟩, fun c z => ?_⟩
  · simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, a] using hl
  · rw [← map_zero l, ← z, MvPolynomial.eval_eq (f := P), map_sum, map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [MvPolynomial.eval_monomial, mul_comm, ← smul_eq_mul, ← map_smul, Rat.smul_def, mul_comm]
    simp [Finsupp.prod]

theorem exists_residue_specialization [IsAlgClosed E] [CharZero E] [Algebra E Ω] (hn : ∀ n : ℕ, (n : Ω)⁻¹ ∈ O) {q : ℕ} {w : Fin q → Ω} {θ : Ω}
    {V : Subring E} {χ g : (MvPolynomial (Fin q) V)[X]} {ev : MvPolynomial (Fin q) V →+* Ω}
    (hEvDef : ev = MvPolynomial.eval₂Hom ((algebraMap E Ω).comp V.subtype) w) (hw : IsTranscendenceBasis E w)
    (hV : ∀ a : V, algebraMap E Ω a ∈ O) (hP : ∀ P, (∀ α, O.valuation (algebraMap E Ω (P.coeff α : V)) < 1) →
      O.valuation (ev P) < 1) (hWMem18 : ∀ j, w j ∈ O) (hMonic53 : χ.Monic) (ir : Irreducible (χ.map (MvPolynomial.map V.subtype)))
    (hRoot25 : χ.eval₂ ev θ = 0) (hg : O.valuation (g.eval₂ ev θ) = 1) {B : Subalgebra E Ω} (fg : B.FG) :
    ∃ (φ : B →ₐ[E] E) (ρ : MvPolynomial (Fin q) V →+* Ω) (x : Ω),
      (∀ S : Subring Ω, (∀ a : V, algebraMap E Ω a ∈ S) → ∀ P, ρ P ∈ S) ∧ χ.eval₂ ρ x = 0 ∧
        (g.eval₂ ρ x ≠ 0 ∧ (g.eval₂ ρ x)⁻¹ ∈ O) ∧ ∀ (y : B) (a b : (MvPolynomial (Fin q) V)[X]),
          y * b.eval₂ ev θ = a.eval₂ ev θ → algebraMap E Ω (φ y) * b.eval₂ ρ x = a.eval₂ ρ x := by
  let O' := O.comap (algebraMap E Ω)
  have u' : ∀ y : O', residue O' y ≠ 0 ↔ algebraMap E Ω y ≠ 0 ∧ (algebraMap E Ω y)⁻¹ ∈ O := fun y => by
    rw [residue_ne_zero_iff2, _root_.map_ne_zero, ← map_inv₀]
    rfl
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have : CharZero (ResidueField O') := charZero_of_inj_zero fun n z => by_contra fun k =>
    (u' n).2 (by simpa [k] using hn n) ((map_natCast _ n).trans z)
  have hThetaMem : θ ∈ O := mem_of_monic_root4 (fun P => hEvDef ▸ MvPolynomial.eval₂_mem (fun _ _ => hV _) hWMem18) hMonic53 hRoot25
  obtain ⟨j, α, hj⟩ : ∃ j α, 1 ≤ O.valuation (algebraMap E Ω (((g ^ χ.natDegree %ₘ χ).coeff j).coeff α : V)) := by
    by_contra! k
    have := O.valuation.map_sum_lt (s := Finset.range ((g ^ χ.natDegree %ₘ χ).natDegree + 1)) one_ne_zero
      (f := fun j => ev ((g ^ χ.natDegree %ₘ χ).coeff j) * θ ^ j) fun j _ => by
        rw [map_mul]
        exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (pow_mem hThetaMem j))).trans_lt (hP _ (k j))
    rw [← eval₂_eq_sum_range, eval₂_modByMonic_eq_self_of_root hRoot25, eval₂_pow, map_pow, hg, one_pow] at this
    exact lt_irrefl _ this
  let i : V →+* O' := V.subtype.codRestrict O' hV
  obtain ⟨t, rfl⟩ := fg
  let _ := (MvPolynomial.aeval w : MvPolynomial (Fin q) E →ₐ[E] Ω).toRingHom.toAlgebra
  have : Module.IsTorsionFree (MvPolynomial (Fin q) E) Ω := Module.isTorsionFree_iff_algebraMap_injective.2 hw.1
  have : Algebra.IsAlgebraic (MvPolynomial (Fin q) E) Ω := ⟨fun y => (hw.isAlgebraic.1 y).ringHom_of_comp_eq
    hw.1.aevalEquiv.symm.toAlgHom.toRingHom (RingHom.id Ω) hw.1.aevalEquiv.symm.injective (RingHom.ext fun a =>
      (hw.1.algebraMap_aevalEquiv _).symm.trans (congrArg Subtype.val (hw.1.aevalEquiv.apply_symm_apply a)))⟩
  obtain ⟨r, hRNe, hr⟩ := Algebra.IsAlgebraic.exists_integral_multiples (MvPolynomial (Fin q) E) t
  obtain ⟨P₁, n₁, h₁⟩ := exists_rational_poly_vanishing_on_naturals hRNe
  obtain ⟨P₂, n₂, h₂⟩ := exists_rational_poly_vanishing_on_naturals (P := MvPolynomial.map ((residue O').comp i) ((g ^ χ.natDegree %ₘ χ).coeff j))
    (MvPolynomial.ne_zero_iff.2 ⟨α, (MvPolynomial.coeff_map _ _ _).trans_ne ((u' _).2 (one_le_valuation_iff.1 hj))⟩)
  obtain ⟨c, hc⟩ : ∃ c : Fin q → ℕ, MvPolynomial.eval (fun i => (c i : ℚ)) (P₁ * P₂) ≠ 0 := by
    by_contra! k
    refine mul_ne_zero n₁ n₂ (MvPolynomial.funext_set (fun _ => Set.range Nat.cast)
      (fun _ => Set.infinite_range_of_injective Nat.cast_injective) fun x m => ?_)
    choose c e using fun i => m i trivial
    rw [← funext e, k, map_zero]
  rw [map_mul] at hc
  let liftMap : MvPolynomial (Fin q) V →+* O' := MvPolynomial.eval₂Hom i fun l => c l
  obtain ⟨x, x1, hResidueNe⟩ : ∃ x, (χ.map liftMap).IsRoot x ∧ residue O' ((g.map liftMap).eval x) ≠ 0 := by
    by_contra! k
    have := map_residue_dvd_pow _ _ _ (hMonic53.map liftMap) (hMonic53.natDegree_map liftMap) k
    rw [map_map, map_map, ← Polynomial.map_pow, ← modByMonic_eq_zero_iff_dvd (hMonic53.map _), ← map_modByMonic _ hMonic53] at this
    refine right_ne_zero_of_mul hc (h₂ c ?_)
    rw [← coeff_zero (R := ResidueField O') j, ← this, coeff_map, MvPolynomial.eval_map]
    simp [liftMap]
  let Φ := eval₂RingHom (algebraMap (MvPolynomial (Fin q) E) Ω) θ
  let Ψ := eval₂RingHom (MvPolynomial.eval fun l => (c l : E)) (x : E)
  let s := (algebraMap E Ω).comp O'.subtype
  have am : ∀ P, algebraMap (MvPolynomial (Fin q) E) Ω P = MvPolynomial.aeval w P := fun _ => rfl
  have e1 : ∀ a : (MvPolynomial (Fin q) V)[X], Φ (a.map (MvPolynomial.map V.subtype)) = a.eval₂ ev θ := fun a => by
    rw [coe_eval₂RingHom, eval₂_map, hEvDef]
    exact congrArg (fun f => eval₂ f θ a) (RingHom.ext fun P => MvPolynomial.eval₂_map _ _ _ P)
  have e2 : ∀ a : (MvPolynomial (Fin q) V)[X], Ψ (a.map (MvPolynomial.map V.subtype)) = (a.map liftMap).eval x := fun a => by
    rw [coe_eval₂RingHom, eval₂_map, eval_map]
    refine Eq.trans (congrArg (fun f => eval₂ f (x : E) a) ?_) (hom_eval₂ a liftMap O'.subtype x).symm
    exact MvPolynomial.ringHom_ext (fun a => by simp [liftMap]; rfl) fun l => by simp [liftMap]
  have hEvalComp : ∀ a : (MvPolynomial (Fin q) V)[X], a.eval₂ (s.comp liftMap) (s x) = algebraMap E Ω ((a.map liftMap).eval x : O') :=
    fun a => by rw [eval_map]; exact (hom_eval₂ a liftMap s x).symm
  have it : IsIntegral (MvPolynomial (Fin q) E) θ := ⟨_, hMonic53.map _, (e1 χ).trans hRoot25⟩
  obtain ⟨I, ψ, hPsiSpec, hPsiExtra⟩ := exists_integral_subring_hom_extension Φ Ψ (r := C r) (fun a z => by
    obtain ⟨b, rfl⟩ := ((ir.dvd_iff.1 (minpoly.isIntegrallyClosed_dvd it ((e1 χ).trans hRoot25))).resolve_left
      (minpoly.not_isUnit _ θ)).dvd.trans (minpoly.isIntegrallyClosed_dvd it z)
    rw [map_mul, e2, x1, ZeroMemClass.coe_zero, zero_mul]) ((eval₂_C _ _).trans_ne (mt (h₁ c) (left_ne_zero_of_mul hc)))
  have cs : ∀ e : E, Φ (C (MvPolynomial.C e)) = algebraMap E Ω e := fun e => by simp [Φ, am]
  have le : (Algebra.adjoin E (t : Set Ω)).toSubring ≤ I := by
    rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
    rintro y (⟨e, rfl⟩ | m)
    · exact cs e ▸ (hPsiExtra _).1
    · obtain ⟨p, a, b⟩ := hr y m
      refine hPsiSpec y ⟨p.map C, a.map _, ?_⟩
      rwa [eval₂_map, eval₂RingHom_comp_C, coe_eval₂RingHom, eval₂_C, ← Algebra.smul_def]
  refine ⟨⟨ψ.comp (Subring.inclusion le), fun e => (congrArg ψ (Subtype.ext (cs e).symm)).trans ((hPsiExtra _).2.trans
    (by simp [Ψ]))⟩, s.comp liftMap, s x, fun S h P => ?_, by rw [hEvalComp, x1]; exact map_zero s, hEvalComp g ▸ (u' _).1 hResidueNe, fun y a b e => ?_⟩
  · rw [RingHom.comp_apply, MvPolynomial.map_eval₂Hom]
    exact MvPolynomial.eval₂_mem (fun _ _ => h _) fun l => by simp
  · rw [hEvalComp, hEvalComp, ← map_mul, ← e2, ← e2, ← (hPsiExtra _).2, ← (hPsiExtra _).2]
    exact congrArg _ ((map_mul ψ _ _).symm.trans (congrArg ψ (Subtype.ext (by rwa [← e1, ← e1] at e))))

end ProjectiveVarieties2.B.TangentLift
