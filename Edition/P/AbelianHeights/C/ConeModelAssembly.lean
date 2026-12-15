/- Reading edition
Develops forms, dehomogenized forms, denominators and specialization lemmas for cones,
then combines value, presentation, factorization and triple-product inputs to construct a
bounded model from any cone.
-/

module

public import P.AbelianHeights.C.ConeModelInterfaceStatements
public import P.Arithmetic.S.SizeBoundsForModelGenerators
public import P.AbelianHeights.C.ConeValueIsScalarTimesPower
public import P.AbelianHeights.H.HomogeneousNumeratorsForConeValues
public import P.AbelianHeights.T.ThreeTermProductClearing

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFromCone

open MvPolynomial ArithmeticCore.V.Vojta Fintype ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.primalityImpliesLift

section FinitePairs
variable {ι α β : Type} [Fintype α] [Fintype β]

theorem map_forms {S S' : Type} [CommRing S] [CommRing S'] (φ : S →+* S') {m : ℕ} (ℓ : Fin m → β × α × α → ℤ)
    (ρ : ℕ) (θ : α → ι) (u : β → ι) (x : Option ι → S) (j : Fin m) :
    φ (forms2 ℓ ρ θ u x j) = forms2 ℓ ρ θ u (φ ∘ x) j := by
  simp [forms2, weightedTripleMonomial, map_sum, map_mul, map_pow, map_intCast]

def formalForms {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) :
    Fin m → MvPolynomial (Option ι) ℤ :=
  forms2 ℓ ρ θ u X

def dehomogenizedForms {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) : Fin m → MvPolynomial ι ℤ :=
  forms2 ℓ ρ θ u fun o => o.elim 1 X

def offLocusPoly {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) (den : MvPolynomial ι ℤ)
    (Δ : MvPolynomial (Fin m) ℤ) : MvPolynomial ι ℤ :=
  den * aeval (dehomogenizedForms ℓ ρ θ u) Δ

def clearDenominators7 {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι) (u : β → ι) (Y : MvPolynomial (Option ι) ℤ)
    (den : MvPolynomial ι ℤ) (P : Polynomial (MvPolynomial (Fin m) ℤ)) (d : ℕ) : MvPolynomial (Option ι) ℤ :=
  ∑ i ∈ Finset.range (d + 1), aeval (formalForms ℓ ρ θ u) (P.coeff i) * Y ^ i * rename some den ^ (d - i)

theorem aeval_formal_forms {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (f : Option ι → A) (j : Fin m) : aeval f (formalForms ℓ ρ θ u j) = forms2 ℓ ρ θ u f j := by
  have h := map_forms (aeval (R := ℤ) f).toRingHom ℓ ρ θ u X j
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [formalForms, h]
  congr 1
  funext o
  simp

theorem aeval_clearDenominators2 {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (Y : MvPolynomial (Option ι) ℤ) (den : MvPolynomial ι ℤ) (P : Polynomial (MvPolynomial (Fin m) ℤ))
    {d : ℕ} (hd : P.natDegree ≤ d) (f : Option ι → A) (normalizedY : A)
    (hY : aeval f Y = aeval f (rename some den) * normalizedY) :
    aeval f (clearDenominators7 ℓ ρ θ u Y den P d) =
      aeval f (rename some den) ^ d * P.eval₂ (aeval (forms2 ℓ ρ θ u f)).toRingHom normalizedY := by
  rw [clearDenominators7, map_sum, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hd), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hc : aeval f (aeval (formalForms ℓ ρ θ u) (P.coeff i)) = aeval (forms2 ℓ ρ θ u f) (P.coeff i) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
      show (fun j => aeval f (formalForms ℓ ρ θ u j)) = forms2 ℓ ρ θ u f from funext (aeval_formal_forms ℓ ρ θ u f)]
  simp only [map_mul, map_pow, hc, hY, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hp : aeval f (rename some den) ^ d = aeval f (rename some den) ^ i * aeval f (rename some den) ^ (d - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi']
  rw [hp]
  ring

theorem aeval_eq_zero_of_specialises2 {K L L' : Type} [Field K] [Field L] [Algebra K L] [CommRing L'] {w : ι → K} {T : L}
    (hT : Transcendental K T) {x : ι → L'} (hx : Specialises2 w x) {P : MvPolynomial (Option ι) ℤ}
    (hP : aeval (primalityImpliesLift.transcendentalExtension T w) P = 0) : aeval (fun o : Option ι => o.elim 1 x) P = 0 := by
  set Q := optionEquivLeft ℤ ι P with hQ
  have h1 : aeval (primalityImpliesLift.transcendentalExtension T w) P = Q.eval₂ (aeval (R := ℤ) fun i => algebraMap K L (w i)).toRingHom T :=
    Specialization12.ModelDiscriminant.aeval_option_elim_eq_eval_two2 _ T P
  have hq : Polynomial.aeval T (Q.map (aeval (R := ℤ) w).toRingHom) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hP, h1]
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp
  have hTranscRel := (transcendental_iff.mp hT) _ hq
  have hc : ∀ k, aeval x (Q.coeff k) = 0 := fun k => hx _ (by
    have := congrArg (fun p => Polynomial.coeff p k) hTranscRel
    simpa [Polynomial.coeff_map] using this)
  rw [Specialization12.ModelDiscriminant.aeval_option_elim_eq_eval_two2, Polynomial.eval₂_eq_sum_range]
  exact Finset.sum_eq_zero fun k _ => by simp [← hQ, hc k]


theorem aeval_mul_of_isHomogeneous7 {σ A : Type} [CommRing A] {P : MvPolynomial σ ℤ} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (z : σ → A) : aeval (fun j => a * z j) P = a ^ d * aeval z P := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := hP (mem_support_iff.mp hm)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at hw
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hw]
  ring

variable {K L : Type} [Field K] [Field L] [CharZero L] [Algebra K L] {s ρ n : ℕ} {w : ι → K} {θ : α → ι}
  {u : β → ι} {T : L}

theorem aeval_dehomogenized_forms {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (x : ι → A) (j : Fin m) :
    aeval x (dehomogenizedForms ℓ ρ θ u j) = forms2 ℓ ρ θ u (fun o : Option ι => o.elim 1 x) j := by
  have h := map_forms (aeval (R := ℤ) x).toRingHom ℓ ρ θ u (fun o : Option ι => o.elim 1 X) j
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h
  rw [dehomogenizedForms, h]
  congr 1
  funext o
  cases o <;> simp

theorem aeval_off_locus_poly {A : Type} [CommRing A] {m : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ) (θ : α → ι)
    (u : β → ι) (den : MvPolynomial ι ℤ) (Δ : MvPolynomial (Fin m) ℤ) (x : ι → A) :
    aeval x (offLocusPoly ℓ ρ θ u den Δ) = aeval x den * aeval (forms2 ℓ ρ θ u fun o : Option ι => o.elim 1 x) Δ := by
  rw [offLocusPoly, map_mul, ← AlgHom.comp_apply, MvPolynomial.comp_aeval,
    show (fun j => aeval x (dehomogenizedForms ℓ ρ θ u j)) = forms2 ℓ ρ θ u (fun o : Option ι => o.elim 1 x) from
      funext (aeval_dehomogenized_forms ℓ ρ θ u x)]

theorem cone_coordinates_eq_mul (C : primalityImpliesLift.Cone s ρ w θ u T n) (j : Fin (n + 2)) :
    coneCoordinates C j = T * algebraMap K L (forms2 C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j) := by
  have h := map_forms (algebraMap K L) C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j
  rw [h, coneCoordinates, forms2, forms2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [weightedTripleMonomial, primalityImpliesLift.transcendentalExtension, Function.comp, Option.elim, map_one]
  ring

omit [CharZero L] in
theorem aeval_rename_some_den (den : MvPolynomial ι ℤ) :
    aeval (primalityImpliesLift.transcendentalExtension T w) (rename some den) = algebraMap K L (aeval w den) := by
  rw [aeval_rename]
  exact aeval_algebraMap_apply L w den

theorem aeval_cone_coordinates_ne_zero (C : primalityImpliesLift.Cone s ρ w θ u T n) {Δ : MvPolynomial (Fin (n + 2)) ℤ}
    (hΔ : Δ ≠ 0) : aeval (coneCoordinates C) Δ ≠ 0 := by
  have h : aeval (coneCoordinates C) Δ = aeval (R := ℚ) (coneCoordinates C) (map (Int.castRingHom ℚ) Δ) := by
    rw [show (Int.castRingHom ℚ) = algebraMap ℤ ℚ from rfl, aeval_map_algebraMap]
  rw [h]
  intro h0
  apply hΔ
  have h1 : map (Int.castRingHom ℚ) Δ = 0 := C.indep.eq_zero_of_aeval_eq_zero _ h0
  exact MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int (by rw [h1, map_zero])

theorem off_locus_poly_eval_ne_zero (C : primalityImpliesLift.Cone s ρ w θ u T n) {Δ : MvPolynomial (Fin (n + 2)) ℤ}
    (hΔ : Δ ≠ 0) (hh : Δ.IsHomogeneous Δ.totalDegree) : aeval w (offLocusPoly C.ℓ ρ θ u C.den Δ) ≠ 0 := by
  rw [aeval_off_locus_poly]
  refine mul_ne_zero C.ne_zero.2.2 fun h0 => aeval_cone_coordinates_ne_zero C hΔ ?_
  rw [show coneCoordinates C = fun j => T * algebraMap K L (forms2 C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j) from
    funext (cone_coordinates_eq_mul C), aeval_mul_of_isHomogeneous7 hh,
    show (fun j => algebraMap K L (forms2 C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j)) =
      algebraMap K L ∘ forms2 C.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) from rfl,
    aeval_algebraMap_apply, h0, map_zero, mul_zero]

theorem exists_specialised_point (hT : Transcendental K T) (C : primalityImpliesLift.Cone s ρ w θ u T n)
    (Δ : MvPolynomial (Fin (n + 2)) ℤ) (num : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) ℤ))
    (hnum : ∀ o, evaluationHom2 C (num o) = aeval (coneCoordinates C) Δ * primalityImpliesLift.transcendentalExtension T w o) (L' : Type) [Field L'] (x : ι → L')
    (hx : Specialises2 w x) (hoff : aeval x (offLocusPoly C.ℓ ρ θ u C.den Δ) ≠ 0) :
    ∃ (t : Fin (n + 2) → L') (y : L'), aeval t Δ ≠ 0 ∧ C.F.eval₂ (aeval t).toRingHom y = 0 ∧
      ∀ o, (num o).eval₂ (aeval t).toRingHom y = aeval t Δ * o.elim 1 x := by
  set f : Option ι → L' := fun o => o.elim 1 x with hf
  rw [aeval_off_locus_poly] at hoff
  obtain ⟨hLeftNeZero, hDeltaNeZero9⟩ := mul_ne_zero_iff.mp hoff
  have hdx : aeval f (rename some C.den) = aeval x C.den := by rw [aeval_rename]; rfl
  have hY : aeval f C.Y = aeval f (rename some C.den) * (aeval f C.Y / aeval x C.den) := by
    rw [hdx, mul_div_cancel₀ _ hLeftNeZero]
  have hEvalY : aeval (primalityImpliesLift.transcendentalExtension T w) C.Y = aeval (primalityImpliesLift.transcendentalExtension T w) (rename some C.den) * C.y := by
    rw [aeval_rename_some_den, C.primal.1]
  have hDenPowNeZero : aeval f (rename some C.den) ^ C.F.natDegree ≠ 0 := by rw [hdx]; exact pow_ne_zero _ hLeftNeZero
  refine ⟨forms2 C.ℓ ρ θ u f, aeval f C.Y / aeval x C.den, hDeltaNeZero9, ?_, fun o => ?_⟩
  · have hL := aeval_clearDenominators2 C.ℓ ρ θ u C.Y C.den C.F le_rfl (primalityImpliesLift.transcendentalExtension T w) C.y hEvalY
    have hF : evaluationHom2 C C.F = 0 := (C.minimal C.F).mpr dvd_rfl
    rw [show C.F.eval₂ (aeval (forms2 C.ℓ ρ θ u (primalityImpliesLift.transcendentalExtension T w))).toRingHom C.y = evaluationHom2 C C.F from rfl, hF,
      mul_zero] at hL
    have h1 := aeval_eq_zero_of_specialises2 hT hx hL
    rw [aeval_clearDenominators2 C.ℓ ρ θ u C.Y C.den C.F le_rfl f _ hY] at h1
    exact (mul_eq_zero.mp h1).resolve_left hDenPowNeZero
  · set d := (num o).natDegree
    have hEvalComp : ∀ g : Option ι → L', aeval g (aeval (formalForms C.ℓ ρ θ u) Δ) = aeval (forms2 C.ℓ ρ θ u g) Δ :=
      fun g => by
        rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
          show (fun j => aeval g (formalForms C.ℓ ρ θ u j)) = forms2 C.ℓ ρ θ u g from funext (aeval_formal_forms _ ρ θ u g)]
    have hEvalDelta : aeval (primalityImpliesLift.transcendentalExtension T w) (aeval (formalForms C.ℓ ρ θ u) Δ) = aeval (coneCoordinates C) Δ := by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval,
        show (fun j => aeval (primalityImpliesLift.transcendentalExtension T w) (formalForms C.ℓ ρ θ u j)) = coneCoordinates C from
          funext (aeval_formal_forms _ ρ θ u (primalityImpliesLift.transcendentalExtension T w))]
    have hL : aeval (primalityImpliesLift.transcendentalExtension T w) (clearDenominators7 C.ℓ ρ θ u C.Y C.den (num o) d -
        aeval (formalForms C.ℓ ρ θ u) Δ * X o * rename some C.den ^ d) = 0 := by
      rw [map_sub, aeval_clearDenominators2 C.ℓ ρ θ u C.Y C.den (num o) le_rfl (primalityImpliesLift.transcendentalExtension T w) C.y hEvalY,
        show (num o).eval₂ (aeval (forms2 C.ℓ ρ θ u (primalityImpliesLift.transcendentalExtension T w))).toRingHom C.y = evaluationHom2 C (num o) from rfl,
        hnum o, map_mul, map_mul, map_pow, hEvalDelta, aeval_X]
      ring
    have h1 := aeval_eq_zero_of_specialises2 hT hx hL
    rw [map_sub, aeval_clearDenominators2 C.ℓ ρ θ u C.Y C.den (num o) le_rfl f _ hY, map_mul, map_mul, map_pow,
      hEvalComp, aeval_X, sub_eq_zero] at h1
    have hp : aeval f (rename some C.den) ^ d ≠ 0 := by rw [hdx]; exact pow_ne_zero _ hLeftNeZero
    have h2 : aeval f (rename some C.den) ^ d * (num o).eval₂ (aeval (forms2 C.ℓ ρ θ u f)).toRingHom
        (aeval f C.Y / aeval x C.den) = aeval f (rename some C.den) ^ d * (aeval (forms2 C.ℓ ρ θ u f) Δ * f o) := by
      rw [h1]; ring
    exact mul_left_cancel₀ hp h2

end FinitePairs


section MainProof10
open Specialization12.ModelDiscriminant

theorem univariateCoefficientBound_mono12 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : UnivariateCoefficientBound g q) : UnivariateCoefficientBound g' q :=
  ⟨hq.1.trans h, fun k => bounded_mono h (hq.2 k)⟩

theorem univariateCoefficientBound_C_mul {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hP : Bounded2 g P) (hq : UnivariateCoefficientBound g' q) : UnivariateCoefficientBound (g + g') (Polynomial.C P * q) :=
  ⟨(Polynomial.natDegree_C_mul_le _ _).trans (hq.1.trans (Nat.le_add_left _ _)), fun k => by
    rw [Polynomial.coeff_C_mul]; exact bounded_mul46 hP (hq.2 k)⟩

theorem bounded_option_elim_X {ι : Type} (o : Option ι) :
    Bounded2 1 ((fun o : Option ι => o.elim (1 : MvPolynomial ι ℤ) X) o) := by
  cases o with
  | none => exact (by simpa using (bounded_const4 (σ := ι) (g := 1) 1 (by norm_num)))
  | some i => exact bounded_X i

theorem bounded_dehomogenized_forms {ι α β : Type} [Fintype α] [Fintype β] {m s : ℕ} (ℓ : Fin m → β × α × α → ℤ) (ρ : ℕ)
    (θ : α → ι) (u : β → ι) (hℓ : ∀ j q, (ℓ j q).natAbs ≤ s) (j : Fin m) :
    Bounded2 (s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card) (dehomogenizedForms ℓ ρ θ u j) := by
  have hSizeBound : ∀ q ∈ (Finset.univ : Finset (β × α × α)), Bounded2 (s + (1 + 1 + ρ * 1 + 1))
      (((ℓ j q : ℤ) : MvPolynomial ι ℤ) * weightedTripleMonomial ρ θ u (fun o : Option ι => o.elim 1 X) q) := fun q _ => by
    have hC : Bounded2 s (((ℓ j q : ℤ) : MvPolynomial ι ℤ)) := by
      have := bounded_const4 (σ := ι) (ℓ j q) ((hℓ j q).trans (Nat.lt_two_pow_self).le)
      simpa using this
    exact bounded_mul46 hC (bounded_mul46 (bounded_mul46 (bounded_mul46 (bounded_option_elim_X none)
      (bounded_option_elim_X _)) (bounded_pow (bounded_option_elim_X _) ρ)) (bounded_option_elim_X _))
  exact ((polynomial_bound_properties2 ι (β × α × α) _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ hSizeBound).1

theorem model_from_cone_of_parts (hW : ConeValueMonomial) (hI : IntegralPresentationExists) (hL : ConeNumeratorRepresentation) (hV : TripleProductClearing) : ModelFromCone := by
  intro G hG hT E s ρ n ι α β γ L _ _ _ _ _ _ w θ u v X hw hcard hu hvHyp hX C
  obtain ⟨D₁, N, coneGenerators, eqn, base, product, rel, hScaledSize, hDBound, hh₁, hsep, hVPrimeSq, hbase, hHeightBound, hRoot, hrel, hclosed⟩ :=
    hI hW G hG hT E s ρ n ι α β L w θ u X hw hcard hX C
  obtain ⟨D₂, num, hb₂, hnb, hD2Size, hh₂, hNumDeg, hnum⟩ := hL hW G hG hT E s ρ n ι α β L w θ u X hw hcard hX C
  obtain ⟨i, hi⟩ : ∃ i, w (u i) ≠ 0 := by
    by_contra h; exact hu (funext fun i => not_not.mp fun hNonzero => h ⟨i, hNonzero⟩)
  obtain ⟨j, hj⟩ : ∃ j, w (v j) ≠ 0 := by
    by_contra h; exact hvHyp (funext fun j => not_not.mp fun hNonzero => h ⟨j, hNonzero⟩)
  obtain ⟨D₃, p, hWeightEstimate, hpb, hDNonneg, hD3Homog, hp⟩ := hV hW G hG hT E s (G^[2000] s) ρ n ι α β L w θ u X hw hcard
    (hG.le_growth_iterate _ _) hX C D₂ num hb₂ hnb hD2Size hh₂ hNumDeg hnum (u i) (v j) hi hj
  have hle : ∀ {a b : ℕ}, a ≤ b → G^[a] s ≤ G^[b] s := fun h => hG.iterate_growth_le_tower h le_rfl
  have hIterAdd : G^[2000] (G^[2000] s) = G^[4000] s := by rw [← Function.iterate_add_apply]
  rw [hIterAdd] at hWeightEstimate hpb
  have hS : ∀ {x : ℕ}, x ≤ G^[4007] s → x ≤ G^[99 ^ 2] s := fun h => hG.up h (by norm_num)
  have hsB : s ≤ G^[4000] s := hG.le_growth_iterate _ _
  have hRhoLe : ρ ≤ G^[4000] s := le_trans (by omega) hsB
  have hCardAlphaLe : card α ≤ G^[4000] s := le_trans (by omega) hsB
  have hCardBetaLe : card β ≤ G^[4000] s := le_trans (by omega) hsB
  have h3 : 3 ≤ G^[4001] s := le_trans (by norm_num) ((hG.thousand_le_iterate s).trans (hle (by norm_num)))
  have h1B : G^[2000] s ≤ G^[4000] s := hle (by norm_num)
  have hs1 : G^[2000] s ≤ G^[4007] s := hle (by norm_num)
  have h2B : G^[2000] s + G^[4000] s + G^[2000] s ≤ G^[4002] s :=
    hG.val_add_le (hG.up (hG.val_add_le h1B le_rfl) le_rfl) (hG.up h1B (by norm_num))
  have hIterSumLe : G^[2000] s + G^[2000] s + G^[4000] s ≤ G^[4002] s :=
    hG.val_add_le (hG.up (hG.val_add_le h1B h1B) le_rfl) (hG.up le_rfl (by norm_num))
  have hc : (Finset.univ : Finset (β × α × α)).card ≤ G^[4002] s := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
    exact hG.val_prod_le_add (hG.up hCardBetaLe (by norm_num)) (hG.val_prod_le_add hCardAlphaLe hCardAlphaLe)
  have hSizeLe : s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card ≤ G^[4003] s := by
    have e : s + ρ + 3 ≤ G^[4002] s := hG.val_add_le (hG.val_add_le hsB hRhoLe) h3
    have e' : s + (1 + 1 + ρ * 1 + 1) ≤ G^[4002] s := by omega
    exact hG.val_add_le e' hc
  set Δ := D₁ * D₂ * D₃ with hΔ
  set t := coneCoordinates C with ht
  have hDeltaNeZero9 : Δ ≠ 0 := mul_ne_zero (mul_ne_zero hDBound hD2Size) hDNonneg
  have hTotalDeg : Δ.totalDegree = D₁.totalDegree + D₂.totalDegree + D₃.totalDegree :=
    ((hh₁.mul hh₂).mul hD3Homog).totalDegree hDeltaNeZero9
  have hDeltaHomog : Δ.IsHomogeneous Δ.totalDegree := by rw [hTotalDeg]; exact (hh₁.mul hh₂).mul hD3Homog
  have ht₁ : aeval t D₁ ≠ 0 := aeval_cone_coordinates_ne_zero C hDBound
  have ht₂ : aeval t D₂ ≠ 0 := aeval_cone_coordinates_ne_zero C hD2Size
  have ht₃ : aeval t D₃ ≠ 0 := aeval_cone_coordinates_ne_zero C hDNonneg
  have hCoeffEval : ∀ k, (Polynomial.C (D₂ * D₃) * coneGenerators k).eval₂ (aeval t).toRingHom C.y / aeval t Δ =
      evaluationHom2 C (coneGenerators k) / aeval t D₁ := fun k => by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
    change aeval t (D₂ * D₃) * evaluationHom2 C (coneGenerators k) / aeval t (D₁ * D₂ * D₃) = _
    simp only [map_mul]
    field_simp
  have hNumEval : ∀ o, evaluationHom2 C (Polynomial.C (D₁ * D₃) * num o) = aeval t Δ * primalityImpliesLift.transcendentalExtension X w o := fun o => by
    change (Polynomial.C (D₁ * D₃) * num o).eval₂ (aeval t).toRingHom C.y = _
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
    change aeval t (D₁ * D₃) * evaluationHom2 C (num o) = _
    rw [hnum o]
    simp only [hΔ, map_mul]
    ring
  have hSumBounded : Bounded2 (s + ((G^[2000] s + G^[2000] s + G^[4000] s) + (G^[2000] s + G^[2000] s + G^[4000] s) *
      (s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card))) (offLocusPoly C.ℓ ρ θ u C.den Δ) :=
    bounded_mul46 C.size.2.2.2.2 ((polynomial_bound_properties2 (Fin (n + 2)) ι _ _ Δ Δ).2.2.2.2.2.2.2.2.2.2.2.1
      (bounded_mul46 (bounded_mul46 hScaledSize.1 hb₂) hWeightEstimate) _ (bounded_dehomogenized_forms C.ℓ ρ θ u C.size.2.2.1))
  have hSumLe16 : s + ((G^[2000] s + G^[2000] s + G^[4000] s) + (G^[2000] s + G^[2000] s + G^[4000] s) *
      (s + (1 + 1 + ρ * 1 + 1) + (Finset.univ : Finset (β × α × α)).card)) ≤ G^[4007] s := by
    have e1 := hG.val_prod_le_add (hG.up hIterSumLe (by norm_num)) hSizeLe
    have e2 := hG.val_add_le (hG.up hIterSumLe (by norm_num)) e1
    have hUpBound := hG.val_add_le (hG.up hsB (by norm_num)) e2
    exact hG.up hUpBound (by norm_num)
  refine ⟨⟨C.wt, C.F, Δ, fun o => Polynomial.C (D₁ * D₃) * num o, C.ℓ, C.lead, N,
    fun k => Polynomial.C (D₂ * D₃) * coneGenerators k, eqn, base, product, rel, offLocusPoly C.ℓ ρ θ u C.den Δ, C.y,
    ?_, ⟨C.ne_zero.1, C.ne_zero.2.1, hDeltaNeZero9, off_locus_poly_eval_ne_zero C hDeltaNeZero9 hDeltaHomog⟩, ⟨C.monic, hVPrimeSq⟩, ?_, ?_, C.indep,
    C.minimal, hNumEval, ?_, ?_, ?_, ?_, ?_, fun L' _ x hx hoff => exists_specialised_point hX C Δ _ hNumEval L' x hx hoff⟩⟩
  · have hsS : s ≤ G^[99 ^ 2] s := hG.le_growth_iterate _ _
    refine ⟨C.size.1.trans hsS, univariateCoefficientBound_mono12 hsS C.size.2.1,
      bounded_mono (hS (hIterSumLe.trans (hle (by norm_num)))) (bounded_mul46 (bounded_mul46 hScaledSize.1 hb₂) hWeightEstimate),
      fun o => univariateCoefficientBound_mono12 (hS (h2B.trans (hle (by norm_num))))
        (univariateCoefficientBound_C_mul (bounded_mul46 hScaledSize.1 hWeightEstimate) (hnb o)),
      fun j q => (C.size.2.2.1 j q).trans hsS,
      bounded_mono (hS hSumLe16) hSumBounded, hScaledSize.2.1.trans (hS hs1),
      fun k => ⟨univariateCoefficientBound_mono12 (hS (h2B.trans (hle (by norm_num))))
        (univariateCoefficientBound_C_mul (bounded_mul46 hb₂ hWeightEstimate) (hScaledSize.2.2.1 k).1),
        univariateCoefficientBound_mono12 (hS hs1) (hScaledSize.2.2.1 k).2⟩,
      fun k => bounded_mono (hS hs1) (hScaledSize.2.2.2.1 k), fun k hk => hScaledSize.2.2.2.2 k (le_trans (hS hs1) hk)⟩
  · refine ⟨hDeltaHomog, C.homogeneous, fun o k => ?_⟩
    simp only [Polynomial.coeff_C_mul]
    rcases hNumDeg o k with h | ⟨d, hd, hHomog20⟩
    · left; rw [h, mul_zero]
    · right
      refine ⟨D₁.totalDegree + D₃.totalDegree + d, ?_, (hh₁.mul hD3Homog).mul hHomog20⟩
      rw [hTotalDeg]
      generalize k * C.wt = a at hd ⊢
      omega
  · change Polynomial.C (D₁ * D₂ * D₃) ∈ _
    rw [mul_assoc, Polynomial.C_mul]
    exact Ideal.mul_mem_right _ _ hsep
  · refine ⟨i, j, Polynomial.C (D₁ * D₂) * p, 1, ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, pow_one]
    change aeval t (D₁ * D₂) * evaluationHom2 C p * _ = aeval t (D₁ * D₂ * D₃)
    rw [mul_assoc, hp, map_mul (aeval t) (D₁ * D₂) D₃]
  · refine ⟨fun k => ?_, fun q => ?_⟩
    · change (Polynomial.C (D₂ * D₃) * coneGenerators (base k)).eval₂ (aeval t).toRingHom C.y = aeval t Δ * t k
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      change aeval t (D₂ * D₃) * evaluationHom2 C (coneGenerators (base k)) = _
      rw [hbase k]
      simp only [hΔ, map_mul]
      ring
    · change (Polynomial.C (D₂ * D₃) * coneGenerators (product q)).eval₂ (aeval t).toRingHom C.y = aeval t Δ * _
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
      change aeval t (D₂ * D₃) * evaluationHom2 C (coneGenerators (product q)) = _
      rw [hHeightBound q]
      simp only [hΔ, map_mul]
      ring
  · intro k
    have h := hRoot k
    rw [← hCoeffEval k] at h
    exact h
  · have h := hrel
    rw [← funext hCoeffEval] at h
    exact h
  · have h := hclosed
    rw [← funext hCoeffEval] at h
    exact h

end MainProof10

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ModelFromCone
