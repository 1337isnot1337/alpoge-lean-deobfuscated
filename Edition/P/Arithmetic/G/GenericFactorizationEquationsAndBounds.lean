/- Reading edition
Embeds weighted polynomials into multivariate ones, builds generic monic polynomials with
indeterminate coefficients, and encodes factorization of a polynomial as integer equations
whose coefficient sizes, degrees and count are bounded.
-/

module
public import P.Vojta.E.EffectiveGrowthAndPolynomialPredicates
public import P.Arithmetic.P.PolynomialCoefficientNormsAndDegrees

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12
namespace FactorizationEquations

open ArithmeticCore.V.Vojta ArithmeticCore.PolynomialSizeBounds2
open scoped Nat

section Weighted
variable {σ k : Type*} [Field k]

def weightedSubstitution4 (w : ℕ) : Polynomial (MvPolynomial σ k) →+* MvPolynomial (Option σ) k :=
  Polynomial.eval₂RingHom (MvPolynomial.rename some).toRingHom (MvPolynomial.X none ^ w)

theorem weighted_embed_eq_sum (w : ℕ) (P : Polynomial (MvPolynomial σ k)) :
    weightedSubstitution4 w P = ∑ i ∈ P.support,
        MvPolynomial.rename some (P.coeff i) * MvPolynomial.X none ^ (w * i) := by
  simp [weightedSubstitution4, Polynomial.eval₂_eq_sum, Polynomial.sum_def, pow_mul]

theorem weighted_embed_coeff {w : ℕ} (hw : 0 < w) (P : Polynomial (MvPolynomial σ k)) (j : ℕ) (m : σ →₀
    ℕ) :
    (weightedSubstitution4 w P).coeff (m.mapDomain some + Finsupp.single none (w * j)) = (P.coeff j).coeff m :=
        by
  classical
  have hnone : ∀ u : σ →₀ ℕ, u.mapDomain some none = 0 := fun u =>
    Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  rw [weighted_embed_eq_sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial', mul_one]
  rw [Finset.sum_eq_single j]
  · simp only [le_add_self, ↓reduceIte]
    rw [add_tsub_cancel_right,
      MvPolynomial.coeff_rename_mapDomain _ (Option.some_injective _)]
  · intro i _ hij
    split_ifs with hle
    · apply MvPolynomial.coeff_rename_eq_zero
      intro u hu
      have h1 := congrArg (fun d : Option σ →₀ ℕ => d none) hu
      have h2 := hle none
      simp [hnone] at h1 h2
      exact absurd (Nat.eq_of_mul_eq_mul_left hw (by omega)) hij
    · rfl
  · intro hj
    rw [Polynomial.notMem_support_iff.1 hj]
    simp

theorem coeff_degree_add_le_weighted {w : ℕ} (hw : 0 < w) (P : Polynomial (MvPolynomial σ k)) (j : ℕ)
    (hj : P.coeff j ≠ 0) : (P.coeff j).totalDegree + w * j ≤ (weightedSubstitution4 w P).totalDegree := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup (P.coeff j).support
    (MvPolynomial.support_nonempty.2 hj) (fun s => s.sum fun _ e => e)
  have hmem : m.mapDomain some + Finsupp.single none (w * j) ∈ (weightedSubstitution4 w P).support := by
    rw [MvPolynomial.mem_support_iff, weighted_embed_coeff hw]
    exact MvPolynomial.mem_support_iff.1 hm
  have := MvPolynomial.le_totalDegree hmem
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index rfl] at this
  rw [MvPolynomial.totalDegree, hmax]
  exact this

theorem weighted_embed_ne_zero {w : ℕ} (hw : 0 < w) {P : Polynomial (MvPolynomial σ k)} {j : ℕ} (hj :
    P.coeff j = 1) :
    weightedSubstitution4 w P ≠ 0 := by
  intro h
  have := weighted_embed_coeff hw P j 0
  rw [h, hj] at this
  simp at this

theorem weighted_embed_total_degree_le {w c : ℕ} (P : Polynomial (MvPolynomial σ k))
    (h : ∀ i ≤ P.natDegree,
        (P.coeff i).totalDegree + w * i ≤ c) : (weightedSubstitution4 w P).totalDegree ≤ c := by
  rw [weighted_embed_eq_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add
      (MvPolynomial.totalDegree_rename_le _ _)
    ?_).trans (h i (Polynomial.le_natDegree_of_mem_supp i hi)))
  rw [MvPolynomial.totalDegree_X_pow]

theorem total_degree_coeff_monic_factor_le {w : ℕ} (hw : 0 < w) {A B P : Polynomial (MvPolynomial σ k)} (hA :
    A.Monic)
    (hB : B.Monic) (hAB : A * B = P)
    (hP : ∀ i ≤ P.natDegree, (P.coeff i).totalDegree + w * i ≤ w * P.natDegree) (j : ℕ) :
    (A.coeff j).totalDegree ≤ w * A.natDegree := by
  have hANeZero4 := weighted_embed_ne_zero (w := w) hw hA.coeff_natDegree
  have hB0 := weighted_embed_ne_zero (w := w) hw hB.coeff_natDegree
  have hADeg := coeff_degree_add_le_weighted hw A _ (by rw [hA.coeff_natDegree]; exact one_ne_zero)
  have hBDeg := coeff_degree_add_le_weighted hw B _ (by rw [hB.coeff_natDegree]; exact one_ne_zero)
  rw [hA.coeff_natDegree, MvPolynomial.totalDegree_one] at hADeg
  rw [hB.coeff_natDegree, MvPolynomial.totalDegree_one] at hBDeg
  have hDeg := weighted_embed_total_degree_le (w := w) P hP
  rw [← hAB, map_mul, MvPolynomial.totalDegree_mul_of_isDomain hANeZero4 hB0, hA.natDegree_mul hB] at hDeg
  have hTotalDeg : (weightedSubstitution4 w A).totalDegree ≤ w * A.natDegree := by nlinarith
  by_cases hj : A.coeff j = 0
  · rw [hj, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  · exact le_trans (Nat.le_add_right _ _) ((coeff_degree_add_le_weighted hw A j hj).trans hTotalDeg)

end Weighted

section DomainLemmas
variable {R : Type*} [CommRing R] [IsDomain R]

theorem exists_monic_factors_of_not_irreducible {P : Polynomial R} (hP : P.Monic) (h : ¬Irreducible P) :
    ∃ A B : Polynomial R, A.Monic ∧ B.Monic ∧ A * B = P ∧
      ((0 < A.natDegree ∧ 0 < B.natDegree) ∨ A.natDegree + B.natDegree = 0) := by
  rw [hP.irreducible_iff_natDegree] at h
  push Not at h
  by_cases h1 : P = 1
  · exact ⟨1, 1, Polynomial.monic_one, Polynomial.monic_one, by rw [h1, mul_one], Or.inr (by simp)⟩
  · obtain ⟨A, B, hA, hB, hAB, hANeZero4, hB0⟩ := h h1
    exact ⟨A, B, hA, hB, hAB, Or.inl ⟨Nat.pos_of_ne_zero hANeZero4, Nat.pos_of_ne_zero hB0⟩⟩

theorem not_irreducible_of_monic_factorization {P A B : Polynomial R} (hA : A.Monic) (hB : B.Monic) (hAB : A *
    B = P)
    (h : (0 < A.natDegree ∧ 0 < B.natDegree) ∨ A.natDegree + B.natDegree = 0) : ¬Irreducible P := by
  have hP : P.Monic := hAB ▸ hA.mul hB
  rw [hP.irreducible_iff_natDegree]
  rintro ⟨h1, h2⟩
  rcases h with ⟨ha, hb⟩ | h
  · rcases h2 A B hA hB hAB with h | h <;> omega
  · exact h1 (Polynomial.eq_one_of_monic_natDegree_zero hP (by rw [← hAB, hA.natDegree_mul hB, h]))

end DomainLemmas

section ForGenericSequence
variable {σ : Type*} [Fintype σ] [DecidableEq σ] {D : ℕ}

def mono (e : σ → Fin (D + 1)) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun s => (e s : ℕ)

omit [DecidableEq σ] in
theorem mono_injective : Function.Injective (mono : (σ → Fin (D + 1)) → σ →₀ ℕ) := fun e e' h =>
  funext fun s => Fin.ext (by simpa [mono] using congrArg (fun d : σ →₀ ℕ => d s) h)

theorem sum_monomial_mono_eq {T : Type*} [CommRing T] (P : MvPolynomial σ T) (hP : P.totalDegree ≤ D) :
    ∑ e : σ → Fin (D + 1), MvPolynomial.monomial (mono e) (P.coeff (mono e)) = P := by
  classical
  ext m
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : ∀ s, m s ≤ D
  · have hMono : mono (fun s => (⟨m s, Nat.lt_succ_of_le (hm s)⟩ : Fin (D + 1))) = m := by
      ext s; simp [mono]
    rw [Finset.sum_eq_single (fun s => (⟨m s, Nat.lt_succ_of_le (hm s)⟩ : Fin (D + 1)))]
    · rw [hMono]; simp
    · intro e _ he
      simp only [ite_eq_right_iff]
      intro h
      exact absurd (mono_injective (h.trans hMono.symm)) he
    · intro h; exact absurd (Finset.mem_univ _) h
  · push Not at hm
    obtain ⟨s, hs⟩ := hm
    have h0 : P.coeff m = 0 := by
      by_contra h
      have h1 := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 h)
      have h2 : m s ≤ m.sum fun _ e => e := by
        by_cases hsMem17 : s ∈ m.support
        · exact Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _) hsMem17
        · rw [Finsupp.notMem_support_iff.1 hsMem17]; exact Nat.zero_le _
      omega
    rw [h0]
    exact Finset.sum_eq_zero fun e _ => by split_ifs with h <;> simp [h, h0]

def generic2 {T : Type*} [CommRing T] (d : ℕ) (c : Fin d → (σ → Fin (D + 1)) → T) :
    Polynomial (MvPolynomial σ T) :=
  Polynomial.X ^ d + ∑ j : Fin d,
    Polynomial.C (∑ e : σ → Fin (D + 1),
        MvPolynomial.monomial (mono e) (c j e)) * Polynomial.X ^ (j : ℕ)

theorem map_generic {T T' : Type*} [CommRing T] [CommRing T'] (f : T →+* T') (d : ℕ)
    (c : Fin d → (σ → Fin (D + 1)) → T) :
    (generic2 d c).map (MvPolynomial.map f) = generic2 d fun j e => f (c j e) := by
  simp [generic2, Polynomial.map_sum, MvPolynomial.map_monomial]

theorem generic_monic_and_natDegree {T : Type*} [CommRing T] [Nontrivial T] (d : ℕ) (c : Fin d → (σ → Fin (D +
    1)) → T) :
    (generic2 d c).Monic ∧ (generic2 d c).natDegree = d := by
  have hlt := Polynomial.degree_sum_fin_lt fun j : Fin d => ∑ e : σ → Fin (D + 1),
      MvPolynomial.monomial (mono e) (c j e)
  refine ⟨Polynomial.monic_X_pow_add hlt, ?_⟩
  rw [generic2, Polynomial.natDegree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
    Polynomial.natDegree_X_pow]

theorem eq_generic_of_monic_of_coeff_bound {T : Type*} [CommRing T] {A : Polynomial (MvPolynomial σ T)} (hA : A.Monic)
    (hD : ∀ j, (A.coeff j).totalDegree ≤ D) :
    A = generic2 (D := D) A.natDegree fun j e => (A.coeff j).coeff (mono e) := by
  conv_lhs => rw [hA.as_sum]
  rw [generic2, Fin.sum_univ_eq_sum_range (fun j => Polynomial.C (∑ e : σ → Fin (D + 1),
    MvPolynomial.monomial (mono e) ((A.coeff j).coeff (mono e))) * Polynomial.X ^ j)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_monomial_mono_eq _ (hD j)]

end ForGenericSequence

abbrev spec (σ : Type*) {k : Type*} [CommRing k] (ω : k) : MvPolynomial (Option σ) ℤ →+*
    MvPolynomial σ k :=
  (MvPolynomial.aeval fun o : Option σ => o.elim (MvPolynomial.C ω) (MvPolynomial.X : σ →
      MvPolynomial σ k)).toRingHom

section System
variable (σ : Type) [Fintype σ] [DecidableEq σ] (D a b : ℕ)

abbrev FactorizationVariables : Type := Option ((Fin a × (σ → Fin (D + 1))) ⊕ (Fin b × (σ → Fin (D + 1))))

def genericLeft : Polynomial (MvPolynomial σ (MvPolynomial (FactorizationVariables σ D a b) ℤ)) :=
  generic2 a fun j e => MvPolynomial.X (some (Sum.inl (j, e)))

def genericRight : Polynomial (MvPolynomial σ (MvPolynomial (FactorizationVariables σ D a b) ℤ)) :=
  generic2 b fun j e => MvPolynomial.X (some (Sum.inr (j, e)))

variable {σ D a b}

abbrev specNoneHom : MvPolynomial (Option σ) ℤ →+* MvPolynomial σ (MvPolynomial (FactorizationVariables σ D a b) ℤ) :=
  (MvPolynomial.aeval fun o : Option σ => o.elim (MvPolynomial.C (MvPolynomial.X none))
      MvPolynomial.X).toRingHom

def factorizationResidual (W : Polynomial (MvPolynomial (Option σ) ℤ)) : Polynomial (MvPolynomial σ (MvPolynomial
    (FactorizationVariables σ D a b) ℤ)) :=
  W.map specNoneHom - genericLeft σ D a b * genericRight σ D a b

def defectSupport (W : Polynomial (MvPolynomial (Option σ) ℤ)) : Finset (Σ _ : ℕ, σ →₀ ℕ) :=
  let Δ := factorizationResidual (D := D) (a := a) (b := b) W
  Δ.support.sigma fun i => (Δ.coeff i).support

def eqns (Φ : Polynomial ℤ) (W : Polynomial (MvPolynomial (Option σ) ℤ)) :
    Option (defectSupport (D := D) (a := a) (b := b) W) → MvPolynomial (FactorizationVariables σ D a b) ℤ
  | none => Polynomial.aeval (MvPolynomial.X none) Φ
  | some x => ((factorizationResidual W).coeff x.1.1).coeff x.1.2

theorem eqns_vanish_iff_factorization {L : Type*} [CommRing L] (Φ : Polynomial ℤ) (W : Polynomial (MvPolynomial
    (Option σ) ℤ))
    (y : FactorizationVariables σ D a b → L) :
    (∀ x, MvPolynomial.aeval y (eqns Φ W x) = 0) ↔ Polynomial.aeval (y none) Φ = 0 ∧
      W.map (spec σ (y none)) = generic2 a (fun j e => y (some (Sum.inl (j, e)))) *
        generic2 b (fun j e => y (some (Sum.inr (j, e)))) := by
  classical
  set P := generic2 (D := D) a (fun j e => y (some (Sum.inl (j, e)))) *
    generic2 (D := D) b (fun j e => y (some (Sum.inr (j, e))))
  have hMapEq : (factorizationResidual (D := D) (a := a) (b := b) W).map (MvPolynomial.map (MvPolynomial.aeval
      y).toRingHom) =
      W.map (spec σ (y none)) - P := by
    have e : (MvPolynomial.map (MvPolynomial.aeval y).toRingHom).comp specNoneHom = spec σ (y none) :=
      MvPolynomial.ringHom_ext (fun r => by simp) (fun o => by cases o <;> simp)
    rw [factorizationResidual, Polynomial.map_sub, Polynomial.map_mul, genericLeft, genericRight, map_generic, map_generic,
      Polynomial.map_map, e]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X, P]
  have hCoeffEval3 : ∀ i m,
      MvPolynomial.aeval y (((factorizationResidual (D := D) (a := a) (b := b) W).coeff i).coeff m) =
      ((W.map (spec σ (y none)) - P).coeff i).coeff m := by
    intro i m
    rw [← hMapEq, Polynomial.coeff_map, MvPolynomial.coeff_map]
    rfl
  have hΦ : MvPolynomial.aeval y (eqns (D := D) (a := a) (b := b) Φ W none) = Polynomial.aeval (y
      none) Φ := by
    change MvPolynomial.aeval y (Polynomial.aeval (MvPolynomial.X none) Φ) = _
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  constructor
  · intro h
    refine ⟨hΦ ▸ h none, ?_⟩
    rw [← sub_eq_zero]
    ext i m
    suffices MvPolynomial.aeval y (((factorizationResidual (D := D) (a := a) (b := b) W).coeff i).coeff m) = 0 by
      rw [hCoeffEval3] at this; simpa using this
    by_cases hx : (⟨i, m⟩ : Σ _ : ℕ, σ →₀ ℕ) ∈ defectSupport (D := D) (a := a) (b := b) W
    · exact h (some ⟨_, hx⟩)
    · have h0 : ((factorizationResidual (D := D) (a := a) (b := b) W).coeff i).coeff m = 0 := by
        by_contra hNonzero
        apply hx
        rw [defectSupport, Finset.mem_sigma]
        exact ⟨Polynomial.mem_support_iff.2 fun h => hNonzero (by rw [h]; simp),
            MvPolynomial.mem_support_iff.2 hNonzero⟩
      rw [h0, map_zero]
  · rintro ⟨h1, h2⟩ (_ | ⟨⟨i, m⟩, _⟩)
    · rw [hΦ, h1]
    · change MvPolynomial.aeval y (((factorizationResidual W).coeff i).coeff m) = 0
      rw [hCoeffEval3, h2, sub_self]
      simp

end System

section TranscendenceBasisAlgSize
variable {σ : Type} {U : Type*}

theorem coeff_norm_spec_le (u : U) (P : MvPolynomial (Option σ) ℤ) :
    mvPolynomialCoeffSum (mvPolynomialCoeffSum Int.natAbs) (MvPolynomial.aeval (fun o : Option σ =>
      o.elim (MvPolynomial.C (MvPolynomial.X u)) MvPolynomial.X) P : MvPolynomial σ (MvPolynomial U
          ℤ)) ≤
      ∑ d ∈ P.support, (P.coeff d).natAbs := by
  have h1 := is_nat_seminorm_nat_abs.mvPolynomial_lift (σ := U)
  refine (h1.mvPolynomial_lift (σ := σ)).map_aeval_le _ (fun o => ?_) (fun c => ?_) P
  · cases o with
    | none => exact (mv_coeff_norm_C_le h1.zero _).trans (mv_coeff_norm_X_le rfl (by simp) u)
    | some s => exact mv_coeff_norm_X_le h1.zero h1.one_le s
  · have e : ((c : MvPolynomial σ (MvPolynomial U ℤ))) = MvPolynomial.C (MvPolynomial.C c) := by
      simp
    rw [eq_intCast, e]
    exact (mv_coeff_norm_C_le h1.zero _).trans (mv_coeff_norm_C_le rfl c)

theorem coeff_degree_spec_le (u : U) (P : MvPolynomial (Option σ) ℤ) :
    mvPolynomialCoeffDegree MvPolynomial.totalDegree (MvPolynomial.aeval (fun o : Option σ =>
      o.elim (MvPolynomial.C (MvPolynomial.X u)) MvPolynomial.X) P : MvPolynomial σ (MvPolynomial U
          ℤ)) ≤
      P.totalDegree := by
  have d1 := is_degree_bound_total_degree (R := ℤ) (σ := U)
  refine (d1.mvPolynomial_lift (σ := σ)).map_aeval_le _ (fun o => ?_) (fun c => ?_) P
  · cases o with
    | none => exact (mv_coeff_degree_C_le d1.zero _).trans ((MvPolynomial.totalDegree_X u).le)
    | some s => exact (mv_coeff_degree_X_le_zero d1.zero d1.one s).trans (Nat.zero_le _)
  · have e : ((c : MvPolynomial σ (MvPolynomial U ℤ))) = MvPolynomial.C (MvPolynomial.C c) := by
      simp
    rw [eq_intCast, e]
    exact Nat.le_zero.1 ((mv_coeff_degree_C_le d1.zero _).trans (MvPolynomial.totalDegree_C c).le)

theorem poly_coeff_norm_spec_le {g : ℕ} (u : U) (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW :
    UnivariateCoefficientBound g W) :
    polynomialCoeffSum (mvPolynomialCoeffSum (mvPolynomialCoeffSum Int.natAbs)) (W.map (MvPolynomial.aeval (fun o : Option σ =>
      o.elim (MvPolynomial.C (MvPolynomial.X u)) MvPolynomial.X) :
        MvPolynomial (Option σ) ℤ →ₐ[ℤ] MvPolynomial σ (MvPolynomial U ℤ)).toRingHom) ≤
      (W.natDegree + 1) * 2 ^ g := by
  have h2 := (is_nat_seminorm_nat_abs.mvPolynomial_lift (σ := U)).mvPolynomial_lift (σ := σ)
  rw [coeff_norm_eq_sum_of_support_subset7 h2.zero ((Polynomial.support_map_subset _ _).trans
    Polynomial.supp_subset_range_natDegree_succ)]
  calc _ ≤ ∑ i ∈ Finset.range (W.natDegree + 1), 2 ^ g := Finset.sum_le_sum fun i _ => by
        rw [Polynomial.coeff_map]; exact (coeff_norm_spec_le u _).trans (hW.2 i).2
    _ = (W.natDegree + 1) * 2 ^ g := by simp

theorem poly_coeff_degree_spec_le {g : ℕ} (u : U) (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW :
    UnivariateCoefficientBound g W) :
    polynomialCoeffDegree (mvPolynomialCoeffDegree MvPolynomial.totalDegree) (W.map (MvPolynomial.aeval (fun o : Option σ =>
      o.elim (MvPolynomial.C (MvPolynomial.X u)) MvPolynomial.X) :
        MvPolynomial (Option σ) ℤ →ₐ[ℤ] MvPolynomial σ (MvPolynomial U ℤ)).toRingHom) ≤ g := by
  have d2 := (is_degree_bound_total_degree (R := ℤ) (σ := U)).mvPolynomial_lift (σ := σ)
  refine (coeff_degree_le_iff d2.zero).2 fun i => ?_
  rw [Polynomial.coeff_map]
  exact (coeff_degree_spec_le u _).trans (hW.2 i).1

variable [Fintype σ] [DecidableEq σ] {D : ℕ}

theorem generic_coeff_norm_le (d : ℕ) (c : Fin d → (σ → Fin (D + 1)) → U) :
    polynomialCoeffSum (mvPolynomialCoeffSum (mvPolynomialCoeffSum Int.natAbs)) (generic2 (D := D) d fun j e => (MvPolynomial.X (c j e) :
        MvPolynomial U ℤ)) ≤
      1 + d * (D + 1) ^ Fintype.card σ := by
  have h1 := is_nat_seminorm_nat_abs.mvPolynomial_lift (σ := U)
  have h2 := h1.mvPolynomial_lift (σ := σ)
  have h3 := h2.polynomial_lift
  have hXPowBound : ∀ n, polynomialCoeffSum (mvPolynomialCoeffSum (mvPolynomialCoeffSum Int.natAbs))
      (Polynomial.X ^ n : Polynomial (MvPolynomial σ (MvPolynomial U ℤ))) ≤ 1 := fun n =>
    (h3.twice_pow_le _ n).trans (pow_le_one₀ (Nat.zero_le _) (coeff_norm_X_le2 h2.zero h2.one_le))
  have hCoeffEval3 : ∀ j, mvPolynomialCoeffSum (mvPolynomialCoeffSum Int.natAbs) (∑ e : σ → Fin (D + 1),
      MvPolynomial.monomial (mono e) (MvPolynomial.X (c j e) : MvPolynomial U ℤ)) ≤ (D + 1) ^
          Fintype.card σ := by
    intro j
    refine (h2.val_sum_le_log_card _ _).trans ?_
    calc _ ≤ ∑ _e : σ → Fin (D + 1), 1 := Finset.sum_le_sum fun e _ =>
          (mv_coeff_norm_monomial_le h1.zero _ _).trans (mv_coeff_norm_X_le rfl (by simp) _)
      _ = (D + 1) ^ Fintype.card σ := by simp
  rw [generic2]
  refine (h3.add_le _ _).trans (Nat.add_le_add (hXPowBound d) ((h3.val_sum_le_log_card _ _).trans ?_))
  calc _ ≤ ∑ _j : Fin d, (D + 1) ^ Fintype.card σ := Finset.sum_le_sum fun j _ =>
        (h3.mul_le _ _).trans ((Nat.mul_le_mul ((coeff_norm_C_le3 h2.zero _).trans (hCoeffEval3 j)) (hXPowBound
            _)).trans
          (by rw [mul_one]))
    _ = d * (D + 1) ^ Fintype.card σ := by simp

theorem generic_coeff_degree_le (d : ℕ) (c : Fin d → (σ → Fin (D + 1)) → U) :
    polynomialCoeffDegree (mvPolynomialCoeffDegree MvPolynomial.totalDegree)
      (generic2 (D := D) d fun j e => (MvPolynomial.X (c j e) : MvPolynomial U ℤ)) ≤ 1 := by
  have d1 := is_degree_bound_total_degree (R := ℤ) (σ := U)
  have d2 := d1.mvPolynomial_lift (σ := σ)
  have d3 := d2.polynomial_lift
  have hXPowBound : ∀ n, polynomialCoeffDegree (mvPolynomialCoeffDegree MvPolynomial.totalDegree)
      (Polynomial.X ^ n : Polynomial (MvPolynomial σ (MvPolynomial U ℤ))) ≤ 0 := fun n =>
    (d3.twice_pow_le _ n).trans (by rw [Nat.le_zero.1 (coeff_degree_X_le_zero d2.zero d2.one), mul_zero])
  rw [generic2]
  refine (d3.add_le _ _).trans (max_le ((hXPowBound d).trans (Nat.zero_le _)) (d3.val_sum_le_log_card _ _ fun j _ =>
      ?_))
  refine (d3.mul_le _ _).trans ?_
  rw [Nat.le_zero.1 (hXPowBound _), Nat.add_zero]
  exact (coeff_degree_C_le d2.zero _).trans (d2.val_sum_le_log_card _ _ fun e _ =>
    (mv_coeff_degree_monomial_le d1.zero _ _).trans (MvPolynomial.totalDegree_X _).le)

end TranscendenceBasisAlgSize

section GrowthBounds3
variable {σ : Type} [Fintype σ] [DecidableEq σ] {D a b : ℕ}

theorem coeff_norm_factorization_residual_le {g : ℕ} (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW : UnivariateCoefficientBound g W) :
    polynomialCoeffSum (mvPolynomialCoeffSum (mvPolynomialCoeffSum Int.natAbs)) (factorizationResidual (D := D) (a := a) (b := b) W) ≤ (W.natDegree +
        1) * 2 ^ g +
      (1 + a * (D + 1) ^ Fintype.card σ) * (1 + b * (D + 1) ^ Fintype.card σ) := by
  have h3 := ((is_nat_seminorm_nat_abs.mvPolynomial_lift (σ := FactorizationVariables σ D a b)).mvPolynomial_lift (σ := σ)).polynomial_lift
  rw [factorizationResidual]
  exact (h3.scheme_sub_le_sum_pair _ _).trans (Nat.add_le_add (poly_coeff_norm_spec_le _ W hW)
    ((h3.mul_le _ _).trans (Nat.mul_le_mul (generic_coeff_norm_le _ _) (generic_coeff_norm_le _ _))))

theorem defect_coeff_degree_le {g : ℕ} (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW : UnivariateCoefficientBound g W) :
    polynomialCoeffDegree (mvPolynomialCoeffDegree MvPolynomial.totalDegree) (factorizationResidual (D := D) (a := a) (b := b) W) ≤ g + 2 := by
  have d3 := ((is_degree_bound_total_degree (R := ℤ) (σ := FactorizationVariables σ D a b)).mvPolynomial_lift (σ := σ)).polynomial_lift
  rw [factorizationResidual]
  refine (d3.scheme_sub_le_sum_pair _ _).trans (max_le ((poly_coeff_degree_spec_le _ W hW).trans (Nat.le_add_right _ _)) ?_)
  exact (d3.mul_le _ _).trans ((Nat.add_le_add (generic_coeff_degree_le _ _) (generic_coeff_degree_le _ _)).trans (by
      omega))

theorem defect_support_card_le (W : Polynomial (MvPolynomial (Option σ) ℤ)) :
    (defectSupport (D := D) (a := a) (b := b) W).card ≤
      polynomialCoeffSum (mvPolynomialCoeffSum (mvPolynomialCoeffSum Int.natAbs)) (factorizationResidual (D := D) (a := a) (b := b) W) := by
  have hpos : ∀ x : MvPolynomial (FactorizationVariables σ D a b) ℤ,
      x ≠ 0 → 1 ≤ mvPolynomialCoeffSum Int.natAbs x := fun x hx =>
    (Finset.card_pos.2 (MvPolynomial.support_nonempty.2 hx)).trans_le
      (mv_support_card_le_coeff_norm (fun c hc => Int.natAbs_pos.2 hc) x)
  rw [defectSupport, Finset.card_sigma, polynomialCoeffSum]
  exact Finset.sum_le_sum fun i _ => mv_support_card_le_coeff_norm hpos _

theorem factorization_equations_bound {g : ℕ} (Φ : Polynomial ℤ) (W : Polynomial (MvPolynomial (Option σ) ℤ)) (hW :
    UnivariateCoefficientBound g W)
    (hDegLe53 : Φ.natDegree ≤ g) (hCoeffBound46 : ∀ i, (Φ.coeff i).natAbs ≤ 2 ^ g) (x) :
    (eqns (D := D) (a := a) (b := b) Φ W x).totalDegree ≤ g + 2 ∧
      mvPolynomialCoeffSum Int.natAbs (eqns (D := D) (a := a) (b := b) Φ W x) ≤ (g + 1) * 2 ^ g +
        (1 + a * (D + 1) ^ Fintype.card σ) * (1 + b * (D + 1) ^ Fintype.card σ) := by
  have h1 := is_nat_seminorm_nat_abs.mvPolynomial_lift (σ := FactorizationVariables σ D a b)
  have d1 := is_degree_bound_total_degree (R := ℤ) (σ := FactorizationVariables σ D a b)
  have e : ∀ c : ℤ,
      algebraMap ℤ (MvPolynomial (FactorizationVariables σ D a b) ℤ) c = MvPolynomial.C c := fun c => by
    rw [eq_intCast]; simp
  have hc : ∀ c : ℤ,
      mvPolynomialCoeffSum Int.natAbs (algebraMap ℤ (MvPolynomial (FactorizationVariables σ D a b) ℤ) c) ≤ c.natAbs := fun c =>
      by
    rw [e]; exact mv_coeff_norm_C_le rfl c
  rcases x with _ | ⟨⟨i, m⟩, _⟩
  · refine ⟨(d1.polynomial_aeval_le _ (MvPolynomial.totalDegree_X _).le (fun c => by
      rw [eq_intCast, show ((c : MvPolynomial (FactorizationVariables σ D a b) ℤ)) = MvPolynomial.C c by simp,
        MvPolynomial.totalDegree_C]) Φ).trans (by omega), ?_⟩
    refine (h1.polynomial_aeval_le _ (mv_coeff_norm_X_le rfl (by simp) _) hc Φ).trans (le_trans ?_
        (Nat.le_add_right _ _))
    calc _ ≤ ∑ _i ∈ Finset.range (Φ.natDegree + 1), 2 ^ g := Finset.sum_le_sum fun i _ => hCoeffBound46 i
      _ = (Φ.natDegree + 1) * 2 ^ g := by simp
      _ ≤ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ (by omega)
  · have d2 := d1.mvPolynomial_lift (σ := σ)
    have hn := hW.1
    refine ⟨le_trans ((mv_coeff_degree_le_iff d1.zero).1 ((coeff_degree_le_iff d2.zero).1 (defect_coeff_degree_le W hW) i)
        m) le_rfl, ?_⟩
    refine (mv_coeff_le_coeff_norm h1.zero _ m).trans ((coeff_le_coeff_norm2 h1.mvPolynomial_lift.zero _ i).trans ((coeff_norm_factorization_residual_le W
        hW).trans ?_))
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

end GrowthBounds3

end FactorizationEquations
end ArithmeticCore.Specialization12
