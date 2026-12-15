/- Reading edition
Shows that an integral linear shift of coordinates fixing the first one preserves bounded
polynomials, divisibility, evaluation and algebraic independence, then rebuilds an
imported model so its discriminant gains a nonzero leading coefficient.
-/

module
public import P.AbelianHeights.L.LinearCoordinateShiftAlgebra
public import P.Vojta.B.BoundedIntegerPolynomialClosure
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.LeadingCoeffNormalization

open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.primalityImpliesLift

section TranscendenceBasisAlgSize
variable {σ τ : Type}

theorem bounded_mono201 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P P).1 h hP

theorem bounded_zero (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) := (polynomial_bound_properties2 σ σ g g 0 0).2.1

theorem bounded_X (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := (polynomial_bound_properties2 σ σ 0 0 0 0).2.2.1 i

theorem bounded_C {g : ℕ} (m : ℤ) (h : m.natAbs ≤ 2 ^ g) : Bounded2 g (C m : MvPolynomial σ ℤ) :=
  (polynomial_bound_properties2 σ σ g g 0 0).2.2.2.1 m h

theorem bounded_neg2 {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) : Bounded2 g (-P) :=
  (polynomial_bound_properties2 σ σ g g P P).2.2.2.2.1 h

theorem bounded_add2 {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g Q) :
    Bounded2 (g + 1) (P + Q) :=
  (polynomial_bound_properties2 σ σ g g P Q).2.2.2.2.2.1 hP hQ

theorem bounded_mul55 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  (polynomial_bound_properties2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem bounded_rename49 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (f : σ → τ) : Bounded2 g (rename f P) :=
  (polynomial_bound_properties2 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem bounded_aeval {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, Bounded2 g' (f i)) : Bounded2 (g + g * g') (aeval f P) :=
  (polynomial_bound_properties2 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

theorem univariateCoefficientBound_mono15 {g g' : ℕ} {p : Polynomial (MvPolynomial σ ℤ)} (hp : UnivariateCoefficientBound g p) (h : g ≤ g') :
    UnivariateCoefficientBound g' p :=
  ⟨hp.1.trans h, fun k => bounded_mono201 h (hp.2 k)⟩

theorem univariateCoefficientBound_C4 {g : ℕ} {a : MvPolynomial σ ℤ} (h : Bounded2 g a) : UnivariateCoefficientBound g (Polynomial.C a) := by
  refine ⟨by rw [Polynomial.natDegree_C]; exact Nat.zero_le _, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  · exact h
  · exact bounded_zero g

theorem univariateCoefficientBound_X_sub_C2 {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    UnivariateCoefficientBound g (Polynomial.X - Polynomial.C (X i : MvPolynomial σ ℤ)) := by
  refine ⟨by rw [Polynomial.natDegree_X_sub_C]; exact hg, fun k => ?_⟩
  rcases k with _ | _ | k
  · simpa using bounded_mono201 hg (bounded_neg2 (bounded_X (σ := σ) i))
  · simpa using bounded_C (σ := σ) (g := g) 1 (by simp [Nat.one_le_two_pow])
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, if_neg (by omega), if_neg (by omega),
      sub_zero]
    exact bounded_zero g

theorem le_two_pow (s : ℕ) : s ≤ 2 ^ s := by
  induction s with
  | zero => simp
  | succ k ih =>
    have : 0 < 2 ^ k := by positivity
    rw [pow_succ]
    omega

end TranscendenceBasisAlgSize

variable {n : ℕ}

theorem bounded_shift {g : ℕ} (hg : 1 ≤ g) (c : Fin (n + 2) → ℤ) (hc : ∀ i, (c i).natAbs ≤ 2 ^ g)
    {P : MvPolynomial (Fin (n + 2)) ℤ} (hP : Bounded2 g P) : Bounded2 (g + g * (2 * g + 1)) (shift ℤ c P) := by
  refine bounded_aeval hP _ fun i => ?_
  have h1 : Bounded2 (g + g) (X i : MvPolynomial (Fin (n + 2)) ℤ) := bounded_mono201 (by omega) (bounded_X i)
  have h2 : Bounded2 (g + g) (C ((c i : ℤ) : ℤ) * X 0 : MvPolynomial (Fin (n + 2)) ℤ) :=
    bounded_mul55 (bounded_C _ (by simpa using hc i)) (bounded_mono201 hg (bounded_X 0))
  have h3 := bounded_add2 h1 h2
  rwa [← two_mul] at h3

theorem univariate_coefficient_bound_shift {g : ℕ} (hg : 1 ≤ g) (c : Fin (n + 2) → ℤ) (hc : ∀ i, (c i).natAbs ≤ 2 ^ g)
    {p : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)} (hp : UnivariateCoefficientBound g p) :
    UnivariateCoefficientBound (g + g * (2 * g + 1)) (p.map (shift ℤ c).toRingHom) :=
  ⟨Polynomial.natDegree_map_le.trans (hp.1.trans (Nat.le_add_right _ _)), fun k => by
    rw [Polynomial.coeff_map]
    exact bounded_shift hg c hc (hp.2 k)⟩

theorem map_shift_dvd_iff (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) {F P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)} :
    F.map (shift ℤ c).toRingHom ∣ P ↔ F ∣ P.map (shift ℤ (-c)).toRingHom := by
  have h1 : ∀ Q, shift ℤ c (shift ℤ (-c) Q) = Q := fun Q => by
    rw [← AlgHom.comp_apply, shift_comp_shift_neg c hc, AlgHom.id_apply]
  have h2 : ∀ Q, shift ℤ (-c) (shift ℤ c Q) = Q := fun Q => by
    rw [← AlgHom.comp_apply, shift_neg_comp_shift c hc, AlgHom.id_apply]
  have e1 : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
      (P.map (shift ℤ (-c)).toRingHom).map (shift ℤ c).toRingHom = P := fun P => by
    ext k : 1
    simp [Polynomial.coeff_map, h1]
  have e2 : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
      (P.map (shift ℤ c).toRingHom).map (shift ℤ (-c)).toRingHom = P := fun P => by
    ext k : 1
    simp [Polynomial.coeff_map, h2]
  constructor
  · intro h
    have := Polynomial.map_dvd (shift ℤ (-c)).toRingHom h
    rwa [e2] at this
  · intro h
    have := Polynomial.map_dvd (shift ℤ c).toRingHom h
    rwa [e1] at this

theorem eval2_move_eq_map_shift_neg {S : Type} [CommRing S] (c : Fin (n + 2) → ℤ) (t : Fin (n + 2) → S)
    (P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (y : S) :
    P.eval₂ (aeval (move c t)).toRingHom y = (P.map (shift ℤ (-c)).toRingHom).eval₂ (aeval t).toRingHom y := by
  rw [Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext fun Q => by simp [aeval_shift_neg_eq_move]

section Field
variable {L : Type} [Field L] [CharZero L]

theorem aeval_ne_zero_of_algebraicIndependent5 {t : Fin (n + 2) → L} (h : AlgebraicIndependent ℚ t) {P : MvPolynomial (Fin (n + 2)) ℤ}
    (hP : P ≠ 0) : aeval t P ≠ 0 := by
  intro h0
  apply hP
  have h1 : aeval t (map (algebraMap ℤ ℚ) P) = aeval t (0 : MvPolynomial (Fin (n + 2)) ℚ) := by
    rw [aeval_map_algebraMap, h0, map_zero]
  have hinj : Function.Injective (algebraMap ℤ ℚ) := by
    rw [algebraMap_int_eq]
    exact Int.cast_injective
  exact MvPolynomial.map_injective (f := algebraMap ℤ ℚ) hinj ((h h1).trans (map_zero _).symm)

theorem algebraicIndependent_move (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) {t : Fin (n + 2) → L} (h : AlgebraicIndependent ℚ t) :
    AlgebraicIndependent ℚ (move c t) := by
  rw [algebraicIndependent_iff_injective_aeval] at h ⊢
  have e : (aeval (move c t) : MvPolynomial (Fin (n + 2)) ℚ →ₐ[ℚ] L) = (aeval t).comp (shift ℚ (-c)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [aeval_shift_neg_eq_move]
  rw [e]
  exact h.comp (shift_injective2 (R := ℚ) (-c) (by simp [hc]))

end Field

section Change
variable {ι α β γ K L : Type} [Fintype α] [Fintype β] [Field K] [Field L] [CharZero L] [Algebra K L]
  {s ρ : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} {T : L}

def shiftedForms (c : Fin (n + 2) → ℤ) (ℓ : Fin (n + 2) → β × α × α → ℤ) : Fin (n + 2) → β × α × α → ℤ :=
  fun j q => ℓ j q - c j * ℓ 0 q

theorem forms_shiftedForms_eq_move (c : Fin (n + 2) → ℤ) (ℓ : Fin (n + 2) → β × α × α → ℤ) {S : Type} [CommRing S]
    (x : Option ι → S) : forms2 (shiftedForms c ℓ) ρ θ u x = move c (forms2 ℓ ρ θ u x) := by
  funext j
  simp only [forms2, shiftedForms, move]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  funext q
  ring

def shiftedGenerators (M : ImportedModel s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) :
    Fin (M.N + (n + 2)) → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
  Fin.addCases (fun k => (M.polys4 k).map (shift ℤ c).toRingHom) fun j => Polynomial.C (shift ℤ c M.Δ * X j)

def shiftedEquations (M : ImportedModel s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) :
    Fin (M.N + (n + 2)) → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
  Fin.addCases (fun k => (M.eqn k).map (shift ℤ c).toRingHom) fun j => Polynomial.X - Polynomial.C (X j)

def ratio_scalar_descends (M : ImportedModel s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (j : Fin (n + 2)) : MvPolynomial (Fin M.N) ℤ :=
  X (M.base j) - C (c j) * X (M.base 0)

def shiftedRelation2 (M : ImportedModel s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (i : ℕ) : MvPolynomial (Fin (M.N + (n + 2))) ℤ :=
  if h : i < n + 2 then X (Fin.natAdd M.N ⟨i, h⟩) - rename (Fin.castAdd (n + 2)) (ratio_scalar_descends M c ⟨i, h⟩)
  else rename (Fin.castAdd (n + 2)) (M.rel (i - (n + 2)))

theorem value_base (M : ImportedModel s ρ w θ u v T n) (j : Fin (n + 2)) :
    M.value2 (M.base j) = forms2 M.ℓ ρ θ u (transcendentalExtension T w) j := by
  have hΔ := aeval_ne_zero_of_algebraicIndependent5 M.indep M.ne_zero.2.2.1
  rw [ImportedModel.value2, M.baseEval.1 j, mul_div_cancel_left₀ _ hΔ]

theorem shifted_generator_ratios_eq_extend (M : ImportedModel s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) :
    (fun k => (shiftedGenerators M c k).eval₂ (aeval (forms2 (shiftedForms c M.ℓ) ρ θ u (transcendentalExtension T w))).toRingHom M.y /
      aeval (forms2 (shiftedForms c M.ℓ) ρ θ u (transcendentalExtension T w)) (shift ℤ c M.Δ)) =
      extend2 M.value2 fun j => map (Int.castRingHom ℚ) (ratio_scalar_descends M c j) := by
  have hΔ := aeval_ne_zero_of_algebraicIndependent5 M.indep M.ne_zero.2.2.1
  funext k
  rw [forms_shiftedForms_eq_move, aeval_move_shift c hc]
  induction k using Fin.addCases with
  | left k =>
    rw [extend_castAdd]
    simp only [shiftedGenerators, Fin.addCases_left]
    rw [eval2_map_shift_move c hc]
    rfl
  | right j =>
    rw [extend_natAdd, ← algebraMap_int_eq, aeval_map_algebraMap]
    simp only [shiftedGenerators, Fin.addCases_right, Polynomial.eval₂_C]
    simp [ratio_scalar_descends, move, aeval_move_shift c hc, value_base, hΔ]

def change (M : ImportedModel s ρ w θ u v T n) (c : Fin (n + 2) → ℤ) (hc : c 0 = 0) (hcs : ∀ j, (c j).natAbs ≤ s)
    (s' : ℕ) (hs' : s + s * (2 * s + 1) + 4 ≤ s') : ImportedModel s' ρ w θ u v T n where
  wt := M.wt
  F := M.F.map (shift ℤ c).toRingHom
  Δ := shift ℤ c M.Δ
  num o := (M.num o).map (shift ℤ c).toRingHom
  ℓ := shiftedForms c M.ℓ
  lead := M.lead
  N := M.N + (n + 2)
  polys4 := shiftedGenerators M c
  eqn := shiftedEquations M c
  base j := Fin.natAdd M.N j
  product q := Fin.castAdd (n + 2) (M.product q)
  rel := shiftedRelation2 M c
  off := M.off
  y := M.y
  size := by
    obtain ⟨hs1, hF, hΔ, hnum, hℓ, hoff, hN, hNum, hrel, hRel⟩ := M.size
    have hs0 : 1 ≤ s := by have := M.ne_zero.1; omega
    have hss : s ≤ s * (2 * s + 1) := Nat.le_mul_of_pos_right s (by omega)
    have hsq : s * s ≤ s * (2 * s + 1) := Nat.mul_le_mul_left s (by omega)
    have h2 : ∀ j, (c j).natAbs ≤ 2 ^ s := fun j => (hcs j).trans (le_two_pow s)
    have hB : s + s * (2 * s + 1) ≤ s' := by omega
    have hDiv := bounded_shift hs0 c h2 hΔ
    have hBounded : ∀ j, Bounded2 (s + 2) (ratio_scalar_descends M c j) := fun j => by
      rw [ratio_scalar_descends, sub_eq_add_neg]
      exact bounded_add2 (bounded_mono201 (by omega) (bounded_X _))
        (bounded_neg2 (bounded_mul55 (bounded_C _ (h2 j)) (bounded_X _)))
    refine ⟨by omega, univariateCoefficientBound_mono15 (univariate_coefficient_bound_shift hs0 c h2 hF) hB, bounded_mono201 hB hDiv,
      fun o => univariateCoefficientBound_mono15 (univariate_coefficient_bound_shift hs0 c h2 (hnum o)) hB, fun j q => ?_,
      bounded_mono201 (by omega) hoff, by omega, fun k => ?_, fun i => ?_, fun i hi => ?_⟩
    · simp only [shiftedForms]
      refine (Int.natAbs_sub_le _ _).trans ?_
      rw [Int.natAbs_mul]
      have := Nat.mul_le_mul (hcs j) (hℓ 0 q)
      have := hℓ j q
      omega
    · induction k using Fin.addCases with
      | left k =>
        simp only [shiftedGenerators, shiftedEquations, Fin.addCases_left]
        exact ⟨univariateCoefficientBound_mono15 (univariate_coefficient_bound_shift hs0 c h2 (hNum k).1) hB,
          univariateCoefficientBound_mono15 (univariate_coefficient_bound_shift hs0 c h2 (hNum k).2) hB⟩
      | right j =>
        simp only [shiftedGenerators, shiftedEquations, Fin.addCases_right]
        exact ⟨univariateCoefficientBound_C4 (bounded_mono201 (by omega) (bounded_mul55 hDiv (bounded_X j))),
          univariateCoefficientBound_X_sub_C2 (by omega) j⟩
    · simp only [shiftedRelation2]
      split_ifs with h
      · rw [sub_eq_add_neg]
        exact bounded_mono201 (by omega) (bounded_add2 (bounded_mono201 (by omega) (bounded_X _))
          (bounded_neg2 (bounded_rename49 (hBounded _) _)))
      · exact bounded_mono201 (by omega) (bounded_rename49 (hrel _) _)
    · simp only [shiftedRelation2]
      rw [dif_neg (by omega), hRel _ (by omega), map_zero]
  ne_zero := ⟨M.ne_zero.1, M.ne_zero.2.1,
    fun h => M.ne_zero.2.2.1 (shift_injective2 c hc (h.trans (map_zero _).symm)), M.ne_zero.2.2.2⟩
  monic := by
    refine ⟨M.monic.1.map _, fun k => ?_⟩
    induction k using Fin.addCases with
    | left k => simp only [shiftedEquations, Fin.addCases_left]; exact (M.monic.2 k).map _
    | right j => simp only [shiftedEquations, Fin.addCases_right]; exact Polynomial.monic_X_sub_C _
  homogeneous := by
    have hd : (shift ℤ c M.Δ).totalDegree = M.Δ.totalDegree := (isHomogeneous_shift c M.homogeneous.1).totalDegree
      fun h => M.ne_zero.2.2.1 (shift_injective2 c hc (h.trans (map_zero _).symm))
    have hinj : Function.Injective (shift ℤ c).toRingHom := shift_injective2 c hc
    refine ⟨by rw [hd]; exact isHomogeneous_shift c M.homogeneous.1, fun i hi => ?_, fun o i => ?_⟩
    · rw [Polynomial.natDegree_map_eq_of_injective hinj] at hi ⊢
      rw [Polynomial.coeff_map]
      exact isHomogeneous_shift c (M.homogeneous.2.1 i hi)
    · rw [Polynomial.coeff_map, hd]
      rcases M.homogeneous.2.2 o i with h | ⟨d, hDegree26, hEq64⟩
      · left
        rw [h, map_zero]
      · exact Or.inr ⟨d, hDegree26, isHomogeneous_shift c hEq64⟩
  separable := by
    have := Ideal.mem_map_of_mem (Polynomial.mapRingHom (shift ℤ c).toRingHom) M.separable
    rw [Ideal.map_span, Set.image_pair] at this
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_C] at this
    rwa [← Polynomial.derivative_map] at this
  indep := by
    rw [forms_shiftedForms_eq_move]
    exact algebraicIndependent_move c hc M.indep
  minimal := fun P => by
    rw [forms_shiftedForms_eq_move, eval2_move_eq_map_shift_neg, M.minimal, map_shift_dvd_iff c hc]
  hEval55 := fun o => by
    rw [forms_shiftedForms_eq_move, eval2_map_shift_move c hc, aeval_move_shift c hc]
    exact M.hEval55 o
  unit := by
    obtain ⟨i, j, a, k, h⟩ := M.unit
    refine ⟨i, j, a.map (shift ℤ c).toRingHom, k, ?_⟩
    rw [forms_shiftedForms_eq_move, eval2_map_shift_move c hc, aeval_move_shift c hc]
    exact h
  baseEval := by
    refine ⟨fun j => ?_, fun q => ?_⟩
    · simp only [shiftedGenerators, Fin.addCases_right, Polynomial.eval₂_C]
      rw [forms_shiftedForms_eq_move]
      simp [aeval_move_shift c hc]
    · simp only [shiftedGenerators, Fin.addCases_left]
      rw [forms_shiftedForms_eq_move, eval2_map_shift_move c hc, aeval_move_shift c hc]
      exact M.baseEval.2 q
  eqnEval := by
    have hΔ := aeval_ne_zero_of_algebraicIndependent5 M.indep M.ne_zero.2.2.1
    intro k
    rw [forms_shiftedForms_eq_move]
    induction k using Fin.addCases with
    | left k =>
      simp only [shiftedEquations, shiftedGenerators, Fin.addCases_left]
      rw [eval2_map_shift_move c hc, eval2_map_shift_move c hc, aeval_move_shift c hc]
      exact M.eqnEval k
    | right j =>
      simp only [shiftedEquations, shiftedGenerators, Fin.addCases_right]
      simp [aeval_move_shift c hc, hΔ]
  relations := by
    rw [shifted_generator_ratios_eq_extend M c hc]
    refine ker_aeval_extend_relations _ _ (fun i => map (Int.castRingHom ℚ) (M.rel i)) M.relations _ (fun j => ?_) (fun i => ?_)
    · simp [shiftedRelation2, j.isLt, map_rename]
    · have : ¬ (n + 2 + i < n + 2) := by omega
      simp [shiftedRelation2, this, map_rename]
  closed := by
    rw [shifted_generator_ratios_eq_extend M c hc]
    show IsIntegrallyClosed (Algebra.adjoin ℚ (Set.range (extend2 M.value2 _)))
    rw [adjoin_range_extend]
    exact M.closed
  jet_block_map_eq_top := by
    intro L' _ x hs hoff
    obtain ⟨t, y, h1, h2, h3⟩ := M.jet_block_map_eq_top L' x hs hoff
    refine ⟨move c t, y, ?_, ?_, fun o => ?_⟩
    · rw [aeval_move_shift c hc]
      exact h1
    · rw [eval2_map_shift_move c hc]
      exact h2
    · rw [eval2_map_shift_move c hc, aeval_move_shift c hc]
      exact h3 o

end Change

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.LeadingCoeffNormalization

namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem

open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.LeadingCoeffNormalization

public theorem exists_model_leading_coeff_ne_zero : primalityImpliesLift.LeadingCoeffNormalization := by
  intro G hG s ρ n ι α β γ K L _ _ _ _ _ _ w θ u v X M
  obtain ⟨b, hb, hb2⟩ := exists_small_nat_eval_ne_zero2 M.homogeneous.1 M.ne_zero.2.2.1
  have hDeltaDeg : M.Δ.totalDegree ≤ s := M.size.2.2.1.1
  set c : Fin (n + 2) → ℤ := Fin.cons 0 fun i => (b i : ℤ)
  have hc : c 0 = 0 := rfl
  have hcs : ∀ j, (c j).natAbs ≤ s := by
    intro j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [c]
    · simp only [c, Fin.cons_succ, Int.natAbs_natCast]
      exact (hb i).trans hDeltaDeg
  have hs0 : 1 ≤ s := by have := M.size.1; have := M.ne_zero.1; omega
  have h4 : s + s * (2 * s + 1) + 4 ≤ (s + 2) ^ 3 := by nlinarith [Nat.zero_le (s * s * s)]
  have hs' : s + s * (2 * s + 1) + 4 ≤ G^[99 ^ 2] s := by
    have h1 : (s + 2) ^ 3 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (s + 2) ^ (s + 2) ≤ G s := hG.2 s
    have h3 : G^[1] s ≤ G^[99 ^ 2] s := hG.iterate_growth_le_tower (by norm_num) le_rfl
    simp only [Function.iterate_one] at h3
    exact h4.trans (h1.trans (h2.trans h3))
  refine ⟨change M c hc hcs _ hs', ?_⟩
  show (shift ℤ c M.Δ).coeff (Finsupp.single 0 (shift ℤ c M.Δ).totalDegree) ≠ 0
  rw [(isHomogeneous_shift c M.homogeneous.1).totalDegree
      fun h => M.ne_zero.2.2.1 (shift_injective2 c hc (h.trans (map_zero _).symm)),
    coeff_single_shift_eq_eval M.homogeneous.1]
  exact hb2

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem
