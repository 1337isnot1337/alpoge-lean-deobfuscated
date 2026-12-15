/- Reading edition
Studies polynomials that are exponential for Witt vector addition, proving derivative and
Frobenius identities on coefficients and realizing graded representations universally by
such exponentials, with a truncated operator family.
-/

module
public import P.CoordinateModels.W.WittWeightFiltrationsAndTruncatedDuality
public import P.CoordinateModels.W.WittDualWeightsAndLiftConditionsPart2
import P.CoordinateModels.S.SingleSlotWittPointEvaluation
import P.CoordinateModels.D.DualPolynomialsAndTruncatedRepresentation

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p) in
structure IsWittExponential {A : Type} [CommRing A] (T : CoordPolynomial A dep) : Prop where
  zero : constantCoeff T = 1
  add : ∀ (S : Type) [CommRing S] [Algebra A S] (x y : CoordinateFamily p ι S),
    ev A dep (x + y) T = ev A dep x T * ev A dep y T

variable (p) in
def coeffSpan (K : Type) [CommRing K] {A : Type} [CommRing A] [Algebra K A] (T : CoordPolynomial A dep) (w : ι → ℕ) :
    Submodule K A :=
  Submodule.span K {x | ∃ I, slotDegree p I = w ∧ x = T.coeff I}

section comm
variable {A : Type} [CommRing A] {T : CoordPolynomial A dep}

theorem IsWittExponential.deriv_eq_C_coeff_mul (h : IsWittExponential p T) (I : WittMultiIndex dep) : D p A I T = C (T.coeff I) * T :=
  residueLifting.D_eq_C_mul_of_exponential (h.add _) I

theorem IsWittExponential.mul_mem2 (K : Type) [CommRing K] [Algebra K A] (h : IsWittExponential p T) {w w' : ι → ℕ} {x y : A}
    (hx : x ∈ coeffSpan p K T w) (hy : y ∈ coeffSpan p K T w') : x * y ∈ coeffSpan p K T (w + w') := by
  refine residueLifting.mul_mem_of_span_mul ?_ hx hy
  rintro _ ⟨I, rfl, rfl⟩ _ ⟨J, rfl, rfl⟩
  rw [mul_comm, ← coeff_C_mul, ← h.deriv_eq_C_coeff_mul, residueLifting.coeff_D_eq_sum I J T subset_rfl]
  exact residueLifting.structConst_sum_mem I J _ fun L hL => Submodule.subset_span ⟨L, hL, rfl⟩

theorem IsWittExponential.coeff_single_pow_p_eq_next (hp : (p : A) = 0) (h : IsWittExponential p T) (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    T.coeff (Finsupp.single ⟨(l, i), by dsimp only; omega⟩ s) ^ p =
      T.coeff (Finsupp.single ⟨(l, i + 1), hi⟩ s) := by
  nontriviality A
  haveI : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [← residueLifting.ev_singleWittPoint_coeff_mul_p h.zero (h.add _) ⟨(l, i), by dsimp only; omega⟩ s]
  exact (congrArg (Polynomial.coeff · (s * p)) (residueLifting.ev_singleWittPoint_X_pow (p := p) ⟨(l, i + 1), hi⟩ p T)).trans
    ((Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos _ s).trans (residueLifting.restrictToVar_coeff _ T s))

theorem IsWittExponential.coeff_last_slot_pow_p_eq_zero (hp : (p : A) = 0) (h : IsWittExponential p T) (v : CoordIndex dep)
    (hWitness : v.1.2 + 1 = dep v.1.1) {s : ℕ} (hs : s ≠ 0) : T.coeff (Finsupp.single v s) ^ p = 0 := by
  nontriviality A
  haveI : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [← residueLifting.ev_singleWittPoint_coeff_mul_p h.zero (h.add _), hWitness, residueLifting.ev_singleWittPoint_top]
  simp [Polynomial.algebraMap_apply, Polynomial.coeff_C, hs, (Fact.out : p.Prime).ne_zero]
end comm

variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E] {t : WittMultiIndex dep →₀ E}

theorem IsWittRepresentation.commute_of_cross_cancellation (h : IsWittRepresentation p K t) (I J : WittMultiIndex dep) : Commute (t I) (t J) := by
  simp only [Commute, SemiconjBy, residueLifting.mul_eq_sum_proj_mul h, residueLifting.structConst_comm I J]

theorem IsWittRepresentation.mul_mem2 (h : IsWittRepresentation p K t) {S S' S'' : (ι → ℕ) → Prop}
    (hS : ∀ w w', S w → S' w' → S'' (w + w'))
    {x y : E} (hx : x ∈ gradedPiece p K t S) (hy : y ∈ gradedPiece p K t S') : x * y ∈ gradedPiece p K t S'' := by
  refine residueLifting.mul_mem_of_span_mul ?_ hx hy
  rintro _ ⟨I, a, rfl⟩ _ ⟨J, b, rfl⟩
  rw [residueLifting.mul_eq_sum_proj_mul h]
  exact residueLifting.structConst_sum_mem I J _ fun L hL => Submodule.subset_span ⟨L, hL ▸ hS _ _ a b, rfl⟩

theorem IsWittRepresentation.exists_universal_realization (h : IsWittRepresentation p K t) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A)
    (f : A →ₐ[K] E) (T : CoordPolynomial A dep), Function.Injective f ∧ IsWittExponential p T ∧ (∀ I, f (T.coeff I) = t I) ∧
      ∀ y : CoordinateFamily p ι K, f (ev A dep (CoordinateFamily.map (algebraMap K A) y) T) = val t y := by
  have hc : IsMulCommutative (Algebra.adjoin K (Set.range t)) :=
    Algebra.isMulCommutative_adjoin K (by rintro _ ⟨I, rfl⟩ _ ⟨J, rfl⟩ -; exact h.commute_of_cross_cancellation I J)
  letI : CommRing (Algebra.adjoin K (Set.range t)) :=
    { (inferInstance : Ring (Algebra.adjoin K (Set.range t))) with mul_comm := hc.is_comm.comm }
  let f := (Algebra.adjoin K (Set.range t)).val
  have hf : Function.Injective f := Subtype.val_injective
  obtain ⟨T, hs, hT⟩ := residueLifting.nonempty_lift_int t f.toRingHom hf
    fun I => ⟨⟨t I, Algebra.subset_adjoin ⟨I, rfl⟩⟩, rfl⟩
  have hT' : ∀ I, f (T.coeff I) = t I := hT
  refine ⟨_, inferInstance, inferInstance, f, T, hf,
    ⟨hf ((hT' 0).trans (h.zero.trans (map_one f).symm)),
      fun S _ _ => residueLifting.exponential_of_D_eq fun J => ?_⟩,
    hT', fun y => ?_⟩
  · refine MvPolynomial.ext _ _ fun I => hf ?_
    simp only [residueLifting.coeff_D_eq_sum I J T hs, coeff_C_mul, map_sum, map_mul, map_zsmul, hT',
      residueLifting.mul_eq_sum_proj_mul h, residueLifting.structConst_comm I J]
  · simp only [residueLifting.ev_eq_sum_monomials _ T hs, map_sum, val, Finsupp.sum, residueLifting.ev_map_monomial,
      smul_eq_mul, map_mul, hT', AlgHom.commutes, Algebra.smul_def (A := E), Algebra.commutes]

theorem exists_truncated_operator_family (N : ℝ) : ∃ t : WittMultiIndex dep →₀ Module.End K (truncatedSpace p dep K N), IsWittRepresentation p K t ∧
    (∀ I Q, (t I Q : CoordPolynomial K dep) = D p K I Q) ∧
      ∀ (y : CoordinateFamily p ι K) Q, (val t y Q : CoordPolynomial K dep) = translateWitt dep K y Q :=
  ⟨_, residueLifting.reg_isRepresentation N, residueLifting.reg_apply, residueLifting.val_reg_apply⟩

theorem deriv_single_pow_p_eq_next [CharP K p] (l : ι) (i s : ℕ) (hi : i + 1 < dep l) :
    D p K (Finsupp.single (⟨(l, i), by dsimp only; omega⟩ : CoordIndex dep) s) ^ p =
      D p K (Finsupp.single (⟨(l, i + 1), hi⟩ : CoordIndex dep) s) := by
  refine LinearMap.ext fun Q => ?_
  obtain ⟨N, hN⟩ := residueLifting.exists_truncatedSpace_mem (p := p) Q
  obtain ⟨A, _, _, f, T, -, hT, hf, -⟩ :=
    (residueLifting.reg_isRepresentation (p := p) (dep := dep) (K := K) N).exists_universal_realization
  have key := congrArg f (hT.coeff_single_pow_p_eq_next (by simp [← map_natCast (algebraMap K A)]) l i s hi)
  rw [map_pow, hf, hf] at key
  exact (residueLifting.reg_pow_apply _ p ⟨Q, hN⟩).symm.trans (by rw [key, residueLifting.reg_apply])

theorem deriv_pow_mem_span_scaled (I : WittMultiIndex dep) (k : ℕ) :
    D p K I ^ k ∈ Submodule.span K {x | ∃ J : WittMultiIndex dep, slotDegree p J = k • slotDegree p I ∧ x = D p K J} := by
  induction k with
  | zero => exact Submodule.subset_span ⟨0, by ext; simp [slotDegree], by rw [pow_zero, D_zero]⟩
  | succ k ih =>
    rw [pow_succ']
    refine residueLifting.mul_mem_of_span_mul (s := {D p K I}) ?_ (Submodule.subset_span rfl) ih
    rintro _ rfl _ ⟨J, hJMem, rfl⟩
    rw [diff_mul_diff_eq_sum]
    refine Submodule.sum_mem _ fun L hL => Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨L, by rw [succ_nsmul', ← hJMem]; simpa using hL, rfl⟩)

end AuxiliaryTheory.CoordinateModels.WittPolynomials
