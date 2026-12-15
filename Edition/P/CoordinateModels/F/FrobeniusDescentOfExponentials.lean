/- Reading edition
Computes Frobenius iterates on Witt vector coordinates in characteristic p and proves that
exponential Witt polynomials with vanishing linear coefficients descend along p-th power
expansion, using a universal tagged-variable test.
-/

module
public import P.CoordinateModels.W.WittExponentialsAndCoefficientSpans

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedExponentials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ}

section frobenius
variable {S : Type} [CommRing S]

theorem frobenius_coeff_of_char (hp : (p : S) = 0) (x : WittVector p S) (k : ℕ) :
    (WittVector.frobenius x).coeff k = x.coeff k ^ p := by
  nontriviality S
  haveI := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp
  exact WittVector.coeff_frobenius_charP p x k

theorem iterate_frobenius_coeff2 (hp : (p : S) = 0) (i : ℕ) (x : WittVector p S) (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] x).coeff k = x.coeff k ^ p ^ i := by
  induction i generalizing x with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply, ih, frobenius_coeff_of_char hp, ← pow_mul, pow_succ']

theorem iterateFrobenius_coeff (hp : (p : S) = 0) (i : ι → ℕ) (z : CoordinateFamily p ι S) (l : ι) (k : ℕ) :
    (CoordinateFamily.iterateFrobenius2 i z l).coeff k = (z l).coeff k ^ p ^ i l :=
  iterate_frobenius_coeff2 hp (i l) (z l) k

theorem iterateFrobenius_add (i : ι → ℕ) (x y : CoordinateFamily p ι S) : CoordinateFamily.iterateFrobenius2 i (x + y) = CoordinateFamily.iterateFrobenius2 i x + CoordinateFamily.iterateFrobenius2 i y := by
  funext l
  simp only [CoordinateFamily.iterateFrobenius2, Pi.add_apply, iterate_map_add]

omit [Fact p.Prime] in
theorem natCast_p_eq_zero_of_algebra {A : Type} [CommRing A] (hp : (p : A) = 0) (S : Type) [CommRing S]
    [Algebra A S] : (p : S) = 0 := by
  simpa using congrArg (algebraMap A S) hp

end frobenius

variable {A : Type} [CommRing A]

omit [Fact p.Prime] in
theorem witt_variables_coeff (v : CoordIndex dep) : (wittVariables p dep A v.1.1).coeff v.1.2 = X v := by
  exact (congrFun (WittVector.coeff_mk p _) _).trans (dif_pos v.2)

theorem ev_frobenius_eq_ev_expand (hp : (p : A) = 0) {S : Type} [CommRing S] [Algebra A S] (z : CoordinateFamily p ι S)
    (Q : CoordPolynomial A dep) : ev A dep (CoordinateFamily.iterateFrobenius2 (fun _ => 1) z) Q = ev A dep z (expand p Q) := by
  show _ = ((ev A dep z).comp (expand p)) Q
  congr 1
  refine algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, expand_X, map_pow, ev_X, ev_X, iterateFrobenius_coeff (natCast_p_eq_zero_of_algebra hp S), pow_one]

variable (p dep A) in
def taggedWittVars (b : Bool) : CoordinateFamily p ι (MvPolynomial (Bool × CoordIndex dep) A) :=
  CoordinateFamily.map ((rename (Prod.mk b) : CoordPolynomial A dep →ₐ[A] _) : CoordPolynomial A dep →+* MvPolynomial (Bool × CoordIndex dep) A)
    (wittVariables p dep A)

theorem map_expand_taggedWittVars (hp : (p : A) = 0) (b : Bool) :
    CoordinateFamily.map ((expand p (σ := Bool × CoordIndex dep) (R := A) :) : _ →+* _) (taggedWittVars p dep A b) =
      CoordinateFamily.iterateFrobenius2 (fun _ => 1) (taggedWittVars p dep A b) := by
  funext l
  ext1 k
  rw [iterateFrobenius_coeff (natCast_p_eq_zero_of_algebra hp _), pow_one]
  simp only [CoordinateFamily.map, taggedWittVars, WittVector.map_coeff, wittVariables, WittVector.coeff_mk, RingHom.coe_coe]
  split_ifs
  · exact (congrArg (expand p) (rename_X _ _)).trans
      ((expand_X p _).trans (congrArg (· ^ p) (rename_X _ _).symm))
  · rw [map_zero, map_zero, zero_pow (Fact.out : p.Prime).ne_zero]

theorem exponential_of_universal {T : CoordPolynomial A dep}
    (h : ev A dep (taggedWittVars p dep A false + taggedWittVars p dep A true) T =
      ev A dep (taggedWittVars p dep A false) T * ev A dep (taggedWittVars p dep A true) T)
    (S : Type) [CommRing S] [Algebra A S] (x y : CoordinateFamily p ι S) :
    ev A dep (x + y) T = ev A dep x T * ev A dep y T := by
  let ψ : MvPolynomial (Bool × CoordIndex dep) A →ₐ[A] S :=
    aeval fun q => ((bif q.1 then y else x) q.2.1.1).coeff q.2.1.2
  have ht : ∀ b l, WittVector.truncate (dep l) (CoordinateFamily.map (ψ : _ →+* S) (taggedWittVars p dep A b) l) =
      WittVector.truncate (dep l) ((bif b then y else x) l) := fun b l => by
    ext k
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, CoordinateFamily.map, WittVector.map_coeff]
    change ψ (rename (Prod.mk b) ((wittVariables p dep A l).coeff k)) = _
    rw [witt_variables_coeff (⟨(l, k), k.2⟩ : CoordIndex dep)]
    exact (congrArg ψ (rename_X _ _)).trans (aeval_X _ _)
  have h' := congrArg ψ h
  rwa [map_mul, ev_map_eq, ev_map_eq, ev_map_eq, CoordinateFamily.map_add2, ev_eq_of_truncate_eq (K := A) (ht false),
    ev_eq_of_truncate_eq (K := A) (ht true), ev_eq_of_truncate_eq (K := A) (z' := x + y) fun l => by
      simp only [Pi.add_apply, map_add, ht, cond_false, cond_true]] at h'

theorem exists_expand_of_pderiv_zero {σ : Type} (hp : (p : A) = 0) {T : MvPolynomial σ A}
    (h : ∀ v, pderiv v T = 0) : ∃ T', expand p T' = T := by
  classical
  have hd : ∀ a ∈ T.support, ∀ v, p ∣ a v := by
    intro a ha v
    by_contra hWitness
    have h1 : 1 ≤ a v := Nat.one_le_iff_ne_zero.2 fun h0 => hWitness (h0 ▸ dvd_zero p)
    have e := coeff_pderiv (i := v) T (a - Finsupp.single v 1)
    rw [h v, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 h1), Finsupp.tsub_apply,
      Finsupp.single_eq_same, ← Nat.cast_add_one, Nat.sub_add_cancel h1] at e
    have hc := Nat.Coprime.cast (R := A) ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hWitness)
    rw [hp, isCoprime_zero_left] at hc
    exact mem_support_iff.1 ha (hc.mul_left_eq_zero.1 e.symm)
  refine ⟨∑ a ∈ T.support, monomial (a.mapRange (· / p) (Nat.zero_div p)) (T.coeff a), ?_⟩
  conv_rhs => rw [T.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [expand_monomial]
  congr 2
  ext v
  simp [Nat.mul_div_cancel' (hd a ha v)]

theorem isExponential_of_expand (hp : (p : A) = 0) {T : CoordPolynomial A dep} (h : IsWittExponential p (expand p T)) : IsWittExponential p T where
  zero := by
    simpa only [constantCoeff_eq, coeff_expand_zero p (Fact.out : p.Prime).ne_zero] using h.zero
  add := by
    refine exponential_of_universal (expand_injective (Fact.out : p.Prime).pos ?_)
    rw [map_mul, ev_map_eq, ev_map_eq, ev_map_eq, CoordinateFamily.map_add2, map_expand_taggedWittVars hp, map_expand_taggedWittVars hp,
      ← iterateFrobenius_add, ev_frobenius_eq_ev_expand hp, ev_frobenius_eq_ev_expand hp, ev_frobenius_eq_ev_expand hp]
    exact h.add _ _ _

theorem exists_expand_of_linear_coeff_zero [Fintype ι] [DecidableEq ι] (hp : (p : A) = 0) {T : CoordPolynomial A dep}
    (h : IsWittExponential p T) (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) :
    ∃ T' : CoordPolynomial A dep, IsWittExponential p T' ∧ expand p T' = T := by
  obtain ⟨T', rfl⟩ := exists_expand_of_pderiv_zero hp fun v =>
    pderiv_eq_zero_of_slot_diff_eq_zero (p := p) (fun u _ => by rw [h.deriv_eq_C_coeff_mul, h1, C_0, zero_mul]) v rfl
  exact ⟨T', isExponential_of_expand hp h, rfl⟩

end AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedExponentials
