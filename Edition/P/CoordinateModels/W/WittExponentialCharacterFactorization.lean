/- Reading edition
Constructs Witt exponential polynomial factors from character sequences and iterated
Frobenius shifts, proves their algebraic and expansion identities, factors bounded-degree
Witt exponentials into nilpotent-parameter products in characteristic p, and defines
integer character polynomials.
-/

module
public import P.CoordinateModels.W.WittExponentialsAndCoefficientSpans
public import P.CoordinateModels.W.WittCharacterSequenceExistence
import P.CoordinateModels.F.FrobeniusDescentOfExponentials
import P.CoordinateModels.G.GradedExponentialSubmonoids

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial GradedExponentials

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

variable (p dep) in
def branchSelector (c : ℕ → ℕ) {A : Type} [CommRing A] (l : ι) (i : ℕ) (ν : A) : CoordPolynomial A dep :=
  wittCharacterSeries c (dep l) (CoordinateFamily.iterateFrobenius2 (fun _ => i) (wittVariables p dep A) l) (C ν)

section wittCharacterSeries
variable {c : ℕ → ℕ} {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S} {ν : S}

omit [Fact p.Prime] in
private theorem witt_series_eq_of_coeff_eq (h : ∀ k < n, ξ.coeff k = η.coeff k) : wittCharacterSeries c n ξ ν = wittCharacterSeries c n η ν :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

private theorem witt_series_eq_one_of_terms_zero (hc : c 0 = 1) (h : ∀ k, ξ.coeff k * ν ^ p ^ k = 0) :
    wittCharacterSeries c n ξ ν = 1 := by
  refine Finset.prod_eq_one fun k _ => ?_
  rw [h k, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (pow_pos (Fact.out : p.Prime).pos n))]
  · simp [hc]
  · intro i _ hi
    rw [zero_pow hi, mul_zero]

private theorem witt_series_pow_eq_one (hc : c 0 = 1) (hp : (p : S) = 0) (hν : ν ^ p ^ n = 0) :
    wittCharacterSeries c n ξ ν ^ p ^ n = 1 := by
  nontriviality S
  have : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  have : ExpChar S p := ExpChar.prime Fact.out
  have e := map_witt_character_series c n (iterateFrobenius S p n) ξ ν
  rw [iterateFrobenius_def, iterateFrobenius_def, hν] at e
  rw [e]
  exact witt_series_eq_one_of_terms_zero hc fun k => by simp [(Fact.out : p.Prime).ne_zero]

end wittCharacterSeries

section fac
variable {c : ℕ → ℕ} {A : Type} [CommRing A]

omit [Fintype ι] [DecidableEq ι] in
private theorem coeff_frobenius_witt_variables (hp : (p : A) = 0) (l : ι) (i k : ℕ) (h : k < dep l) :
    (CoordinateFamily.iterateFrobenius2 (fun _ => i) (wittVariables p dep A) l).coeff k = X (coord3 l k h) ^ p ^ i := by
  rw [iterateFrobenius_coeff (natCast_p_eq_zero_of_algebra hp _), witt_variables_coeff (p := p) ⟨(l, k), h⟩]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem ev_branch_selector (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) {S : Type} [CommRing S]
    [Algebra A S] (z : CoordinateFamily p ι S) :
    ev A dep z (branchSelector p dep c l i ν) =
      wittCharacterSeries c (dep l) (CoordinateFamily.iterateFrobenius2 (fun _ => i) z l) (algebraMap A S ν) := by
  refine (map_witt_character_series c (dep l) (ev A dep z : CoordPolynomial A dep →+* S) _ (C ν)).trans ?_
  rw [RingHom.coe_coe, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
  refine witt_series_eq_of_coeff_eq fun k hk => ?_
  rw [WittVector.map_coeff, coeff_frobenius_witt_variables hp l i k hk, iterateFrobenius_coeff (natCast_p_eq_zero_of_algebra hp S), map_pow,
    RingHom.coe_coe, ev_X]
  rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem branch_selector_eq_prod_sum_monomial (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    branchSelector p dep c l i ν = ∏ k : Fin (dep l), ∑ j ∈ Finset.range (p ^ dep l),
      monomial (Finsupp.single (coord3 l k k.2) (p ^ i * j)) (c j * (ν ^ p ^ (k : ℕ)) ^ j) := by
  rw [branchSelector, wittCharacterSeries, Finset.prod_range]
  refine Finset.prod_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_frobenius_witt_variables hp l i k k.2, monomial_eq, Finsupp.prod_single_index (by simp)]
  simp only [map_mul, map_pow, map_natCast]
  ring

omit [Fintype ι] in
private theorem branch_selector_mem_graded {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A] {Φ : (ι → ℕ) → σ}
    [SetLike.GradedMonoid Φ] (hp : (p : A) = 0) {l : ι} {i : ℕ} {ν : A}
    (hν : ν ∈ Φ (Pi.single l (p ^ i))) : branchSelector p dep c l i ν ∈ GradedExponentials.EquivariantBasisChanges p dep Φ := by
  rw [branch_selector_eq_prod_sum_monomial hp]
  refine prod_mem fun k _ => sum_mem fun j _ => monomial_mem_gradedSubsemiring ?_
  rw [slotDegree_single_coord, ← nsmul_eq_mul, ← pow_mul]
  convert nsmul_mem (SetLike.pow_mem_graded (p ^ (k : ℕ) * j) hν) (c j) using 2
  rw [← Pi.single_smul', smul_eq_mul]
  ring_nf

omit [Fintype ι] [DecidableEq ι] in
private theorem branch_selector_pow_eq_one (hc : c 0 = 1) (hp : (p : A) = 0) (l : ι) (i : ℕ) {ν : A}
    (hν : ν ^ p ^ dep l = 0) : branchSelector p dep c l i ν ^ p ^ dep l = 1 :=
  witt_series_pow_eq_one hc (natCast_p_eq_zero_of_algebra hp _) (by rw [← map_pow, hν, map_zero])

omit [Fintype ι] [DecidableEq ι] in
private theorem expand_branch_selector (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A) :
    expand p (branchSelector p dep c l i ν) = branchSelector p dep c l (i + 1) ν := by
  refine (map_witt_character_series c (dep l) (expand p : CoordPolynomial A dep →ₐ[A] CoordPolynomial A dep).toRingHom _ (C ν)).trans ?_
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, expand_C]
  refine witt_series_eq_of_coeff_eq fun k hk => ?_
  rw [WittVector.map_coeff, coeff_frobenius_witt_variables hp l i k hk, coeff_frobenius_witt_variables hp l (i + 1) k hk,
    RingHom.coe_coe, map_pow, expand_X]
  ring

omit [Fintype ι] in
private theorem branch_selector_linear_coeff (hc : IsWittCharacterSequence p c) (hp : (p : A) = 0) (l : ι) (ν : A) (v : CoordIndex dep) :
    (branchSelector p dep c l 0 ν).coeff (Finsupp.single v 1) = if v.1.1 = l then ν ^ p ^ v.1.2 else 0 := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  rw [branch_selector_eq_prod_sum_monomial hp, prod_coeff_single_one]
  · have key : ∀ k : Fin (dep l), (∑ j ∈ Finset.range (p ^ dep l),
        monomial (Finsupp.single (coord3 l k k.2) (p ^ 0 * j)) ((c j : A) * (ν ^ p ^ (k : ℕ)) ^ j) :
          CoordPolynomial A dep).coeff (Finsupp.single v 1) = if coord3 l k k.2 = v then ν ^ p ^ (k : ℕ) else 0 :=
      fun k => by
      rw [coeff_sum, Finset.sum_eq_single_of_mem 1]
      · by_cases hWitness : coord3 l k k.2 = v
        · subst hWitness
          simp [hc.one]
        · rw [if_neg hWitness, coeff_monomial, if_neg]
          rwa [pow_zero, one_mul, Finsupp.single_left_inj one_ne_zero]
      · exact Finset.mem_range.2 (one_lt_pow₀ hp1 (by have := k.2; omega))
      · intro j _ hj
        rw [coeff_monomial, if_neg]
        rw [pow_zero, one_mul, Finsupp.single_eq_single_iff]
        rintro (⟨-, h⟩ | ⟨-, h⟩) <;> omega
    simp only [key]
    split_ifs with h
    · rw [Fintype.sum_eq_single ⟨v.1.2, h ▸ v.2⟩, if_pos]
      · exact Subtype.ext (Prod.ext h.symm rfl)
      · intro k hk
        rw [if_neg]
        rintro rfl
        exact hk rfl
    · refine Finset.sum_eq_zero fun k _ => if_neg ?_
      rintro rfl
      exact h rfl
  · intro k _
    rw [map_sum, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (pow_pos (by omega) _))]
    · simp [hc.zero]
    · intro j _ hj
      rw [constantCoeff_monomial, if_neg]
      simpa using hj

end fac

theorem is_witt_exponential_branch_selector {c : ℕ → ℕ} (hc : IsWittCharacterSequence p c) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι)
    (i : ℕ) {ν : A} (hν : ν ^ p ^ dep l = 0) : IsWittExponential p (branchSelector p dep c l i ν) where
  zero := by
    rw [← ev_zero4 (p := p), ev_branch_selector hp]
    refine witt_series_eq_one_of_terms_zero hc.zero fun k => ?_
    simp [iterateFrobenius_coeff hp, (Fact.out : p.Prime).ne_zero]
  add S _ _ x y := by
    rw [ev_branch_selector hp, ev_branch_selector hp, ev_branch_selector hp, GradedExponentials.iterateFrobenius_add]
    exact hc.add S (natCast_p_eq_zero_of_algebra hp S) (dep l) _ (by rw [← map_pow, hν, map_zero]) _ _

theorem branch_selector_coeff_form (c : ℕ → ℕ) {A : Type} [CommRing A] (hp : (p : A) = 0) (l : ι) (i : ℕ) (ν : A)
    (I : WittMultiIndex dep) (hI : (branchSelector p dep c l i ν).coeff I ≠ 0) :
    ∃ s z : ℕ, slotDegree p I = Pi.single l (p ^ i * s) ∧ (branchSelector p dep c l i ν).coeff I = z * ν ^ s := by
  have h₀ : (Pi.single l (p ^ i) : ι → ℕ) ≠ 0 := fun h =>
    pow_ne_zero i (Fact.out : p.Prime).ne_zero (by simpa using congrFun h l)
  have hν : ν ∈ powerGrading (Pi.single l (p ^ i)) ν (Pi.single l (p ^ i)) :=
    AddSubmonoid.subset_closure ⟨1, (one_smul _ _).symm, (pow_one ν).symm⟩
  obtain ⟨s, z, hs, hz⟩ := exists_eq_mul_pow_of_mem_powerGrading h₀ (branch_selector_mem_graded (c := c) hp hν I) hI
  exact ⟨s, z, by rw [hs, ← Pi.single_smul', smul_eq_mul, mul_comm], hz⟩

theorem IsWittExponential.exists_expand_of_linear_coeff_zero {A : Type} [CommRing A] (hp : (p : A) = 0) {T : CoordPolynomial A dep} (h : IsWittExponential p T)
    (h1 : ∀ v, T.coeff (Finsupp.single v 1) = 0) : ∃ T' : CoordPolynomial A dep, IsWittExponential p T' ∧ expand p T' = T :=
  GradedExponentials.exists_expand_of_linear_coeff_zero hp h h1

private theorem IsWittExponential.exists_first_branch_factorization {c : ℕ → ℕ} (hc : IsWittCharacterSequence p c) (K : Type) [CommRing K] {A : Type}
    [CommRing A] [Algebra K A] (hp : (p : A) = 0) {T : CoordPolynomial A dep} (h : IsWittExponential p T) :
    ∃ (ν : ι → A) (T' : CoordPolynomial A dep), (∀ l, ν l ∈ coeffSpan p K T (Pi.single l (p ^ 0))) ∧
      (∀ l, ν l ^ p ^ dep l = 0) ∧ IsWittExponential p T' ∧ (∀ I, T'.coeff I ∈ coeffSpan p K T (p • slotDegree p I)) ∧
      T = expand p T' * ∏ l, branchSelector p dep c l 0 (ν l) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have := coeffSpan_gradedMonoid (p := p) K h
  set ν : ι → A := fun l => if h0 : 0 < dep l then T.coeff (Finsupp.single (coord3 l 0 h0) 1) else 0
    with hν
  have hNuMem : ∀ l, ν l ∈ coeffSpan p K T (Pi.single l (p ^ 0)) := fun l => by
    by_cases h0 : 0 < dep l
    · have hm := coeff_mem_coeffSpan (p := p) K T (Finsupp.single (coord3 l 0 h0) 1)
      rw [slotDegree_single_coord, one_mul] at hm
      simpa only [hν, dif_pos h0] using hm
    · simpa only [hν, dif_neg h0] using zero_mem _
  have hNuNilp : ∀ l, ν l ^ p ^ dep l = 0 := fun l => by
    by_cases h0 : 0 < dep l
    · simpa only [hν, dif_pos h0] using linear_coeff_pow_nilpotent hp h l h0
    · simp [hν, dif_neg h0, hp0]
  set F := ∏ l, branchSelector p dep c l 0 (ν l) with hFDef3
  have hfac : ∀ l, IsWittExponential p (branchSelector p dep c l 0 (ν l)) := fun l => is_witt_exponential_branch_selector hc hp l 0 (hNuNilp l)
  have hF : IsWittExponential p F := (mem_exponentialSubmonoid_iff).1 (prod_mem fun l _ => (mem_exponentialSubmonoid_iff).2 (hfac l))
  set e := p ^ ∑ l, dep l
  have hFPow : F ^ e = 1 := by
    rw [hFDef3, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun l _ => ?_
    obtain ⟨m, hm⟩ : p ^ dep l ∣ e :=
      pow_dvd_pow p (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))
    rw [hm, pow_mul, branch_selector_pow_eq_one hc.zero hp l 0 (hNuNilp l), one_pow]
  set U := T * F ^ (e - 1) with hUDef3
  have hU : IsWittExponential p U :=
    (mem_exponentialSubmonoid_iff).1 (MulMemClass.mul_mem ((mem_exponentialSubmonoid_iff).2 h) (pow_mem ((mem_exponentialSubmonoid_iff).2 hF) _))
  have hUFEq : U * F = T := by
    rw [hUDef3, mul_assoc, ← pow_succ,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ hp0)), hFPow, mul_one]
  have hCoeffZero : ∀ v, U.coeff (Finsupp.single v 1) = 0 := fun v => by
    have h0 : 0 < dep v.1.1 := by have := v.2; omega
    have hWitness := congrArg (fun Q => Q.coeff (Finsupp.single v 1)) hUFEq
    rw [coeff_mul_single_one, hF.zero, hU.zero, mul_one, one_mul, hFDef3,
      prod_coeff_single_one v _ fun l _ => (hfac l).zero] at hWitness
    simp only [branch_selector_linear_coeff hc hp, Finset.sum_ite_eq, Finset.mem_univ, if_true, hν, dif_pos h0,
      ← linear_coeff_eq_pow hp h v.1.1 h0 v.1.2 v.2] at hWitness
    change U.coeff (Finsupp.single v 1) + T.coeff (Finsupp.single v 1) = _ at hWitness
    linear_combination hWitness
  obtain ⟨T', hT', hTSpec⟩ := GradedExponentials.exists_expand_of_linear_coeff_zero hp hU hCoeffZero
  have hTGraded : T ∈ EquivariantBasisChanges p dep (coeffSpan p K T) := fun I => coeff_mem_coeffSpan K T I
  have hFGraded : F ∈ EquivariantBasisChanges p dep (coeffSpan p K T) := prod_mem fun l _ => branch_selector_mem_graded hp (hNuMem l)
  refine ⟨ν, T', hNuMem, hNuNilp, hT', fun I => ?_, by rw [hTSpec, hUFEq]⟩
  rw [← coeff_expand_smul (p := p) (hp := hp0), hTSpec, ← slotDegree_nsmul]
  exact MulMemClass.mul_mem hTGraded (pow_mem hFGraded _) (p • I)

theorem IsWittExponential.exists_restricted_action {c : ℕ → ℕ} (hc : IsWittCharacterSequence p c) (K : Type) [Field K] [CharP K p] {A : Type}
    [CommRing A] [Algebra K A] {T : CoordPolynomial A dep} (h : IsWittExponential p T) (M : ℕ)
    (hM : ∀ I l, p ^ M ≤ slotDegree p I l → T.coeff I = 0) :
    ∃ ν : ι → ℕ → A, (∀ l i, ν l i ∈ coeffSpan p K T (Pi.single l (p ^ i))) ∧
      (∀ l i, ν l i ^ p ^ dep l = 0) ∧ T = ∏ l, ∏ i ∈ Finset.range M, branchSelector p dep c l i (ν l i) := by
  have hp : (p : A) = 0 := by rw [← map_natCast (algebraMap K A), CharP.cast_eq_zero, map_zero]
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  induction M generalizing T with
  | zero =>
    refine ⟨fun _ _ => 0, fun _ _ => zero_mem _, fun _ _ => zero_pow (pow_ne_zero _ hp0), ?_⟩
    simp only [Finset.range_zero, Finset.prod_empty, Finset.prod_const_one]
    ext I
    rw [coeff_one]
    split_ifs with hI
    · exact hI ▸ h.zero
    · obtain ⟨l, hl⟩ := exists_one_le_slotDegree (Fact.out : p.Prime).pos (Ne.symm hI)
      exact hM I l (by rwa [pow_zero])
  | succ M ih =>
    obtain ⟨originData, T', hOrigin, hOriginSpec, hT', hcoeff, hBranch⟩ := h.exists_first_branch_factorization hc K hp
    have hcp : ∀ w, coeffSpan p K T' w ≤ coeffSpan p K T (p • w) := fun w =>
      Submodule.span_le.2 fun x ⟨I, hI, hx⟩ => hx ▸ hI ▸ hcoeff I
    have hM' : ∀ I l, p ^ M ≤ slotDegree p I l → T'.coeff I = 0 := fun I l hl => by
      have hbot : coeffSpan p K T (p • slotDegree p I) = ⊥ := by
        refine Submodule.span_eq_bot.2 ?_
        rintro _ ⟨J, hJMem, rfl⟩
        refine hM J l ?_
        rw [hJMem, Pi.smul_apply, smul_eq_mul, pow_succ, mul_comm]
        exact Nat.mul_le_mul_left p hl
      exact (Submodule.mem_bot K).1 (hbot ▸ hcoeff I)
    obtain ⟨ν', hν', hNuSpec, hNuTail⟩ := ih hT' hM'
    refine ⟨fun l i => Nat.casesOn (motive := fun _ => A) i (originData l) (ν' l), fun l i => ?_,
      fun l i => ?_, ?_⟩
    · cases i with
      | zero => exact hOrigin l
      | succ i =>
        have hm := hcp _ (hν' l i)
        rwa [← Pi.single_smul', smul_eq_mul, ← pow_succ'] at hm
    · cases i with
      | zero => exact hOriginSpec l
      | succ i => exact hNuSpec l i
    · rw [hBranch, hNuTail, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [map_prod, Finset.prod_range_succ']
      simp only [expand_branch_selector hp]
      rfl

variable (p dep) in
def integerCharacterPolynomial (c : ℕ → ℕ) (K : Type) [CommRing K] (z : ι → ℤ) : CoordPolynomial K dep :=
  ∏ β : CoordIndex dep, wittCharacterSeries c (dep β.1.1) (integerWittPoint p (CoordPolynomial K dep) z β.1.1) (X β)

end AuxiliaryTheory.CoordinateModels.WittPolynomials
