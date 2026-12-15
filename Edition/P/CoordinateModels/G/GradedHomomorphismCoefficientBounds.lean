/- Reading edition
Builds an evaluation homomorphism from slot generators, shows its graded images are
multiplicative, and proves bounded coefficient properties for products of branch selectors
evaluated at integer Witt points.
-/

module
public import P.CoordinateModels.W.WittExponentialCharacterFactorization
public import P.CoordinateModels.T.TruncatedDualCoefficientFunctionals

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.TruncatedDuality
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {K : Type}
  [Field K] {A : Type} [CommRing A] [Algebra K A] {T : CoordPolynomial A dep} {ν : ι → ℕ → A} {c : ℕ → ℕ}

variable (K dep) in
def gen (ν : ι → ℕ → A) : CoordPolynomial K dep →ₐ[K] A := aeval fun β => ν β.1.1 (reverseCoord β).1.2

omit [Fintype ι] [DecidableEq ι] in
theorem gen_X (β : CoordIndex dep) : gen dep K ν (X β) = ν β.1.1 (reverseCoord β).1.2 := by
  rw [gen, aeval_X]

omit [Fintype ι] in
theorem one_mem_coeffSpan_zero (h : IsWittExponential p T) : (1 : A) ∈ coeffSpan p K T 0 := by
  rw [← h.zero]
  exact Submodule.subset_span ⟨0, slot_degree_zero, rfl⟩

theorem pow_mem_coeffSpan (h : IsWittExponential p T) {x : A} {w : ι → ℕ} (hx : x ∈ coeffSpan p K T w) (s : ℕ) :
    x ^ s ∈ coeffSpan p K T (s • w) := by
  induction s with
  | zero => rw [pow_zero, zero_smul]; exact one_mem_coeffSpan_zero h
  | succ s ih => simpa only [pow_succ, succ_nsmul] using h.mul_mem2 K ih hx

theorem gen_monomial_mem_coeffSpan (h : IsWittExponential p T) (hν : ∀ l i, ν l i ∈ coeffSpan p K T (Pi.single l (p ^ i)))
    (a : WittMultiIndex dep) : gen dep K ν (monomial a 1) ∈ coeffSpan p K T (reversedSlotDegree p a) := by
  induction a using Finsupp.induction with
  | zero => simpa only [reversedSlotDegree_zero, monomial_zero', map_one] using one_mem_coeffSpan_zero h
  | single_add v s a _ _ ih =>
    rw [monomial_single_add, map_mul, map_pow, gen_X, reversedSlotDegree_add, reversedSlotDegree_single, mul_comm _ s,
      ← smul_eq_mul s, Pi.single_smul]
    exact h.mul_mem2 K (pow_mem_coeffSpan h (hν _ _) s) ih

variable (p K dep ν) in
def hom (w : ι → ℕ) : Submodule K A :=
  (restrictSupport K {a : WittMultiIndex dep | reversedSlotDegree p a = w}).map (gen dep K ν).toLinearMap

omit [Fact p.Prime] [Fintype ι] in
theorem gen_monomial_mem_hom (a : WittMultiIndex dep) : gen dep K ν (monomial a 1) ∈ hom p dep K ν (reversedSlotDegree p a) :=
  Submodule.mem_map_of_mem ((monomial_mem_restrictSupport K).2 (Or.inl rfl))

omit [Fact p.Prime] [Fintype ι] in
theorem one_mem_hom_zero : (1 : A) ∈ hom p dep K ν 0 := by
  simpa only [reversedSlotDegree_zero, monomial_zero', map_one] using
    gen_monomial_mem_hom (p := p) (K := K) (ν := ν) (0 : WittMultiIndex dep)

omit [Fact p.Prime] [Fintype ι] in
theorem mul_mem_hom_add {w w' : ι → ℕ} {x y : A} (hx : x ∈ hom p dep K ν w)
    (hy : y ∈ hom p dep K ν w') : x * y ∈ hom p dep K ν (w + w') := by
  rcases hx with ⟨Q, hQ, rfl⟩
  rcases hy with ⟨R, hR, rfl⟩
  refine ⟨Q * R, fun a ha => ?_, map_mul (gen dep K ν) Q R⟩
  obtain ⟨b, hb, b', hb', rfl⟩ := exists_add_of_mem_mul_support ha
  exact (reversedSlotDegree_add b b').trans (congrArg₂ (· + ·) (hQ hb) (hR hb'))

omit [Fact p.Prime] [Fintype ι] in
theorem pow_mem_hom_single (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i s : ℕ) :
    ν l i ^ s ∈ hom p dep K ν (Pi.single l (p ^ i * s)) := by
  rcases lt_or_ge i (dep l) with hi | hi
  · obtain ⟨v, hWitness⟩ : ∃ v : CoordIndex dep, v.1 = (l, i) := ⟨⟨(l, i), hi⟩, rfl⟩
    have := gen_monomial_mem_hom (p := p) (K := K) (ν := ν) (Finsupp.single (reverseCoord v) s)
    rw [reversedSlotDegree_single, reverse_reverse2, ← X_pow_eq_monomial, map_pow, gen_X, reverse_reverse2] at this
    rwa [show (reverseCoord v).1.1 = l from congrArg Prod.fst hWitness,
      show v.1.2 = i from congrArg Prod.snd hWitness] at this
  · cases s with
    | zero => simpa using one_mem_hom_zero
    | succ s => simp [hν l i hi]

variable (p K ν) in
def weightedCoeffBound (P : CoordPolynomial A dep) : Prop := ∀ I, P.coeff I ∈ hom p dep K ν (slotDegree p I)

omit [Fact p.Prime] [Fintype ι] in
theorem weightedCoeffBound_one : weightedCoeffBound p K ν (1 : CoordPolynomial A dep) := fun I => by
  rcases eq_or_ne I 0 with rfl | hI
  · simpa [slot_degree_zero] using one_mem_hom_zero
  · simp [coeff_one, Ne.symm hI]

omit [Fact p.Prime] [Fintype ι] in
theorem weightedCoeffBound.mul {P R : CoordPolynomial A dep} (hP : weightedCoeffBound p K ν P) (hR : weightedCoeffBound p K ν R) :
    weightedCoeffBound p K ν (P * R) := fun I => by
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun q hq => ?_
  have := mul_mem_hom_add (hP q.1) (hR q.2)
  rwa [← slot_degree_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hq] at this

theorem weightedCoeffBound_selector (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (l : ι) (i : ℕ) :
    weightedCoeffBound p K ν (branchSelector p dep c l i (ν l i)) := fun I => by
  rcases eq_or_ne ((branchSelector p dep c l i (ν l i)).coeff I) 0 with hI | hI
  · simp only [hI, Submodule.zero_mem]
  obtain ⟨s, z, hs, hz⟩ := branch_selector_coeff_form c hp l i _ I hI
  simpa only [hs, hz, ← nsmul_eq_mul] using nsmul_mem (pow_mem_hom_single hν l i s) z

theorem weightedCoeffBound_prod_branchSelector (hp : (p : A) = 0) (hν : ∀ l i, dep l ≤ i → ν l i = 0) (M : ℕ) :
    weightedCoeffBound p K ν (∏ l, ∏ i ∈ Finset.range M, branchSelector p dep c l i (ν l i)) := by
  refine Finset.prod_induction _ (weightedCoeffBound p K ν) (fun _ _ => weightedCoeffBound.mul) weightedCoeffBound_one fun l _ => ?_
  exact Finset.prod_induction _ _ (fun _ _ => weightedCoeffBound.mul) weightedCoeffBound_one fun i _ => weightedCoeffBound_selector hp hν l i

theorem truncExp_apply_zero (hc : c 0 = 1) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) :
    wittCharacterSeries c n ξ 0 = 1 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine Finset.prod_eq_one fun k _ => ?_
  rw [zero_pow (pow_pos hp k).ne', mul_zero, Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.2 (pow_pos hp n)) fun i _ hi => by rw [zero_pow hi, mul_zero]]
  simp [hc]

omit [Fact p.Prime] in
theorem wittCharacterSeries_congr_coeff {n : ℕ} {S : Type} [CommRing S] {ξ η : WittVector p S}
    (h : ∀ k < n, ξ.coeff k = η.coeff k) (x : S) : wittCharacterSeries c n ξ x = wittCharacterSeries c n η x :=
  Finset.prod_congr rfl fun k hk => by rw [h k (Finset.mem_range.1 hk)]

theorem frobenius_coeff_char_p {S : Type} [CommRing S] [CharP S p] (i : ℕ) (ξ : WittVector p S)
    (k : ℕ) :
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[i] ξ).coeff k = ξ.coeff k ^ p ^ i := by
  induction i generalizing ξ with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply, ih, WittVector.coeff_frobenius_charP, ← pow_mul, pow_succ']

omit [Fintype ι] [DecidableEq ι] in
theorem ev_integerPoint_selector [CharP A p] (z : ι → ℤ) (l : ι) (i : ℕ) (x : A) :
    ev A dep (integerWittPoint p A z) (branchSelector p dep c l i x) = wittCharacterSeries c (dep l) (integerWittPoint p A z l) x := by
  have hfix (k : ℕ) : (integerWittPoint p A z l).coeff k ^ p ^ i = (integerWittPoint p A z l).coeff k := by
    rw [← frobenius_coeff_char_p, show (⇑(WittVector.frobenius (p := p) (R := A)))^[i] (integerWittPoint p A z l)
      = integerWittPoint p A z l from Function.iterate_fixed (map_intCast _ _) i]
  have hC : (ev A dep (integerWittPoint p A z) : CoordPolynomial A dep →+* A) (C x) = x := (ev A dep (integerWittPoint p A z)).commutes x
  refine (map_witt_character_series c _ (ev A dep (integerWittPoint p A z) : CoordPolynomial A dep →+* A) _ _).trans ?_
  rw [hC]
  refine wittCharacterSeries_congr_coeff (fun k hk => ?_) x
  have hX : (ev A dep (integerWittPoint p A z) : CoordPolynomial A dep →+* A) (X ⟨(l, k), hk⟩) = (integerWittPoint p A z l).coeff k :=
    ev_X _ _
  rw [WittVector.map_coeff, CoordinateFamily.iterateFrobenius2, frobenius_coeff_char_p, map_pow, wittVariables, WittVector.coeff_mk,
    dite_eq_left hk, hX, hfix]

omit [DecidableEq ι] in
theorem prod_index_eq_prod_range {R : Type} [CommMonoid R] (g : ι → ℕ → R) (hg : ∀ l i, dep l ≤ i → g l i = 1)
    {M : ℕ} (hM : ∀ l, dep l ≤ M) :
    ∏ β : CoordIndex dep, g β.1.1 (reverseCoord β).1.2 = ∏ l, ∏ i ∈ Finset.range M, g l i := by
  calc ∏ β : CoordIndex dep, g β.1.1 (reverseCoord β).1.2 = ∏ β : CoordIndex dep, g β.1.1 β.1.2 :=
        Fintype.prod_equiv (Function.Involutive.toPerm reverseCoord reverse_reverse2) _ _ fun _ => rfl
    _ = ∏ v ∈ (Finset.univ ×ˢ Finset.range M).filter (fun v : ι × ℕ => v.2 < dep v.1), g v.1 v.2 :=
        (Finset.prod_subtype (F := (inferInstance : Fintype (CoordIndex dep))) _
          (fun v => by simpa using fun h => h.trans_le (hM v.1)) fun v : ι × ℕ => g v.1 v.2).symm
    _ = ∏ l, ∏ i ∈ Finset.range M, g l i := by
        rw [Finset.prod_filter_of_ne (f := fun v : ι × ℕ => g v.1 v.2)
          fun v _ hWitness => not_le.1 fun h => hWitness (hg _ _ h), Finset.prod_product']

omit [DecidableEq ι] in
theorem gen_productPoly_eq_ev [CharP K p] (hc : c 0 = 1) (hν : ∀ l i, dep l ≤ i → ν l i = 0) {M : ℕ}
    (hM : ∀ l, dep l ≤ M) (z : ι → ℤ) : gen dep K ν (integerCharacterPolynomial p dep c K z) =
      ev A dep (integerWittPoint p A z) (∏ l, ∏ i ∈ Finset.range M, branchSelector p dep c l i (ν l i)) := by
  nontriviality A
  have : CharP A p := charP_of_injective_algebraMap (algebraMap K A).injective p
  simp only [map_prod, ev_integerPoint_selector]
  refine Eq.trans ?_ (prod_index_eq_prod_range (fun l i => wittCharacterSeries c (dep l) (integerWittPoint p A z l) (ν l i))
    (fun l i hi => by rw [hν l i hi, truncExp_apply_zero hc]) hM)
  rw [integerCharacterPolynomial, map_prod]
  refine Finset.prod_congr rfl fun β _ => (map_witt_character_series c _ (gen dep K ν : CoordPolynomial K dep →+* A) _ _).trans ?_
  have hGenEq := congrFun (CoordinateFamily.map_integer_family (p := p) (gen dep K ν : CoordPolynomial K dep →+* A) z) β.1.1
  rw [RingHom.coe_coe, gen_X]
  exact congrArg (fun ξ => wittCharacterSeries c (dep β.1.1) ξ (ν β.1.1 (reverseCoord β).1.2)) hGenEq

omit [DecidableEq ι] in
theorem constantCoeff_productPoly (hc : c 0 = 1) (z : ι → ℤ) : constantCoeff (integerCharacterPolynomial p dep c K z) = 1 := by
  simp only [integerCharacterPolynomial, map_prod, map_witt_character_series, constantCoeff_X, truncExp_apply_zero hc, Finset.prod_const_one]

end AuxiliaryTheory.CoordinateModels.WittPolynomials.TruncatedDuality
