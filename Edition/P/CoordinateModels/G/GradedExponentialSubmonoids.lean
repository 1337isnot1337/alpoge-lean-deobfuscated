/- Reading edition
Defines coefficient-graded subsemirings of Witt polynomials, power gradings, and the
submonoid of exponential polynomials, with linear coefficient formulas and Frobenius
relations among first-order coefficients in characteristic p.
-/

module
public import P.CoordinateModels.W.WittExponentialsAndCoefficientSpans

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedExponentials
open MvPolynomial

variable {p : ℕ} {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def coord3 (l : ι) (k : ℕ) (h : k < dep l) : CoordIndex dep := ⟨(l, k), h⟩

theorem slot_degree_zero : slotDegree p (0 : WittMultiIndex dep) = 0 := funext fun l => by simp [slotDegree]

theorem slot_degree_add (I J : WittMultiIndex dep) : slotDegree p (I + J) = slotDegree p I + slotDegree p J := funext fun l => by simp [slotDegree]

theorem slotDegree_nsmul (n : ℕ) (I : WittMultiIndex dep) : slotDegree p (n • I) = n • slotDegree p I := funext fun l => by simp [slotDegree]

theorem slot_degree_single (v : CoordIndex dep) (s : ℕ) :
    slotDegree p (Finsupp.single v s) = Pi.single v.1.1 (s * p ^ v.1.2) := by
  funext l; rcases eq_or_ne v.1.1 l with rfl | h
  · simp [slotDegree, Finsupp.weight_single]
  · simp [slotDegree, Finsupp.weight_single, Pi.single_apply, h, h.symm]

theorem slotDegree_single_coord (l : ι) (k : ℕ) (h : k < dep l) (s : ℕ) :
    slotDegree p (Finsupp.single (coord3 l k h) s) = Pi.single l (s * p ^ k) :=
  slot_degree_single (coord3 l k h) s

theorem exists_one_le_slotDegree (hp : 0 < p) {I : WittMultiIndex dep} (hI : I ≠ 0) : ∃ l, 1 ≤ slotDegree p I l := by
  obtain ⟨v, hvSupport⟩ := Finsupp.support_nonempty_iff.2 hI
  have e := tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (le_refl (I v)))
  refine ⟨v.1.1, e ▸ ?_⟩; rw [slot_degree_add, slot_degree_single, Pi.add_apply, Pi.single_eq_same]
  exact le_add_left (Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hvSupport)) (pow_pos hp _))

section iso
variable {σ : Type} [SetLike σ A] [AddSubmonoidClass σ A]

variable (p dep) in
def EquivariantBasisChanges (Φ : (ι → ℕ) → σ) [SetLike.GradedMonoid Φ] : Subsemiring (CoordPolynomial A dep) where
  carrier := {P | ∀ I, P.coeff I ∈ Φ (slotDegree p I)}
  zero_mem' := fun _ => zero_mem _
  add_mem' := fun hP hQ I => by rw [MvPolynomial.coeff_add]; exact add_mem (hP I) (hQ I)
  one_mem' := fun I => by
    rcases eq_or_ne I 0 with rfl | h
    · rw [coeff_zero_one, slot_degree_zero]; exact SetLike.one_mem_graded Φ
    · rw [coeff_one, if_neg (Ne.symm h)]; exact zero_mem _
  mul_mem' := fun hP hQ I => by
    rw [coeff_mul]; refine sum_mem fun x hx => ?_
    have e : slotDegree p x.1 + slotDegree p x.2 = slotDegree p I := by
      rw [← slot_degree_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    exact e ▸ SetLike.mul_mem_graded (hP x.1) (hQ x.2)

variable {Φ : (ι → ℕ) → σ} [SetLike.GradedMonoid Φ]

theorem monomial_mem_gradedSubsemiring {J : WittMultiIndex dep} {a : A} (ha : a ∈ Φ (slotDegree p J)) :
    monomial J a ∈ EquivariantBasisChanges p dep Φ := fun I => by
  rcases eq_or_ne J I with rfl | h <;> simp [coeff_monomial, *]

end iso

def powerGrading (w₀ : ι → ℕ) (ν : A) (w : ι → ℕ) : AddSubmonoid A :=
  AddSubmonoid.closure {x | ∃ s : ℕ, w = s • w₀ ∧ x = ν ^ s}

omit [DecidableEq ι] in
theorem powerGrading_gradedMonoid (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (powerGrading w₀ ν) where
  one_mem := AddSubmonoid.subset_closure ⟨0, (zero_smul ℕ w₀).symm, (pow_zero ν).symm⟩
  mul_mem := fun w w' x y hx hy => by
    have h := AddSubmonoid.mul_mem_mul hx hy
    rw [powerGrading, powerGrading, AddSubmonoid.closure_mul_closure] at h
    refine AddSubmonoid.closure_mono ?_ h
    rintro _ ⟨a, ⟨s, hs, rfl⟩, b, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨s + t, by rw [hs, ht, add_smul], (pow_add ν s t).symm⟩

instance (w₀ : ι → ℕ) (ν : A) : SetLike.GradedMonoid (powerGrading w₀ ν) := powerGrading_gradedMonoid w₀ ν

omit [DecidableEq ι] in
theorem exists_eq_mul_pow_of_mem_powerGrading {w₀ w : ι → ℕ} (h₀ : w₀ ≠ 0) {ν x : A}
    (hx : x ∈ powerGrading w₀ ν w) (h0 : x ≠ 0) :
    ∃ s z : ℕ, w = s • w₀ ∧ x = z * ν ^ s := by
  obtain ⟨l, hl⟩ := Function.ne_iff.1 h₀
  suffices H : x = 0 ∨ ∃ s z : ℕ, w = s • w₀ ∧ x = z * ν ^ s from H.resolve_left h0
  clear h0; unfold powerGrading at hx
  induction hx using AddSubmonoid.closure_induction with
  | mem _ h => obtain ⟨s, hs, rfl⟩ := h; exact .inr ⟨s, 1, hs, by simp⟩
  | zero => exact .inl rfl
  | add a b _ _ iha ihb =>
    rcases iha with rfl | ⟨s, z, hs, rfl⟩
    · simpa using ihb
    rcases ihb with rfl | ⟨t, u, ht, rfl⟩
    · exact .inr ⟨s, z, hs, by simp⟩
    obtain rfl : s = t := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hl)
      (by simpa only [Pi.smul_apply, smul_eq_mul] using congrFun (hs.symm.trans ht) l)
    exact .inr ⟨s, z + u, hs, by push_cast; ring⟩

omit [DecidableEq ι] in
theorem coeff_mul_single_one (v : CoordIndex dep) (P Q : CoordPolynomial A dep) :
    (P * Q).coeff (Finsupp.single v 1) = P.coeff (Finsupp.single v 1) * constantCoeff Q +
      constantCoeff P * Q.coeff (Finsupp.single v 1) := by
  have key : ∀ R : CoordPolynomial A dep, R.coeff (Finsupp.single v 1) = constantCoeff (pderiv v R) := fun R => by
    rw [constantCoeff_eq, coeff_pderiv]; simp
  rw [key, key, key, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
  ring

omit [DecidableEq ι] in
theorem prod_coeff_single_one {β : Type} (v : CoordIndex dep) (s : Finset β) {f : β → CoordPolynomial A dep}
    (hf : ∀ b ∈ s, constantCoeff (f b) = 1) :
    (∏ b ∈ s, f b).coeff (Finsupp.single v 1) = ∑ b ∈ s, (f b).coeff (Finsupp.single v 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, coeff_one, if_neg]
    exact fun h => Finsupp.single_ne_zero.2 one_ne_zero h.symm
  | insert b s hb ih =>
    rw [Finset.forall_mem_insert] at hf
    rw [Finset.prod_insert hb, Finset.sum_insert hb, coeff_mul_single_one, ih hf.2, hf.1, map_prod,
      Finset.prod_eq_one hf.2, mul_one, one_mul]

variable [Fact p.Prime] [Fintype ι]

variable (p dep A) in
def wittExponentialSubmonoid : Submonoid (CoordPolynomial A dep) where
  carrier := {T | IsWittExponential p T}
  one_mem' := ⟨map_one _, fun _ _ _ _ _ => by simp only [map_one, mul_one]⟩
  mul_mem' := fun hP hQ =>
    ⟨by rw [map_mul, hP.zero, hQ.zero, one_mul], fun S _ _ x y => by
      simp only [map_mul, hP.add, hQ.add]; ring⟩

omit [DecidableEq ι] [Fintype ι] in
theorem mem_exponentialSubmonoid_iff {T : CoordPolynomial A dep} : T ∈ wittExponentialSubmonoid p dep A ↔ IsWittExponential p T := Iff.rfl

variable (K : Type) [CommRing K] [Algebra K A] {T : CoordPolynomial A dep}

omit [Fact p.Prime] [Fintype ι] in
theorem coeff_mem_coeffSpan (T : CoordPolynomial A dep) (I : WittMultiIndex dep) : T.coeff I ∈ coeffSpan p K T (slotDegree p I) :=
  Submodule.subset_span ⟨I, rfl, rfl⟩

theorem coeffSpan_gradedMonoid (h : IsWittExponential p T) : SetLike.GradedMonoid (coeffSpan p K T) where
  one_mem := by
    simpa only [show T.coeff 0 = 1 from h.zero, slot_degree_zero] using coeff_mem_coeffSpan (p := p) K T 0
  mul_mem := fun _ _ _ _ hx hy => h.mul_mem2 K hx hy

theorem linear_coeff_eq_pow (hp : (p : A) = 0) (h : IsWittExponential p T) (l : ι) (h0 : 0 < dep l) (k : ℕ)
    (hk : k < dep l) :
    T.coeff (Finsupp.single (coord3 l k hk) 1) = T.coeff (Finsupp.single (coord3 l 0 h0) 1) ^ p ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_one]
  | succ k ih =>
    calc _ = T.coeff (Finsupp.single (coord3 l k (by omega)) 1) ^ p := (h.coeff_single_pow_p_eq_next hp l k 1 hk).symm
      _ = _ := by rw [ih, ← pow_mul, ← pow_succ]

theorem linear_coeff_pow_nilpotent (hp : (p : A) = 0) (h : IsWittExponential p T) (l : ι) (h0 : 0 < dep l) :
    T.coeff (Finsupp.single (coord3 l 0 h0) 1) ^ p ^ dep l = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = dep l := ⟨dep l - 1, by omega⟩
  have e : p ^ dep l = p ^ k * p := by rw [← hk, pow_succ]
  rw [e, pow_mul, ← linear_coeff_eq_pow hp h l h0 k (by omega)]
  exact h.coeff_last_slot_pow_p_eq_zero hp (coord3 l k (by omega)) hk one_ne_zero

end AuxiliaryTheory.CoordinateModels.WittPolynomials.GradedExponentials
