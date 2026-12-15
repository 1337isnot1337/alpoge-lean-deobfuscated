/- Reading edition
Defines homogenization of integer polynomials by padding each exponent with a
complementary extra variable and proves degree, coefficient and evaluation properties,
including dehomogenization at a nonzero scaling coordinate.
-/

module
public import P.Arithmetic.W.WittIntegerSpecializationAssembly

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.HasSmallRelation3
open MvPolynomial ArithmeticCore.UniformSelection.Core

variable {ι : Type}

theorem sum_option_degree (d : Option ι →₀ ℕ) :
    (d.sum fun _ n => n) = d none + d.some.sum fun _ n => n :=
  Finsupp.sum_option_index _ _ (fun _ => rfl) fun _ _ _ => rfl

theorem degree_eq_sum3 (a : ι →₀ ℕ) : a.degree = a.sum fun _ n => n := rfl

theorem prod_mul_pow_eq {S : Type} [CommMonoid S] (a : ι →₀ ℕ) (c : S) (t : ι → S) :
    (a.prod fun l n => (c * t l) ^ n) = c ^ (a.sum fun _ n => n) * a.prod fun l n => t l ^ n := by
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

theorem aeval_monomial_of_scaled {S : Type} [CommRing S] (x : Option ι → S) (t : ι → S)
    (hx : ∀ l, x (some l) = x none * t l) (d : Option ι →₀ ℕ) (c : ℤ) :
    aeval x (monomial d c) = x none ^ (d.sum fun _ n => n) * aeval t (monomial d.some c) := by
  rw [aeval_monomial, aeval_monomial,
    Finsupp.prod_option_index _ _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), sum_option_degree]
  simp only [hx, prod_mul_pow_eq]
  ring

theorem aeval_sum_homogeneous_scaled {S α : Type} [CommRing S] (x : Option ι → S) (t : ι → S)
    (hx : ∀ l, x (some l) = x none * t l) (k : ℕ) (s : Finset α) (e : α → Option ι →₀ ℕ) (c : α → ℤ)
    (he : ∀ a ∈ s, ((e a).sum fun _ n => n) = k) :
    aeval x (∑ a ∈ s, monomial (e a) (c a)) =
      x none ^ k * aeval t (∑ a ∈ s, monomial (e a).some (c a)) := by
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [aeval_monomial_of_scaled x t hx, he a ha]

theorem totalDegree_sum_monomial_le {σ α : Type} {s : Finset α} {e : α → σ →₀ ℕ} (c : α → ℤ) {k : ℕ}
    (h : ∀ a ∈ s, ((e a).sum fun _ n => n) ≤ k) : (∑ a ∈ s, monomial (e a) (c a)).totalDegree ≤ k :=
  (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun a ha => (totalDegree_monomial_le _ _).trans (h a ha))

theorem coeff_sum_monomial_injOn {σ α : Type} {s : Finset α} {e : α → σ →₀ ℕ} (he : Set.InjOn e s)
    (c : α → ℤ) {a : α} (ha : a ∈ s) : (∑ b ∈ s, monomial (e b) (c b)).coeff (e a) = c a := by
  classical
  rw [coeff_sum, Finset.sum_eq_single a]
  · simp [coeff_monomial]
  · intro b hb hNonzero
    rw [coeff_monomial, ite_eq_right_iff]
    exact fun h => absurd (he (Finset.mem_coe.2 hb) (Finset.mem_coe.2 ha) h) hNonzero
  · exact fun h => absurd ha h

theorem coeff_sum_monomial_cases {σ α : Type} {s : Finset α} {e : α → σ →₀ ℕ}
    (he : Set.InjOn e s) (c : α → ℤ) (d : σ →₀ ℕ) :
    (∑ b ∈ s, monomial (e b) (c b)).coeff d = 0 ∨
      ∃ a, (∑ b ∈ s, monomial (e b) (c b)).coeff d = c a := by
  classical
  by_cases h : ∃ a ∈ s, e a = d
  · obtain ⟨a, ha, rfl⟩ := h
    exact Or.inr ⟨a, coeff_sum_monomial_injOn he c ha⟩
  · refine Or.inl ?_
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [coeff_monomial, ite_eq_right_iff]
    exact fun h' => absurd ⟨b, hb, h'⟩ h

def homogenizeExponent6 (k : ℕ) (a : ι →₀ ℕ) : Option ι →₀ ℕ :=
  a.mapDomain some + Finsupp.single none (k - a.degree)

theorem hom_eq_sum_complemented (k : ℕ) (F : MvPolynomial ι ℤ) :
    hom k F = ∑ a ∈ F.support, monomial (homogenizeExponent6 k a) (F.coeff a) := rfl

theorem complementedExponent_some (k : ℕ) (a : ι →₀ ℕ) : (homogenizeExponent6 k a).some = a := by
  ext l
  simp [homogenizeExponent6, Finsupp.mapDomain_apply_of_injective (Option.some_injective ι)]

theorem complementedExponent_none (k : ℕ) (a : ι →₀ ℕ) : homogenizeExponent6 k a none = k - a.degree := by
  rw [homogenizeExponent6, Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp),
    Finsupp.single_eq_same, zero_add]

theorem homogenizeExponent_injective2 (k : ℕ) : Function.Injective (homogenizeExponent6 (ι := ι) k) := fun a b h => by
  rw [← complementedExponent_some k a, h, complementedExponent_some]

theorem complementedExponent_degree (k : ℕ) {a : ι →₀ ℕ} (ha : (a.sum fun _ n => n) ≤ k) :
    ((homogenizeExponent6 k a).sum fun _ n => n) = k := by
  rw [sum_option_degree, complementedExponent_none, complementedExponent_some, degree_eq_sum3]
  omega

theorem degree_eq_of_mem_support_homogeneous {σ : Type} {H : MvPolynomial σ ℤ} {k : ℕ} (hH : H.IsHomogeneous k)
    {d : σ →₀ ℕ} (hd : d ∈ H.support) : (d.sum fun _ n => n) = k := by
  have h := hH (mem_support_iff.1 hd)
  simpa [Finsupp.weight_apply, Finsupp.sum] using h

theorem some_injOn_support_homogeneous {H : MvPolynomial (Option ι) ℤ} {k : ℕ} (hH : H.IsHomogeneous k) :
    Set.InjOn (fun d : Option ι →₀ ℕ => d.some) (H.support : Set (Option ι →₀ ℕ)) := by
  intro d hd d' hd' h
  dsimp only at h
  have e₁ := degree_eq_of_mem_support_homogeneous hH (Finset.mem_coe.1 hd)
  have e₂ := degree_eq_of_mem_support_homogeneous hH (Finset.mem_coe.1 hd')
  rw [sum_option_degree, h] at e₁
  rw [sum_option_degree] at e₂
  ext o
  cases o with
  | none => omega
  | some l => simpa using DFunLike.congr_fun h l

def dehomogenize12 (H : MvPolynomial (Option ι) ℤ) : MvPolynomial ι ℤ :=
  ∑ d ∈ H.support, monomial d.some (H.coeff d)

theorem aeval_intCast_eq {σ : Type} (x : σ → ℤ) (H : MvPolynomial σ ℤ) :
    aeval (fun o => (x o : ℚ)) H = ((eval x H : ℤ) : ℚ) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem homogenization_properties : HomogenizationProperties := by
  intro ι k
  refine ⟨fun F hF => ⟨?_, fun d => ?_, fun S _ x t hx => ?_⟩, ?_⟩
  · rw [hom_eq_sum_complemented]
    exact totalDegree_sum_monomial_le _ fun a ha => (complementedExponent_degree k ((le_totalDegree ha).trans hF)).le
  · rw [hom_eq_sum_complemented]
    rcases coeff_sum_monomial_cases (e := homogenizeExponent6 k) (fun _ _ _ _ h => homogenizeExponent_injective2 k h)
      (fun a => F.coeff a) d with h | ⟨a, h⟩
    exacts [Or.inl h, Or.inr ⟨a, h⟩]
  · rw [hom_eq_sum_complemented, aeval_sum_homogeneous_scaled x t hx k F.support (homogenizeExponent6 k) (fun a => F.coeff a)
      fun a ha => complementedExponent_degree k ((le_totalDegree ha).trans hF)]
    simp only [complementedExponent_some]
    conv_rhs => rw [F.as_sum]
  · intro H x t m J hIndexJ hHNonneg hHomog hQuadLower hx0 hx hRealization
    obtain ⟨hdeg, hcoeff⟩ := hQuadLower
    have hinj := some_injOn_support_homogeneous hHomog
    unfold ArithmeticCore.UniformSelection.Core.IsTranslationBound SmallHeight
    refine ⟨dehomogenize12 H, ?_, ⟨?_, fun a => ?_⟩, ?_⟩
    · obtain ⟨d, hd⟩ := ne_zero_iff.1 hHNonneg
      rw [ne_zero_iff]
      refine ⟨d.some, ?_⟩
      rwa [show (dehomogenize12 H).coeff d.some = H.coeff d from
        coeff_sum_monomial_injOn hinj (fun d => H.coeff d) (mem_support_iff.2 hd)]
    · refine totalDegree_sum_monomial_le _ fun d hd => ?_
      have h := degree_eq_of_mem_support_homogeneous hHomog hd
      rw [sum_option_degree] at h
      omega
    · rcases (show (dehomogenize12 H).coeff a = 0 ∨ ∃ d, (dehomogenize12 H).coeff a = H.coeff d from
        coeff_sum_monomial_cases hinj (fun d => H.coeff d) a) with h | ⟨d, h⟩
      · rw [h]
        simp [integerLogHeight, hIndexJ]
      · rw [h]
        exact hcoeff d
    · have key := aeval_sum_homogeneous_scaled (fun o => (x o : ℚ)) t hx k H.support (fun d => d)
        (fun d => H.coeff d) fun d hd => degree_eq_of_mem_support_homogeneous hHomog hd
      rw [← H.as_sum, aeval_intCast_eq, hRealization, Int.cast_zero] at key
      have hxZeroEq : ((x none : ℤ) : ℚ) ^ k ≠ 0 := pow_ne_zero _ (Int.cast_ne_zero.2 hx0)
      exact (mul_eq_zero.1 key.symm).resolve_left hxZeroEq

end ArithmeticCore.UniformSelection.HasSmallRelation3
