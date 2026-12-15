/- Reading edition
Selects jointly algebraically independent subfamilies from two finite families and proves
that specialization preserves integer polynomial relations with fixed parameters.
-/

module
public import P.Consequences.E.ExplicitLogCotangentHeightStatements
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.BoundedAlgebraicityStatement
open MvPolynomial ArithmeticCore.V.Vojta

theorem alg_of_size_mono2 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, (polynomial_bound_properties2 (Option τ) Unit g g' H H).1 h hb, hz⟩

theorem aeval_comp_ring_hom3 {σ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (y : σ → K)
    (H : MvPolynomial σ ℤ) : aeval (f ∘ y) H = f (aeval y H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem alg_of_size_of_injective_map {τ K L : Type} [CommRing K] [CommRing L] (f : K →+* L) (hf : Function.Injective f)
    {y : τ → K} {x : K} {g : ℕ} (h : AlgOfSize2 g (f ∘ y) (f x)) : AlgOfSize2 g y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨H, hH, hb, hf ?_⟩
  have e : (fun o : Option τ => o.elim (f x) (f ∘ y)) = f ∘ fun o : Option τ => o.elim x y := by
    funext o; cases o <;> rfl
  rw [map_zero, ← aeval_comp_ring_hom3, ← e]
  exact hz

namespace IndependentSubfamilies

variable {K : Type} [Field K] [CharZero K] {J ι : Type}

def sumIndexSet (A : Finset J) (T' : Finset ι) : Set (J ⊕ ι) :=
  Sum.inl '' (A : Set J) ∪ Sum.inr '' (T' : Set ι)

theorem image_sum_index_set_eq_range (Y : J → K) (ξ : ι → K) (A : Finset J) (T' : Finset ι) :
    Sum.elim Y ξ '' sumIndexSet A T' = Set.range (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) := by
  ext z
  simp only [sumIndexSet, Set.image_union, Set.image_image, Sum.elim_inl, Sum.elim_inr, Set.Sum.elim_range,
    Set.mem_union, Set.mem_image, Set.mem_range, Finset.mem_coe, Subtype.exists, exists_prop]

theorem independent_sum_of_indep_on (Y : J → K) (ξ : ι → K) (A : Finset J) (T' : Finset ι)
    (h : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sumIndexSet A T')) :
    AlgebraicIndependent ℚ (Sum.elim (fun j : A => Y j) fun t : T' => ξ t) := by
  let g : A ⊕ T' → sumIndexSet A T' := Sum.elim (fun j => ⟨Sum.inl j, Or.inl ⟨j, j.2, rfl⟩⟩)
    (fun t => ⟨Sum.inr t, Or.inr ⟨t, t.2, rfl⟩⟩)
  have hg : Function.Injective g := by
    rintro (a | a) (b | b) hab <;> have h := congrArg Subtype.val hab <;>
      simp only [g, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inr_ne_inl h).elim
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))
  convert h.comp g hg using 1
  funext z
  rcases z with z | z <;> rfl

end IndependentSubfamilies

open IndependentSubfamilies in
theorem exists_pair_det_eq_vanishingProduct {K : Type} [Field K] [CharZero K] {γ ι : Type} [Fintype γ] [Fintype ι] (Y : γ → K)
    (ξ : ι → K) :
    ∃ (U : Finset γ) (T : Finset ι), AlgebraicIndependent ℚ (Sum.elim (fun u : U => Y u) fun t : T => ξ t) ∧
      (∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range fun u : U => Y u)) (Y j)) ∧
      ∀ i, IsAlgebraic (Algebra.adjoin ℚ (Set.range (Sum.elim (fun u : U => Y u) fun t : T => ξ t))) (ξ i) := by
  classical
  obtain ⟨A, hA, hAMax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun A : Finset γ => AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sumIndexSet A ∅)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simp only [sumIndexSet, Finset.coe_empty, Set.image_empty, Set.union_empty]
      exact algebraicIndependent_empty_type⟩⟩
  have hAIndep : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sumIndexSet A ∅) := (Finset.mem_filter.1 hA).2
  have hYAlgebraic : ∀ j, IsAlgebraic (Algebra.adjoin ℚ (Set.range fun u : A => Y u)) (Y j) := by
    intro j
    have hr : Set.range (fun j : A => Y j) = Sum.elim Y ξ '' sumIndexSet A ∅ := by
      rw [image_sum_index_set_eq_range]; ext z; simp
    by_cases hj : j ∈ A
    · exact isAlgebraic_algebraMap (⟨Y j, Algebra.subset_adjoin ⟨⟨j, hj⟩, rfl⟩⟩ :
        Algebra.adjoin ℚ (Set.range fun j : A => Y j))
    · by_contra hRenameBound2
      have hIndepInsert : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sumIndexSet (insert j A) ∅) := by
        have : sumIndexSet (insert j A) (∅ : Finset ι) = insert (Sum.inl j) (sumIndexSet A ∅) := by
          simp [sumIndexSet, Set.image_insert_eq]
        rw [this]
        exact hAIndep.insert (by rw [← hr]; exact hRenameBound2)
      have := hAMax (insert j A) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hIndepInsert⟩)
      rw [Finset.card_insert_of_notMem hj] at this
      omega
  obtain ⟨B, hBMem, hBmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun B : Finset ι => AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sumIndexSet A B)) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, hAIndep⟩⟩
  have hBi : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sumIndexSet A B) := (Finset.mem_filter.1 hBMem).2
  refine ⟨A, B, independent_sum_of_indep_on Y ξ A B hBi, hYAlgebraic, fun i => ?_⟩
  by_cases hi : i ∈ B
  · exact isAlgebraic_algebraMap (⟨ξ i, Algebra.subset_adjoin ⟨Sum.inr ⟨i, hi⟩, rfl⟩⟩ :
      Algebra.adjoin ℚ (Set.range (Sum.elim (fun u : A => Y u) fun t : B => ξ t)))
  · by_contra hRenameBound2
    have hIndepInsert : AlgebraicIndepOn ℚ (Sum.elim Y ξ) (sumIndexSet A (insert i B)) := by
      have : sumIndexSet A (insert i B) = insert (Sum.inr i) (sumIndexSet A B) := by
        simp [sumIndexSet, Set.image_insert_eq, Set.union_insert]
      rw [this]
      exact hBi.insert (by rw [image_sum_index_set_eq_range]; exact hRenameBound2)
    have := hBmax (insert i B) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hIndepInsert⟩)
    rw [Finset.card_insert_of_notMem hi] at this
    omega

theorem eval_map_option_equiv_left_eq_aeval {β Ω E : Type} [CommRing Ω] [CommRing E] [Algebra E Ω]
    (H : MvPolynomial (Option β) ℤ) (a : Ω) (v : β → Ω) :
    ((optionEquivLeft ℤ β H).map (MvPolynomial.map (Int.castRingHom E))).eval₂ (aeval v).toRingHom a =
      aeval (fun o : Option β => o.elim a v) H := by
  induction H using MvPolynomial.induction_on with
  | C n =>
    rw [optionEquivLeft_C, Polynomial.map_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p o hp =>
    cases o <;> simp_all [Polynomial.map_mul, Polynomial.eval₂_mul, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem aeval_after_substituting_left {E L γ ι : Type} [Field E] [Field L] [Algebra E L] (c : γ → E) (y : ι → L)
    (f : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (aeval (Sum.elim (fun j => C (c j)) X) f : MvPolynomial ι E) =
      aeval (Sum.elim (fun j => algebraMap E L (c j)) y) f := by
  induction f using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

theorem specialises_with_fixed_constants {E K₀ γ ι : Type} [Field E] [Field K₀] [Algebra E K₀] (c : γ → E) (points10 : ι → K₀)
    (x : ι → E) (h : SpecializesPolynomialRelations E points10 x) (f : MvPolynomial (γ ⊕ ι) ℤ)
    (hf : aeval (Sum.elim (fun j => algebraMap E K₀ (c j)) points10) f = 0) : aeval (Sum.elim c x) f = 0 := by
  have h1 := h _ ((aeval_after_substituting_left c points10 f).trans hf)
  rw [aeval_after_substituting_left c x f] at h1
  simpa using h1

end ArithmeticResults.LogCotangent2.BoundedAlgebraicityStatement
