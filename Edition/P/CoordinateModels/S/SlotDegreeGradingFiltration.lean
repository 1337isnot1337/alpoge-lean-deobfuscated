/- Reading edition
Proves slot degree is additive, defines a multiplicative filtration on doubly indexed
polynomials by combined slot degree, and shows the addition pullback respects this
grading.
-/

module
public import P.CoordinateModels.W.WittCoordinateVariableCoefficients

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.AdditionPullback
open MvPolynomial WittAuxiliary

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] [DecidableEq ι]

theorem slot_degree_add (a b : WittMultiIndex dep) : slotDegree p (a + b) = slotDegree p a + slotDegree p b := by
  ext l; exact map_add (Finsupp.weight _) a b

theorem slot_degree_zero : slotDegree p (0 : WittMultiIndex dep) = 0 := by
  ext l; exact map_zero (Finsupp.weight _)

theorem slot_degree_single (v : CoordIndex dep) (l : ι) :
    slotDegree p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 := by
  rw [slotDegree, Finsupp.weight_single, one_smul]

variable (p dep K) in
def slotGradingFiltration (l : ι) : Filtration2 (CoordPolynomial (CoordPolynomial K dep) dep) where
  F x :=
    { carrier := {G | ∀ I, ∀ a ∈ (G.coeff I).support, ((slotDegree p a l + slotDegree p I l : ℕ) : ℤ) = x}
      zero_mem' := fun I a ha => by simp at ha
      add_mem' := fun {G H} hG hH I a ha => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        exacts [hG I a h, hH I a h]
      neg_mem' := fun {G} hG I a ha => hG I a (by simpa using ha) }
  one := by
    intro I a ha
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [← C_1] at ha
      rw [WeightedBounds.eq_zero_of_mem_support_C ha, slot_degree_zero]
      simp
    · simp at ha
  mul := by
    intro x y G H hG hH I a ha
    rw [coeff_mul] at ha
    obtain ⟨⟨I₁, I₂⟩, hI, ha'⟩ := Finset.mem_biUnion.mp (support_sum ha)
    obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha')
    have hI' : I₁ + I₂ = I := by simpa using hI
    rw [← hG I₁ a₁ h₁, ← hH I₂ a₂ h₂, ← hI', slot_degree_add, slot_degree_add]
    simp only [Pi.add_apply]
    push_cast
    ring

theorem monomial_mem_slotGrading (l : ι) (I a : WittMultiIndex dep) (c : K) :
    (monomial I (monomial a c) : CoordPolynomial (CoordPolynomial K dep) dep) ∈
      (slotGradingFiltration p dep K l).F (slotDegree p a l + slotDegree p I l : ℕ) := by
  intro J b hb
  have hIEqJ : I = J := by_contra fun hIJ => by simp [coeff_monomial, hIJ] at hb
  subst hIEqJ
  rw [coeff_monomial, if_pos rfl] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem monomial_mem_slotGrading_of_eq {l : ι} {I a : WittMultiIndex dep} {c : K} {x : ℤ}
    (h : ((slotDegree p a l + slotDegree p I l : ℕ) : ℤ) = x) :
    (monomial I (monomial a c) : CoordPolynomial (CoordPolynomial K dep) dep) ∈ (slotGradingFiltration p dep K l).F x := by
  rw [← h]
  exact monomial_mem_slotGrading l I a c

variable [Fact p.Prime]

theorem additionPullback_X_mem (l : ι) (v : CoordIndex dep) :
    wittAdditionPullback p dep K (X v) ∈ (slotGradingFiltration p dep K l).F ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ) := by
  have hSingleWeightEq : ∀ i (hi : i < dep v.1.1), ((slotDegree p (Finsupp.single (mkCoord _ i hi) 1) l : ℕ) : ℤ) =
      (if v.1.1 = l then 1 else 0) * (p : ℤ) ^ i := fun i hi => by
    rw [slot_degree_single]
    by_cases h : v.1.1 = l <;> simp [mkCoord, h]
  have h₁ : HasWittDegreeBound (slotGradingFiltration p dep K l) (if v.1.1 = l then 1 else 0) v.1.2
      (WittVector.map (C : CoordPolynomial K dep →+* CoordPolynomial (CoordPolynomial K dep) dep) (wittVariables p dep K v.1.1)) := fun i hi => by
    have hi' := hi.trans_lt v.2
    rw [WittVector.map_coeff, wittVariables_coeff hi']
    exact monomial_mem_slotGrading_of_eq (I := 0) (a := Finsupp.single (mkCoord _ i hi') 1) (c := (1 : K))
      (by rw [slot_degree_zero, Pi.zero_apply, add_zero, hSingleWeightEq])
  have h₂ : HasWittDegreeBound (slotGradingFiltration p dep K l) (if v.1.1 = l then 1 else 0) v.1.2
      (wittVariables p dep (CoordPolynomial K dep) v.1.1) := fun i hi => by
    have hi' := hi.trans_lt v.2
    rw [wittVariables_coeff hi']
    exact monomial_mem_slotGrading_of_eq (I := Finsupp.single (mkCoord _ i hi') 1) (a := 0) (c := (1 : K))
      (by rw [slot_degree_zero, Pi.zero_apply, zero_add, hSingleWeightEq])
  rw [additionPullback_X_eq_coeff_sum]
  convert (h₁.add h₂) v.1.2 le_rfl using 2
  by_cases h : v.1.1 = l <;> simp [h]

theorem additionPullback_monomial_mem (l : ι) (b : WittMultiIndex dep) (c : K) :
    wittAdditionPullback p dep K (monomial b c) ∈ (slotGradingFiltration p dep K l).F (slotDegree p b l) := by
  have hK : ∀ k : K, algebraMap K (CoordPolynomial (CoordPolynomial K dep) dep) k ∈ (slotGradingFiltration p dep K l).F 0 := fun k =>
    monomial_mem_slotGrading_of_eq (I := 0) (a := 0) (c := k) (by rw [slot_degree_zero]; rfl)
  rw [aeval_unique (wittAdditionPullback p dep K)]
  refine Filtration2.aeval_mem_of_homogeneous _ hK (fun v => ((if v.1.1 = l then p ^ v.1.2 else 0 : ℕ) : ℤ)) _ _ _
    (fun v _ => additionPullback_X_mem l v) fun a ha => ?_
  obtain rfl := Finset.mem_singleton.1 (support_monomial_subset ha)
  exact weight_nat_cast a

theorem exists_support_slotDegree_split {I a : WittMultiIndex dep} {Q : CoordPolynomial K dep} (ha : a ∈ ((wittAdditionPullback p dep K Q).coeff I).support) :
    ∃ b ∈ Q.support, slotDegree p b = slotDegree p a + slotDegree p I := by
  rw [mem_support_iff, Q.as_sum, map_sum, coeff_sum, coeff_sum] at ha
  obtain ⟨b, hb, hSummandNeZero⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  refine ⟨b, hb, funext fun l => ?_⟩
  exact_mod_cast (additionPullback_monomial_mem l b _ I a (mem_support_iff.2 hSummandNeZero)).symm

end AuxiliaryTheory.CoordinateModels.WittPolynomials.AdditionPullback
