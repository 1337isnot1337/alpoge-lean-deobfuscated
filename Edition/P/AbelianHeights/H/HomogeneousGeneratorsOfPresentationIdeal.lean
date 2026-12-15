/- Reading edition
Gives a bounded family of weighted-homogeneous generators of the presentation ideal, up to
factorial powers, whose span also contains monic integral relations for every extra
generator.
-/

module
public import P.AbelianHeights.C.ChartDataToConeDatum
import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
open MvPolynomial ArithmeticCore.V.Vojta ArithmeticCore.Specialization12 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem bounded_mono {σ : Type} {b b' : ℕ} {p : MvPolynomial σ ℤ} (h : b ≤ b') (hp : Bounded2 b p) :
    Bounded2 b' p :=
  (polynomial_bound_properties2 σ σ b b' p p).1 h hp

private theorem support_weightedComponent_subset {σ : Type} (w : σ → ℕ) (m : ℕ) (p : MvPolynomial σ ℤ) :
    (weightedHomogeneousComponent w m p).support ⊆ p.support := by
  classical
  intro d hd
  rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hd
  rw [mem_support_iff]
  split_ifs at hd
  · exact hd
  · exact absurd rfl hd

private theorem bounded_weighted_homogeneous_component2 {σ : Type} (w : σ → ℕ) (m : ℕ) {b : ℕ} {p : MvPolynomial σ ℤ}
    (hp : Bounded2 b p) : Bounded2 b (weightedHomogeneousComponent w m p) := by
  classical
  refine ⟨(totalDegree_le_of_support_subset (support_weightedComponent_subset w m p)).trans hp.1, le_trans ?_ hp.2⟩
  refine (Finset.sum_le_sum fun d _ => ?_).trans
    (Finset.sum_le_sum_of_subset (f := fun d => (p.coeff d).natAbs) (support_weightedComponent_subset w m p))
  rw [coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

private theorem weight_le_mul_total_degree {σ : Type} {w : σ → ℕ} {c : ℕ} (hw : ∀ i, w i ≤ c) {p : MvPolynomial σ ℤ}
    {d : σ →₀ ℕ} (hd : d ∈ p.support) : Finsupp.weight w d ≤ c * p.totalDegree := by
  rw [Finsupp.weight_apply]
  calc (d.sum fun i e => e • w i) ≤ d.sum fun _ e => c * e := by
        simp only [Finsupp.sum]
        exact Finset.sum_le_sum fun i _ => by rw [smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_right _ (hw i)
    _ = c * d.sum fun _ e => e := by simp only [Finsupp.sum, Finset.mul_sum]
    _ ≤ c * p.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree hd)

private theorem mem_span_of_components_mem {σ : Type} (w : σ → ℕ) {K : ℕ} {p : MvPolynomial σ ℤ}
    (hK : ∀ d ∈ p.support, Finsupp.weight w d ≤ K) {S : Set (MvPolynomial σ ℤ)}
    (hS : ∀ k ≤ K, weightedHomogeneousComponent w k p ∈ Ideal.span S) : p ∈ Ideal.span S := by
  classical
  have hsub : Function.support (fun k => weightedHomogeneousComponent w k p) ⊆
      ((Finset.range (K + 1) : Finset ℕ) : Set ℕ) := fun k hk => by
    by_contra hEqOn
    refine hk (weightedHomogeneousComponent_eq_zero' k p fun d hd hdk => hEqOn ?_)
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (hdk ▸ hK d hd)))
  have hp := finsum_weightedHomogeneousComponent w p
  rw [finsum_eq_sum_of_support_subset _ hsub] at hp
  rw [← hp]
  exact Ideal.sum_mem _ fun k hk => hS k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

private theorem bounded_eval_monic_relation {P : NormalThetaPresentation g M} {s : ℕ} (y : P.η)
    {q : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℤ)} (hq : UnivariateCoefficientBound s q) :
    Bounded2 (3 * s + 1) (q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.PresentationVariable2 ℤ)) := by
  rw [Polynomial.eval₂_eq_sum_range]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have hTermBound : ∀ k ∈ Finset.range (q.natDegree + 1),
      Bounded2 (s + s) (rename Sum.inl (q.coeff k) * (X (Sum.inr y) : MvPolynomial P.PresentationVariable2 ℤ) ^ k) := by
    intro k hk
    have hk' : k ≤ s := by have := Finset.mem_range.mp hk; have := hq.1; omega
    have hc : Bounded2 s (rename Sum.inl (q.coeff k) : MvPolynomial P.PresentationVariable2 ℤ) :=
      (polynomial_bound_properties2 (ThetaCharacteristic g M) P.PresentationVariable2 s s (q.coeff k) (q.coeff k)).2.2.2.2.2.2.2.2.2.1 (hq.2 k) Sum.inl
    have hX : Bounded2 1 (X (Sum.inr y) : MvPolynomial P.PresentationVariable2 ℤ) :=
      (polynomial_bound_properties2 P.PresentationVariable2 P.PresentationVariable2 1 1 0 0).2.2.1 (Sum.inr y)
    have hPowBound : Bounded2 s ((X (Sum.inr y) : MvPolynomial P.PresentationVariable2 ℤ) ^ k) :=
      bounded_mono (by omega) ((polynomial_bound_properties2 P.PresentationVariable2 P.PresentationVariable2 1 1 (X (Sum.inr y)) 0).2.2.2.2.2.2.2.1 hX k)
    exact (polynomial_bound_properties2 P.PresentationVariable2 P.PresentationVariable2 s s _ _).2.2.2.2.2.2.1 hc hPowBound
  have hsum := ((polynomial_bound_properties2 P.PresentationVariable2 ℕ (s + s) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (Finset.range (q.natDegree + 1))
    (fun k => rename Sum.inl (q.coeff k) * (X (Sum.inr y) : MvPolynomial P.PresentationVariable2 ℤ) ^ k) hTermBound).1
  refine bounded_mono ?_ hsum
  rw [Finset.card_range]
  have := hq.1
  omega

theorem exists_bounded_homogeneous_generators {G : ℕ → ℕ} (hG : Good G) (hT : IsAdmissibleGrowth G) {P : NormalThetaPresentation g M}
    {s : ℕ} (hP : BoundedPresentation2 P s) :
    ∃ f : Fin (G^[2] s) → MvPolynomial P.PresentationVariable2 ℤ,
      (∀ j, f j ∈ P.relationIdeal2 ∧ Bounded2 (G^[2] s) (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.lossWeight e) ∧
      (∀ F ∈ P.relationIdeal2, ∃ a : ℕ, (G^[2] s)! ^ a • F ∈ Ideal.span (Set.range f)) ∧
      ∀ y, ∃ q : Polynomial (MvPolynomial (ThetaCharacteristic g M) ℤ), q.Monic ∧ UnivariateCoefficientBound (G^[2] s) q ∧
        q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.PresentationVariable2 ℤ) ∈ Ideal.span (Set.range f) := by
  classical
  have hx : (s + 2) ^ (s + 2) ≤ G s := hG.2 s
  have hPowLe : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsx : 3 * s + 2 ≤ G s := by nlinarith
  have hGIter : G s ≤ G^[2] s := by
    have h1 : G s + 2 ≤ (G s + 2) ^ (G s + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 (G s)
    show G s ≤ G (G s)
    omega
  obtain ⟨τ, _, yb, hyb, hSized⟩ := hP.sized
  let w : P.PresentationVariable2 → ThetaFiberFractionField g := fun l => baseFractionToFiberField g (P.generator4 l)
  have hcard : Fintype.card P.η ≤ s := by
    have h2 := hSized.2.1
    rw [Fintype.card_sum, Fintype.card_sum] at h2
    omega
  have hGradedFamily2 : (IndependentParameterField.mk (ThetaFiberFractionField g) τ yb hyb).StructuralData s w := by
    refine ⟨hSized.1, le_trans ?_ hSized.2.1, fun l => hSized.2.2 (Sum.inl l)⟩
    rw [Fintype.card_sum (α := P.PresentationVariable2)]
    exact Nat.le_add_right _ _
  let specializeHom : FunctionField3 g →+* ThetaFiberFractionField g := baseFractionToFiberField g
  have key : ∀ F : MvPolynomial P.PresentationVariable2 ℤ, aeval w F = specializeHom (aeval P.generator4 F) := fun F => by
    rw [aeval_def, aeval_def, eval₂_comp_left specializeHom]
    congr 1
    exact RingHom.ext_int _ _
  have hmem : ∀ F, F ∈ differenceChartEquations (K := (IndependentParameterField.mk (ThetaFiberFractionField g) τ yb hyb).K) w ↔ F ∈ P.relationIdeal2 := fun F => by
    rw [RingHom.mem_ker, NormalThetaPresentation.relationIdeal2, RingHom.mem_ker]
    change aeval w F = 0 ↔ _
    rw [key]
    exact map_eq_zero_iff specializeHom (baseFractionToFiberField g).injective
  obtain ⟨f₀, hf₀, hExpansion⟩ := hT.2.2.1 (IndependentParameterField.mk (ThetaFiberFractionField g) τ yb hyb) s P.PresentationVariable2 w hGradedFamily2
  choose q hqm hqb hMemAux2 using hP.integral
  let base : Fin (G s) ⊕ P.η → MvPolynomial P.PresentationVariable2 ℤ :=
    Sum.elim f₀ fun y => (q y).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))
  have hBaseMem6 : ∀ b, base b ∈ P.relationIdeal2 := by
    rintro (j | y)
    · exact (hmem _).1 (hf₀ j).1
    · exact hMemAux2 y
  have hbase : ∀ b, Bounded2 (G s) (base b) := by
    rintro (j | y)
    · exact (hf₀ j).2
    · exact bounded_mono (by omega) (bounded_eval_monic_relation y (hqb y))
  have hw : ∀ i, P.lossWeight i ≤ s + 1 := by
    rintro (a | y)
    · show 1 ≤ s + 1
      omega
    · exact (hP.weight y).trans (Nat.le_succ s)
  let ι := (Fin (G s) ⊕ P.η) × Fin ((s + 1) * G s + 1)
  let comp : ι → MvPolynomial P.PresentationVariable2 ℤ := fun i => weightedHomogeneousComponent P.lossWeight (i.2 : ℕ) (base i.1)
  have hCardLe : Fintype.card ι ≤ G^[2] s := by
    have hc : Fintype.card ι = (G s + Fintype.card P.η) * ((s + 1) * G s + 1) := by
      simp [ι, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    rw [hc]
    set x := G s
    have h1 : x + Fintype.card P.η ≤ (x + 2) ^ 2 := by nlinarith
    have h2 : (s + 1) * x + 1 ≤ (x + 2) ^ 2 := by nlinarith
    have h3 : (x + 2) ^ 2 * (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h4 := hG.2 x
    show _ ≤ G x
    exact (Nat.mul_le_mul h1 h2).trans (h3.trans h4)
  let e := Fintype.equivFin ι
  let f : Fin (G^[2] s) → MvPolynomial P.PresentationVariable2 ℤ := fun j =>
    if h : (j : ℕ) < Fintype.card ι then comp (e.symm ⟨j, h⟩) else 0
  have hf_comp : ∀ i, comp i ∈ Set.range f := fun i => by
    refine ⟨⟨e i, (e i).2.trans_le hCardLe⟩, ?_⟩
    show (if h : ((e i : ℕ)) < Fintype.card ι then comp (e.symm ⟨e i, h⟩) else 0) = comp i
    rw [dite_eq_left (e i).2]
    simp
  have hBaseMemSpan : ∀ b, base b ∈ Ideal.span (Set.range f) := fun b =>
    mem_span_of_components_mem P.lossWeight (K := (s + 1) * G s)
      (fun d hd => (weight_le_mul_total_degree hw hd).trans (Nat.mul_le_mul_left _ (hbase b).1))
      fun k hk => Ideal.subset_span (hf_comp (b, ⟨k, Nat.lt_succ_of_le hk⟩))
  refine ⟨f, fun j => ?_, fun F hF => ?_, fun y => ?_⟩
  · by_cases h : (j : ℕ) < Fintype.card ι
    · have hfj : f j = comp (e.symm ⟨j, h⟩) := dite_eq_left h
      rw [hfj]
      exact ⟨P.weighted_component_mem_kernel (hBaseMem6 _) _,
        bounded_weighted_homogeneous_component2 _ _ (bounded_mono hGIter (hbase _)),
        ⟨_, weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩⟩
    · have hfj : f j = 0 := dite_eq_right h
      rw [hfj]
      exact ⟨zero_mem _, (polynomial_bound_properties2 P.PresentationVariable2 P.PresentationVariable2 (G^[2] s) 0 0 0).2.1,
        ⟨0, isWeightedHomogeneous_zero _ _ _⟩⟩
  · obtain ⟨a, ha⟩ := hExpansion F ((hmem F).2 hF)
    obtain ⟨c, hc⟩ : (G s)! ∣ (G^[2] s)! := Nat.factorial_dvd_factorial hGIter
    have hle : Ideal.span (Set.range f₀) ≤ Ideal.span (Set.range f) :=
      Ideal.span_le.2 (Set.range_subset_iff.2 fun j => hBaseMemSpan (Sum.inl j))
    refine ⟨a, ?_⟩
    rw [hc, mul_pow, mul_comm ((G s)! ^ a), mul_smul]
    exact nsmul_mem (hle ha) _
  · exact ⟨q y, hqm y, ⟨(hqb y).1.trans (by omega), fun k => bounded_mono (by omega) ((hqb y).2 k)⟩,
      hBaseMemSpan (Sum.inr y)⟩

end ArithmeticCore.AbelianHeights2.CyclotomicSpecialization
