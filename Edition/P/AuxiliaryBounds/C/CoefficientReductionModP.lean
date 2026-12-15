/- Reading edition
Reduces finitely supported vectors over ℤ/p^(j+1) to coefficients mod p, proves additivity
and basis behaviour, builds basis changes fixing prefixes, and constructs projective lifts
of coordinate pairs.
-/

module
public import P.AuxiliaryBounds.F.FunctionalElementCutoffIndependence

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (vanishesBelow)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}
namespace DenseLattice
theorem two_le_prime_pow_succ : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)
theorem slot_compression_zero_nat_cast3 (n : ℕ) (hn : n < p) : slotCompression p 0 ((n : ℕ) : ZMod (p ^ (j + 1))) = n := by
  have : n < p ^ (j + 1) := hn.trans_le (Nat.le_self_pow j.succ_ne_zero p)
  simp [slotCompression, ZMod.val_natCast, Nat.mod_eq_of_lt this]
theorem slot_compression_zero_val_cast (c : ZMod p) : slotCompression p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  rw [slot_compression_zero_nat_cast3 _ (ZMod.val_lt c), ZMod.natCast_zmod_val]
theorem reduce_coeffs_basis (l : ℕ) : reduceCoeffs (basisVector l : PrimePowerCoordSpace p j) = Finsupp.single l 1 := by
  simpa [reduceCoeffs, basisVector] using
    congrArg (Finsupp.single l) (slot_compression_zero_nat_cast3 (p := p) (j := j) 1 (Fact.out : p.Prime).one_lt)
theorem reduce_coeffs_add (a b : PrimePowerCoordSpace p j) : reduceCoeffs (a + b) = reduceCoeffs a + reduceCoeffs b :=
  Finsupp.ext fun l => by simp [reduceCoeffs, digit_zero_add]
theorem reduce_coeffs_smul (c : ZMod (p ^ (j + 1))) (a : PrimePowerCoordSpace p j) : reduceCoeffs (c • a) = slotCompression p 0 c • reduceCoeffs a :=
  Finsupp.ext fun l => by simp [reduceCoeffs, digit_zero_mul]
theorem exists_reduce_coeffs_eq (d : CoordSpace p) : ∃ a : PrimePowerCoordSpace p j, reduceCoeffs a = d :=
  ⟨d.mapRange (fun c => ((c.val : ℕ) : ZMod (p ^ (j + 1)))) (by simp),
    Finsupp.ext fun l => by
      rw [reduceCoeffs, Finsupp.mapRange_apply, Finsupp.mapRange_apply]; exact slot_compression_zero_val_cast _⟩
theorem exists_compatible_group_reduction (g : LinearGroup p j) : ∃ c : finitaryGL p, ∀ a, c.1 (reduceCoeffs a) = reduceCoeffs (g.1 a) := by
  obtain ⟨b, -, hb, -⟩ := exists_surjective_group_reduction (p := p) (n := j)
  exact ⟨⟨(b g).1, (b g).2⟩, hb g⟩
omit [Fact p.Prime] in
theorem identity_generator_eq_standard_coordinate (l : ℕ) : basisImage (1 : LinearGroup p j) l = basisVector l := rfl
theorem reduce_coeffs_survives_ne_zero (g : LinearGroup p j) (i : ℕ) : reduceCoeffs (basisImage g i) ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_compatible_group_reduction g
  rw [basisImage, ← hc, reduce_coeffs_basis]
  exact (LinearEquiv.map_ne_zero_iff _).2 (Finsupp.single_ne_zero.2 one_ne_zero)
theorem linearIndependent_single_pair {i i' : ℕ} (h : i ≠ i') :
    LinearIndependent (ZMod p) ![(Finsupp.single i 1 : CoordSpace p), Finsupp.single i' 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := Finsupp.ext_iff.1 hst i
  have h2 := Finsupp.ext_iff.1 hst i'
  simp [h, Ne.symm h] at h1 h2
  exact ⟨h1, h2⟩
theorem exists_generator_fixing_earlier_basis {i : ℕ} {a : PrimePowerCoordSpace p j} (ha : ¬ supportBelow p i (reduceCoeffs a)) :
    ∃ g : LinearGroup p j, basisImage g i = a ∧ ∀ l < i, basisImage g l = basisVector l := by
  let v : Fin (i + 1) → PrimePowerCoordSpace p j := Fin.snoc (fun k : Fin i => basisVector k) a
  have hVectorEqSnoc : (fun k => reduceCoeffs (v k)) =
      Fin.snoc (fun k : Fin i => (Finsupp.single (k : ℕ) 1 : CoordSpace p)) (reduceCoeffs a) := by
    funext k
    exact Fin.lastCases (by simp [v]) (fun k => by simp [v, reduce_coeffs_basis]) k
  have indep : LinearIndependent (ZMod p) fun k => reduceCoeffs (v k) := by
    rw [hVectorEqSnoc, linearIndependent_finSnoc]
    refine ⟨Finsupp.basisSingleOne.linearIndependent.comp (fun k : Fin i => (k : ℕ))
      Fin.val_injective,
      fun mem => ha (Finset.coe_subset.1 ((Finsupp.mem_supported _ _).1
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun k =>
          Finsupp.single_mem_supported _ _ (by simp)) mem)))⟩
  obtain ⟨g, hg⟩ := exists_uniform_realization v indep Fin.valEmbedding
  refine ⟨g, ?_, fun l hl => ?_⟩
  · simpa [v] using hg (Fin.last i)
  · have := hg (Fin.castSucc ⟨l, hl⟩)
    simp only [v, Fin.snoc_castSucc] at this
    exact this
theorem support_below_zero_iff {d : CoordSpace p} : supportBelow p 0 d ↔ d = 0 := by
  simp [supportBelow, Finset.subset_empty]
theorem ne_zero_of_not_support_below {i : ℕ} {d : CoordSpace p} (h : ¬ supportBelow p i d) : d ≠ 0 := by
  rintro rfl
  exact h (by simp [supportBelow])
theorem exists_generator_with_first_vector {a : PrimePowerCoordSpace p j} (ha : reduceCoeffs a ≠ 0) : ∃ g : LinearGroup p j, basisImage g 0 = a := by
  obtain ⟨g, hg, -⟩ := exists_generator_fixing_earlier_basis (i := 0) (a := a) (by rwa [support_below_zero_iff])
  exact ⟨g, hg⟩
theorem eventually_support_subset_range {R : Type} [Zero R] (a : ℕ →₀ R) :
    ∀ᶠ n in atTop, a.support ⊆ Finset.range n :=
  eventually_atTop.2 ⟨a.support.sup id + 1, fun _ hn _ hx =>
    Finset.mem_range.2 ((Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)).trans_le hn)⟩
theorem span_singleton_le_first_coords_of_support {d : CoordSpace p} {n : ℕ} (h : d.support ⊆ Finset.range n) :
    Submodule.span (ZMod p) {d} ≤ initialCoordSubspace p n :=
  (Submodule.span_singleton_le_iff_mem _ _).2
    ((Finsupp.mem_supported _ _).2 (Finset.coe_subset.2 h))
theorem eventually_span_singleton_le_first_coords (d : CoordSpace p) : ∀ᶠ n in atTop, Submodule.span (ZMod p) {d} ≤ initialCoordSubspace p n :=
  (eventually_support_subset_range d).mono fun _ h => span_singleton_le_first_coords_of_support h
theorem isAdmissibleForm_lapply (i : ℕ) : IsAdmissibleForm p (Finsupp.lapply i) := by
  refine ⟨fun h => ?_, eventually_atTop.2 ⟨i + 1, fun n hn => ?_⟩⟩
  · have := LinearMap.congr_fun h (Finsupp.single i 1)
    simp at this
  · simp [e, Finsupp.single_apply]
    omega
theorem exists_homogeneous_chart_numerator {d : CoordSpace p} (hd : d ≠ 0) : ∃ φ : CoordDual p, IsAdmissibleForm p φ ∧ φ d ≠ 0 := by
  obtain ⟨l, hl⟩ := Finsupp.ne_iff.1 hd
  exact ⟨Finsupp.lapply l, isAdmissibleForm_lapply l, by simpa using hl⟩
theorem IsAdmissibleForm.eventually_vanishes_on_basis_tail {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) :
    ∀ᶠ d in atTop, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 :=
  eventually_forall_ge_atTop.2 hφ.2
private theorem apply_eq_zero_of_vanishes_below {φ : CoordDual p} {i : ℕ} (hφ : vanishesBelow p i φ) {d : CoordSpace p}
    (hd : d.support ⊆ Finset.range i) : φ d = 0 := by
  rw [← Finsupp.sum_single d, Finsupp.sum, map_sum]
  exact Finset.sum_eq_zero fun k hk => by
    rw [← Finsupp.smul_single_one, map_smul, hφ k (Finset.mem_range.1 (hd hk)), _root_.smul_zero]
theorem comp_reduction_symm_eq_of_vanishes_below {g : LinearGroup p j} {i : ℕ} (hg : finitaryLinearGroup.Support2 g i) {c : finitaryGL p}
    (hc : ∀ a, c.1 (reduceCoeffs a) = reduceCoeffs (g.1 a))
    {φ : CoordDual p} (hφ : vanishesBelow p i φ) : φ ∘ₗ c.1.symm.toLinearMap = φ := by
  have key : φ ∘ₗ c.1.toLinearMap = φ := Finsupp.lhom_ext fun l b => by
    show φ (c.1 (Finsupp.single l b)) = φ (Finsupp.single l b)
    rw [← Finsupp.smul_single_one, map_smul, map_smul, map_smul]
    congr 1
    rw [show c.1 (Finsupp.single l 1) = reduceCoeffs (g.1 (basisVector l)) by rw [← hc, reduce_coeffs_basis]]
    rcases lt_or_ge l i with hl | hl
    · rw [hφ l hl]
      exact apply_eq_zero_of_vanishes_below hφ (Finsupp.support_mapRange.trans (hg.2 l hl))
    · rw [show (basisVector l : PrimePowerCoordSpace p j) = Finsupp.single l 1 from rfl, hg.1 l hl]
      exact congrArg φ (reduce_coeffs_basis l)
  exact LinearMap.ext fun v => by simpa using (LinearMap.congr_fun key (c.1.symm v)).symm
def projectiveLineVector (j : ℕ) : OnePoint (ZMod p) → PrimePowerCoordSpace p j
  | OnePoint.infty => basisVector 1
  | (s : ZMod p) => basisVector 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • basisVector 1
def projectiveCompanionVector (j : ℕ) : OnePoint (ZMod p) → PrimePowerCoordSpace p j
  | OnePoint.infty => basisVector 0
  | (_ : ZMod p) => basisVector 1
omit [Fact p.Prime] in
theorem even_linear_form_projective_line_vector (v : OnePoint (ZMod p)) : evenForm (projectiveLineVector j v) = projectiveForm (evenForm (basisVector 0)) (evenForm (basisVector 1)) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s =>
    show tripleForm _ evenEmbedding (basisVector 0 + _ • basisVector 1) = _
    rw [linear_form_add, linear_form_smul]
    rfl
omit [Fact p.Prime] in
theorem even_linear_form_projective_companion (v : OnePoint (ZMod p)) :
    evenForm (projectiveCompanionVector j v) = projectiveCompanion (evenForm (basisVector 0)) (evenForm (basisVector 1)) v := by
  induction v using OnePoint.rec with
  | infty => rfl
  | coe s => rfl
theorem reduce_coeffs_projective_line_vector (v : OnePoint (ZMod p)) :
    reduceCoeffs (projectiveLineVector j v) = pencilLine p (Finsupp.single 0 1) (Finsupp.single 1 1) v := by
  induction v using OnePoint.rec with
  | infty => exact reduce_coeffs_basis 1
  | coe s =>
    show reduceCoeffs (basisVector 0 + _ • basisVector 1) = Finsupp.single 0 1 + s • Finsupp.single 1 1
    rw [reduce_coeffs_add, reduce_coeffs_smul, reduce_coeffs_basis, reduce_coeffs_basis, slot_compression_zero_val_cast]
omit [Fact p.Prime] in
theorem projective_vectors_support_subset_range_two (v : OnePoint (ZMod p)) :
    (projectiveLineVector j v).support ⊆ Finset.range 2 ∧ (projectiveCompanionVector j v).support ⊆ Finset.range 2 := by
  have h : ∀ a : PrimePowerCoordSpace p j, (∀ x, 2 ≤ x → a x = 0) → a.support ⊆ Finset.range 2 :=
    fun a h x hx => Finset.mem_range.2 (by_contra fun hx2 =>
      (Finsupp.mem_support_iff.1 hx) (h x (by omega)))
  have n0 : ∀ x, 2 ≤ x → (0 : ℕ) ≠ x ∧ (1 : ℕ) ≠ x := fun x hx => ⟨by omega, by omega⟩
  induction v using OnePoint.rec <;>
    exact ⟨h _ fun x hx => by simp [projectiveLineVector, n0 x hx], h _ fun x hx => by simp [projectiveCompanionVector, n0 x hx]⟩
theorem exists_projective_generators_preserving_span (v : OnePoint (ZMod p)) :
    ∃ g : LinearGroup p j, basisImage g 0 = projectiveLineVector j v ∧ basisImage g 1 = projectiveCompanionVector j v ∧
    Submodule.span (ZMod (p ^ (j + 1))) (basisImage g '' (({0, 1} : Finset ℕ) : Set ℕ)) =
      Submodule.span (ZMod (p ^ (j + 1))) (basisImage (1 : LinearGroup p j) '' (({0, 1} : Finset ℕ) : Set ℕ)) := by
  have indep : LinearIndependent (ZMod p) fun k => reduceCoeffs (![projectiveLineVector j v, projectiveCompanionVector j v] k) := by
    rw [show (fun k => reduceCoeffs (![projectiveLineVector j v, projectiveCompanionVector j v] k)) = ![reduceCoeffs (projectiveLineVector j v), reduceCoeffs (projectiveCompanionVector j v)]
      from funext fun k => by fin_cases k <;> rfl]
    induction v using OnePoint.rec with
    | infty => simpa [projectiveLineVector, projectiveCompanionVector, reduce_coeffs_basis] using linearIndependent_single_pair (p := p) one_ne_zero
    | coe c =>
      rw [LinearIndependent.pair_iff, reduce_coeffs_projective_line_vector (j := j) (c : OnePoint (ZMod p))]
      intro s t hst
      have h0 := Finsupp.ext_iff.1 hst 0
      have h1 := Finsupp.ext_iff.1 hst 1
      simp [pencilLine, projectiveCompanionVector, reduce_coeffs_basis] at h0 h1
      subst h0
      simpa using h1
  obtain ⟨g, hg⟩ := exists_uniform_realization _ indep Fin.valEmbedding
  have hgZeroEq : basisImage g 0 = projectiveLineVector j v := hg 0
  have g1 : basisImage g 1 = projectiveCompanionVector j v := hg 1
  refine ⟨g, hgZeroEq, g1, ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton,
    hgZeroEq, g1, identity_generator_eq_standard_coordinate]
  induction v using OnePoint.rec with
  | infty => exact congrArg _ (Set.pair_comm _ _)
  | coe s =>
    show Submodule.span _ {basisVector 0 + _ • basisVector 1, basisVector 1} = _
    apply le_antisymm <;>
      rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
      refine ⟨Submodule.mem_span_pair.2 ?_, Submodule.subset_span (by simp)⟩
    · exact ⟨1, _, by rw [one_smul]⟩
    · exact ⟨1, -_, by rw [one_smul, neg_smul, add_neg_cancel_right]⟩
end DenseLattice
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
