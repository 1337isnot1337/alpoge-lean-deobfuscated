/- Reading edition
Proves surjectivity of coefficient reduction, constructs finitary basis changes with
prescribed columns and lifts projective points with companions spanning the first two
coordinates.
-/

module

public import P.PrimeCoordinates.E.ElementaryLiftFunctional

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ}

namespace SignedCoordinate

theorem two_le_prime_pow_succ : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero j) p)

theorem slot_compression_zero_nat_cast2 (n : ℕ) (hn : n < p) : slotCompression p 0 ((n : ℕ) : ZMod (p ^ (j + 1))) = n := by
  have : n < p ^ (j + 1) := hn.trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [slotCompression, ZMod.val_cast_of_lt this, pow_zero, Nat.div_one]

theorem digit_zero_cast_val (c : ZMod p) : slotCompression p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  rw [slot_compression_zero_nat_cast2 _ (ZMod.val_lt c), ZMod.natCast_zmod_val]

theorem reduce_coeffs_basis (l : ℕ) : reduceCoeffs (basisVector l : LevelVector p j) = Finsupp.single l 1 := by
  have one : slotCompression p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
    simpa using slot_compression_zero_nat_cast2 (j := j) 1 (Fact.out : p.Prime).one_lt
  rw [reduceCoeffs, Finsupp.mapRange_single, one]

theorem reduce_coeffs_add (a b : LevelVector p j) : reduceCoeffs (a + b) = reduceCoeffs a + reduceCoeffs b :=
  Finsupp.ext fun l => digit_zero_add (a l) (b l)

theorem reduce_coeffs_smul (c : ZMod (p ^ (j + 1))) (a : LevelVector p j) : reduceCoeffs (c • a) = slotCompression p 0 c • reduceCoeffs a :=
  Finsupp.ext fun l => digit_zero_mul c (a l)

theorem reduce_coeffs_surjective2 (d : CoordSpace p) : ∃ a : LevelVector p j, reduceCoeffs a = d :=
  ⟨d.mapRange (fun c => ((c.val : ℕ) : ZMod (p ^ (j + 1)))) (by simp), Finsupp.ext fun l => digit_zero_cast_val (d l)⟩

theorem exists_finitary_gl_reduce_coeffs (g : LinearGroup p j) : ∃ c : finitaryGL p, ∀ a, c.1 (reduceCoeffs a) = reduceCoeffs (g.1 a) :=
  let ⟨b, _, hb, _⟩ := exists_surjective_group_reduction (p := p) (n := j)
  ⟨⟨(b g).1, (b g).2⟩, hb g⟩

omit [Fact p.Prime] in
theorem basis_image_one (l : ℕ) : survives (1 : LinearGroup p j) l = basisVector l := rfl

theorem reduce_basis_image_ne_zero (g : LinearGroup p j) (i : ℕ) : reduceCoeffs (survives g i) ≠ 0 := by
  obtain ⟨c, hc⟩ := exists_finitary_gl_reduce_coeffs g
  rw [← hc, reduce_coeffs_basis]
  simp

theorem linear_independent_basis_pair {i i' : ℕ} (h : i ≠ i') :
    LinearIndependent (ZMod p) ![(Finsupp.single i 1 : CoordSpace p), Finsupp.single i' 1] := by
  rw [LinearIndependent.pair_iff]
  intro s t e
  have e₁ := DFunLike.congr_fun e i
  have e₂ := DFunLike.congr_fun e i'
  simp [h, h.symm] at e₁ e₂
  exact ⟨e₁, e₂⟩

theorem exists_basis_image_fixing_prefix {i : ℕ} {a : LevelVector p j} (ha : ¬ supportBelow p i (reduceCoeffs a)) :
    ∃ g : LinearGroup p j, survives g i = a ∧ ∀ l < i, survives g l = basisVector l := by
  have ind : LinearIndependent (ZMod p) fun l : Fin (i + 1) =>
      reduceCoeffs ((Fin.snoc (fun l : Fin i => basisVector l) a : Fin (i + 1) → LevelVector p j) l) := by
    have e := Fin.comp_snoc (reduceCoeffs : LevelVector p j → CoordSpace p) (fun l : Fin i => basisVector l) a
    rw [← Function.comp_def reduceCoeffs, e, linearIndependent_finSnoc]
    simp only [Function.comp_def, reduce_coeffs_basis]
    refine ⟨(Finsupp.basisSingleOne (R := ZMod p)).linearIndependent.comp Fin.val Fin.val_injective, fun h => ha ?_⟩
    have le : Submodule.span (ZMod p) (Set.range fun l : Fin i => (Finsupp.single l 1 : CoordSpace p)) ≤ firstCoordsSubmodule p i := by
      rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      exact Finsupp.single_mem_supported _ _ (by simp)
    exact Finset.coe_subset.1 (le h)
  obtain ⟨g, hg⟩ := exists_partition_chain_coordinates _ ind Fin.valEmbedding
  exact ⟨g, by simpa using hg (Fin.last i), fun l hl =>
    (hg (Fin.castSucc ⟨l, hl⟩)).trans (by rw [Fin.snoc_castSucc])⟩

theorem support_in_zero_iff_eq_zero {d : CoordSpace p} : supportBelow p 0 d ↔ d = 0 := by simp [supportBelow]

theorem ne_zero_of_not_supported_in_prefix {i : ℕ} {d : CoordSpace p} (h : ¬ supportBelow p i d) : d ≠ 0 := by
  rintro rfl
  exact h (by simp [supportBelow])

theorem exists_first_basis_image {a : LevelVector p j} (ha : reduceCoeffs a ≠ 0) : ∃ g : LinearGroup p j, survives g 0 = a :=
  (exists_basis_image_fixing_prefix (i := 0) (by rwa [support_in_zero_iff_eq_zero])).imp fun _ h => h.1

theorem eventually_support_subset_range {R : Type} [Zero R] (a : ℕ →₀ R) : ∀ᶠ n in atTop, a.support ⊆ Finset.range n :=
  (eventually_gt_atTop (a.support.sup id)).mono fun _ hn _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt hn)

theorem span_le_prefix_of_support_subset {d : CoordSpace p} {n : ℕ} (h : d.support ⊆ Finset.range n) : Submodule.span (ZMod p) {d} ≤ firstCoordsSubmodule p n := by
  rw [Submodule.span_singleton_le_iff_mem]
  exact Finset.coe_subset.2 h

theorem eventually_span_le_prefix (d : CoordSpace p) : ∀ᶠ n in atTop, Submodule.span (ZMod p) {d} ≤ firstCoordsSubmodule p n :=
  (eventually_support_subset_range d).mono fun _ => span_le_prefix_of_support_subset

theorem exists_homogeneous_chart_numerator {d : CoordSpace p} (hd : d ≠ 0) : ∃ φ : CoordDual p, IsAdmissibleForm p φ ∧ φ d ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hd
  refine ⟨Finsupp.lapply i, ⟨fun e => hi ?_, (eventually_gt_atTop i).mono fun n hn => ?_⟩, hi⟩
  · exact DFunLike.congr_fun e d
  · simp [e, hn.ne']

theorem coordinate_form_admissible (i : ℕ) : IsAdmissibleForm p (Finsupp.lapply i) := by
  refine ⟨fun e => ?_, (eventually_gt_atTop i).mono fun n hn => by simp [e, hn.ne']⟩
  simpa using DFunLike.congr_fun e (Finsupp.single i 1)

theorem IsAdmissibleForm.eventually_vanishes_on_tail {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) :
    ∀ᶠ d in atTop, ∀ i, d ≤ i → φ (Finsupp.single i 1) = 0 :=
  let ⟨n, hn⟩ := eventually_atTop.1 hφ.2
  (eventually_ge_atTop n).mono fun _ hd i hi => hn i (hd.trans hi)

theorem dual_fixed_by_reduced_action {g : LinearGroup p j} {i : ℕ} (hg : finitaryLinearGroup.Support2 g i) {c : finitaryGL p} (hc : ∀ a, c.1 (reduceCoeffs a) = reduceCoeffs (g.1 a))
    {φ : CoordDual p} (hφ : vanishesBelow p i φ) : φ ∘ₗ c.1.symm.toLinearMap = φ := by
  have hPhiVanish : ∀ d : CoordSpace p, d.support ⊆ Finset.range i → φ d = 0 := fun d hd => by
    rw [← d.sum_single, map_finsuppSum]
    refine Finset.sum_eq_zero fun l hl => ?_
    beta_reduce
    rw [← Finsupp.smul_single_one, φ.map_smul, hφ l (Finset.mem_range.1 (hd hl)), smul_eq_mul, mul_zero]
  have e : φ ∘ₗ c.1.toLinearMap = φ := by
    refine Finsupp.lhom_ext' fun l => LinearMap.ext_ring ?_
    change φ (c.1 (Finsupp.single l 1)) = φ (Finsupp.single l 1)
    rw [← reduce_coeffs_basis (j := j), hc]
    rcases lt_or_ge l i with hl | hl
    · rw [hPhiVanish (reduceCoeffs (survives g l)) (Finsupp.support_mapRange.trans (hg.2 l hl)), reduce_coeffs_basis, hφ l hl]
    · rw [hg.1 l hl]
  refine LinearMap.ext fun d => ?_
  simpa using (DFunLike.congr_fun e (c.1.symm d)).symm

def projectiveLift (j : ℕ) : OnePoint (ZMod p) → LevelVector p j
  | OnePoint.infty => basisVector 1
  | (s : ZMod p) => basisVector 0 + ((s.val : ℕ) : ZMod (p ^ (j + 1))) • basisVector 1
def projectiveCompanionLift (j : ℕ) : OnePoint (ZMod p) → LevelVector p j
  | OnePoint.infty => basisVector 0
  | (_ : ZMod p) => basisVector 1

omit [Fact p.Prime] in
theorem even_linear_form_projective_lift (v : OnePoint (ZMod p)) : evenLinearForm (projectiveLift j v) = projectiveForm (evenLinearForm (basisVector 0)) (evenLinearForm (basisVector 1)) v := by
  cases v with
  | infty => rfl
  | coe s => exact (linear_form_add evenEmbedding _ _).trans (by rw [linear_form_smul]; rfl)

omit [Fact p.Prime] in
theorem even_linear_form_companion_lift (v : OnePoint (ZMod p)) : evenLinearForm (projectiveCompanionLift j v) = projectiveCompanion (evenLinearForm (basisVector 0)) (evenLinearForm (basisVector 1)) v := by
  cases v <;> rfl

theorem reduce_coeffs_projective_lift (v : OnePoint (ZMod p)) :
    reduceCoeffs (projectiveLift j v) = pencilLine p (Finsupp.single 0 1) (Finsupp.single 1 1) v := by
  cases v with
  | infty => exact reduce_coeffs_basis 1
  | coe s => exact (reduce_coeffs_add _ _).trans (by rw [reduce_coeffs_smul, digit_zero_cast_val, reduce_coeffs_basis, reduce_coeffs_basis]; rfl)

omit [Fact p.Prime] in
theorem projective_lifts_support_subset (v : OnePoint (ZMod p)) :
    (projectiveLift j v).support ⊆ Finset.range 2 ∧ (projectiveCompanionLift j v).support ⊆ Finset.range 2 := by
  have s : ∀ l < 2, (basisVector l : LevelVector p j).support ⊆ Finset.range 2 := fun l hl =>
    Finsupp.support_single_subset.trans (by simpa using hl)
  cases v with
  | infty => exact ⟨s 1 one_lt_two, s 0 two_pos⟩
  | coe c =>
    exact ⟨Finsupp.support_add.trans (Finset.union_subset (s 0 two_pos) (Finsupp.support_smul.trans (s 1 one_lt_two))),
      s 1 one_lt_two⟩

theorem exists_basis_change_projective_lifts (v : OnePoint (ZMod p)) : ∃ g : LinearGroup p j, survives g 0 = projectiveLift j v ∧ survives g 1 = projectiveCompanionLift j v ∧
    Submodule.span (ZMod (p ^ (j + 1))) (survives g '' (({0, 1} : Finset ℕ) : Set ℕ)) =
      Submodule.span (ZMod (p ^ (j + 1))) (survives (1 : LinearGroup p j) '' (({0, 1} : Finset ℕ) : Set ℕ)) := by
  have ind : LinearIndependent (ZMod p) fun l : Fin 2 => reduceCoeffs ((![projectiveLift j v, projectiveCompanionLift j v] : Fin 2 → LevelVector p j) l) := by
    have e : (fun l : Fin 2 => reduceCoeffs ((![projectiveLift j v, projectiveCompanionLift j v] : Fin 2 → LevelVector p j) l)) =
        ![reduceCoeffs (projectiveLift j v), reduceCoeffs (projectiveCompanionLift j v)] := by
      ext1 l; fin_cases l <;> rfl
    rw [e, reduce_coeffs_projective_lift]
    cases v with
    | infty => simpa [pencilLine, projectiveCompanionLift, reduce_coeffs_basis] using linear_independent_basis_pair (p := p) (one_ne_zero (α := ℕ))
    | coe s =>
      rw [LinearIndependent.pair_iff]
      intro a b e
      have e₁ := DFunLike.congr_fun e 0
      have e₂ := DFunLike.congr_fun e 1
      simp [pencilLine, projectiveCompanionLift, reduce_coeffs_basis] at e₁ e₂
      exact ⟨e₁, by simpa [e₁] using e₂⟩
  obtain ⟨g, hg⟩ := exists_partition_chain_coordinates _ ind Fin.valEmbedding
  have h₀ : survives g 0 = projectiveLift j v := hg 0
  have h₁ : survives g 1 = projectiveCompanionLift j v := hg 1
  refine ⟨g, h₀, h₁, ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_pair, h₀, h₁, basis_image_one]
  cases v with
  | infty => rw [Set.pair_comm]; rfl
  | coe s =>
    refine Submodule.ext fun x => ?_
    simp only [Submodule.mem_span_pair, projectiveLift, projectiveCompanionLift]
    constructor <;> rintro ⟨a, b, rfl⟩
    · exact ⟨a, a * s.val + b, by module⟩
    · exact ⟨a, b - a * s.val, by module⟩

end SignedCoordinate

end AuxiliaryTheory.PrimeCoordinates
