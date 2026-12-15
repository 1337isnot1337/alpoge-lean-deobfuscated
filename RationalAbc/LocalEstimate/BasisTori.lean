import RationalAbc.LocalEstimate.WordPermutation
import RationalAbc.LocalEstimate.WeightPairs

/-!
# A product of commuting tori for distinct basis letters

Archive P.M68072. Replace the orbit of a word in distinct nonzero basis
coordinates by a product of commuting tori acting on one assigned line.
If a scalar label vanishes we omit both its factor and its vector.
The active vector has finite range even when the parameter i runs over
an infinite type.

The single input `NormalizedLines` is P.M28054:103. With it, the new and
old lines have periodic bounds at coordinate 0, and the new line also at
the inserted coordinate a. Before insertion that coordinate is absent,
so the corresponding torus fixes the old filtration. The two estimates
for the sum of the weights compare the conjugated shear with insertion
of the a-th torus. The resulting error is uniform in i.
-/

noncomputable section
open RationalAbcReading.Lifts Filter
open MetricCone
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open BlockSubmodule ValuedSpace

variable {p m : ℕ} [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)}
  {κ : ℝ} {ops : FrameOperations Ω} (X : WeightedFrame m Ω κ ops) {ι : Type}

namespace WeightedFrame

-- P.M24690:119,173
def RegularAt (k : ℕ →₀ ℤ) (B : BlockSubmodule p m) : Prop :=
  UniformPeriodicBound (X.weightPair k) p fun _ (_ : Unit) => X.assign B

theorem RegularAt.constant_family {X : WeightedFrame m Ω κ ops} {k : ℕ →₀ ℤ}
    {B : BlockSubmodule p m} (h : X.RegularAt k B) (ι : Type) :
    UniformPeriodicBound (X.weightPair k) p fun _ (_ : ι) => X.assign B :=
  h.comp fun _ _ => ()

/-- The remaining single-line estimate from P.M28054:103. -/
def NormalizedLines : Prop :=
  ∀ {a : ℕ} {v : BlockVector p m}, v a = 1 → X.RegularAt (Finsupp.single a 1) (vectorSpan v)

theorem singlePair_eq_project (a : ℕ) : X.singlePair a = X.project.coordinatePair a :=
  OppositePair.ext (X.singlePair_up a) (X.singlePair_down a)

end WeightedFrame

namespace BasisTori

variable (bound : X.NormalizedLines)

omit [Fact p.Prime] in
theorem mem_weightSpace {k : ℕ →₀ ℤ} {c : ℤ} {v : BlockVector p m} : v ∈ weightSpace p m k c ↔ ∀ l, k l ≠ c → v l = 0 :=
  Finsupp.mem_supported' _ _

omit [Fact p.Prime] in
theorem shearMap_mem {k : ℕ →₀ ℤ} {a : ℕ} {u : BlockVector p m} (hu : ∀ l, k l ≠ k a → u l = 0) {c : ℤ} {v : BlockVector p m}
    (hv : v ∈ weightSpace p m k c) : BlockFrame.shearMap a u v ∈ weightSpace p m k c := by
  rw [mem_weightSpace] at hv ⊢
  intro l hl
  rw [BlockFrame.shearMap_apply, Finsupp.add_apply, Finsupp.smul_apply, hv l hl, zero_add]
  by_cases ha : k a = c
  · rw [Finsupp.erase_apply, hu l (ha ▸ hl), ite_self, _root_.smul_zero]
  · rw [hv a ha, _root_.zero_smul]

omit [Fact p.Prime] in
theorem shear_carriesWeights {k : ℕ →₀ ℤ} {a : ℕ} {u : BlockVector p m} (hu : ∀ l, k l ≠ k a → u l = 0) : CarriesWeights (BlockFrame.shear a u) k k := by
  intro c
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun v hv => shearMap_mem hu hv) fun v hv => ?_
  refine ⟨BlockFrame.shearMap a (-u) v, shearMap_mem (fun l hl => by rw [Finsupp.neg_apply, hu l hl, neg_zero]) hv, ?_⟩
  have := BlockFrame.shearMap_inverse a (-u) v
  rwa [neg_neg] at this

omit [Fact p.Prime] in
theorem admissible_span (v : BlockVector p m) : Admissible (vectorSpan v) := Or.inl (Submodule.fg_span_singleton v)

omit [Fact p.Prime] in
theorem image_span (g : BlockFrame p m) (v : BlockVector p m) : BlockFrame.image g (vectorSpan v) = vectorSpan (g.1 v) := by
  rw [BlockFrame.image, Submodule.map_span, Set.image_singleton] <;> rfl

omit [Fact p.Prime] in
theorem gradedBy_of_coordinate_zero {a : ℕ} {v : BlockVector p m} (hv : v a = 0) : GradedBy (Finsupp.single a 1) (vectorSpan v) := by
  have h : vectorSpan v ≤ weightSpace p m (Finsupp.single a 1) 0 := by
    rw [Submodule.span_singleton_le_iff_mem, mem_weightSpace]
    intro l hl
    rwa [show l = a from by_contra fun e => hl (Finsupp.single_eq_of_ne e)]
  exact le_antisymm (le_iSup_of_le 0 (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem split_error {L : Type*} [CompleteValuedLattice L] {q : ℕ} {x y : ℕ → ι → LatticeFiltration L} (P : ι → Prop)
    (h : UniformStepError q (fun D (i : {i // P i}) => x D i) fun D i => y D i)
    (h' : UniformStepError q (fun D (i : {i // ¬ P i}) => x D i) fun D i => y D i) : UniformStepError q x y := by
  refine UniformStepError.of_finite_partition P fun j => ?_
  by_cases hj : j
  · exact h.comp fun _ (i : {i // P i = j}) => ⟨i.1, i.2.mpr hj⟩
  · exact h'.comp fun _ (i : {i // P i = j}) => ⟨i.1, fun hi => hj (i.2.mp hi)⟩

theorem conjugate_error {L : Type*} [CompleteValuedLattice L] {q : ℕ} {x x' : ℕ → ι → LatticeFiltration L} {T S U : ℕ → ι → valuePreservingAutos L} {E : valuePreservingAutos L}
    (A : UniformStepError q (fun D i => U D i • x D i) fun D i => (T D i * S D i) • x D i)
    (B : UniformStepError q (fun D i => U D i • x' D i) fun D i => (T D i * S D i) • x' D i)
    (hS : ∀ D i, S D i • x D i = x D i) (hE : ∀ D i, E • x D i = x' D i) (hU : ∀ D i, Commute E (U D i)) :
    UniformStepError q (fun D i => ((T D i)⁻¹ * E * T D i) • x D i) fun D i => S D i • x' D i := by
  refine (UniformStepError.of_eq fun D i => ?_).trans ((A.symm.smul fun D i => (T D i)⁻¹ * E).trans
    ((UniformStepError.of_eq fun D i => ?_).trans ((B.smul fun D i => (T D i)⁻¹).trans (UniformStepError.of_eq fun D i => ?_))))
  · rw [mul_smul (T D i), hS, mul_smul _ (T D i)]
  · rw [mul_smul, ← mul_smul E, (hU D i).eq, mul_smul, hE]
  · rw [mul_smul, inv_smul_smul]

include bound in
theorem periodic_of_finite_range {a : ℕ} {v : ι → BlockVector p m} (fin : (Set.range v).Finite) (h : ∀ i, v i a = 1) :
    UniformPeriodicBound (X.singlePair a) p fun _ i => X.assign (vectorSpan (v i)) := by
  have := fin.to_subtype
  refine UniformPeriodicBound.of_finite_partition (fun i => (⟨v i, i, rfl⟩ : Set.range v)) ?_
  rintro ⟨_, i₀, rfl⟩
  have e : (fun (_ : ℕ) (i : {i // (⟨v i, i, rfl⟩ : Set.range v) = ⟨v i₀, i₀, rfl⟩}) => X.assign (vectorSpan (v i))) =
      fun _ _ => X.assign (vectorSpan (v i₀)) := by
    funext _ i
    rw [show v i = v i₀ from congrArg Subtype.val i.2]
  rw [e]
  exact (bound (h i₀)).constant_family _

theorem torus_fixes {N : OppositePair Ω} {y : Ω.UnitFiltration} (h : N.CancelsOnSteps y) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) : unitAction (N.torus p D t) • y = y :=
  unitAction_eq_of_stable fun a => OppositePair.spectralEval_stable (h a) _

theorem commute_of_carriesWeights {g : BlockFrame p m} {k : ℕ →₀ ℤ} (h : CarriesWeights g k k) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    Commute (X.actionHom g) (unitAction ((X.weightPair k).torus p D t)) := by
  rw [commute_iff_eq, X.action_torus, X.transport_weightPair h]

include bound in
/-- A new coordinate carries the nonzero scalar as a torus parameter. -/
theorem insert_nonzero {a : ℕ} (ha : a ≠ 0) (t : ι → (PrimeFieldClosure p)ˣ) {s : ℕ → ι → (SpectralOperator Ω)ˣ} {v : ι → BlockVector p m}
    (fin : (Set.range v).Finite) (v0 : ∀ i, v i 0 = 0) (va : ∀ i, v i a = 0)
    (s0 : ∀ D i, (X.singlePair 0).CommutesWith (s D i).1) (sa : ∀ D i, (X.singlePair a).CommutesWith (s D i).1)
    (shear_commutes : ∀ D i, Commute (X.actionHom (BlockFrame.shear 0 (basisVector a))) (unitAction (s D i))) :
    UniformStepError p (fun D i => (unitAction ((X.singlePair 0).torus p D (t i))⁻¹ * X.actionHom (BlockFrame.shear 0 (basisVector a)) * unitAction ((X.singlePair 0).torus p D (t i))) •
            unitAction (s D i) • X.assign (vectorSpan (basisVector 0 + v i)))
      fun D i => unitAction ((X.singlePair a).torus p D (t i) * s D i) • X.assign (vectorSpan (basisVector 0 + (basisVector a + v i))) := by
  have hSource : UniformPeriodicBound (X.singlePair 0) p fun D i => unitAction (s D i) • X.assign (vectorSpan (basisVector 0 + v i)) :=
    (periodic_of_finite_range X bound (v := fun i => basisVector 0 + v i)
      ((fin.image (basisVector 0 + ·)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩)) fun i => by simp [basisVector, v0]).unitAction s0
  have hFixed : ∀ D i, (X.singlePair a).CancelsOnSteps (unitAction (s D i) • X.assign (vectorSpan (basisVector 0 + v i))) := fun D i =>
    (sa D i).cancelsOnSteps_unitAction (X.cancels_of_graded (admissible_span _) (gradedBy_of_coordinate_zero (by simp [basisVector, va, ha, ha.symm])))
  have hFinite : (Set.range fun i => basisVector 0 + (basisVector a + v i)).Finite :=
    (fin.image fun w => basisVector 0 + (basisVector a + w)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩)
  have hZero := (periodic_of_finite_range X bound (a := 0) hFinite fun i => by simp [basisVector, v0, ha, ha.symm]).unitAction s0
  have hTarget := (periodic_of_finite_range X bound (a := a) hFinite fun i => by simp [basisVector, va, ha, ha.symm]).unitAction sa
  have hE : ∀ D i, X.actionHom (BlockFrame.shear 0 (basisVector a)) • unitAction (s D i) • X.assign (vectorSpan (basisVector 0 + v i)) =
      unitAction (s D i) • X.assign (vectorSpan (basisVector 0 + (basisVector a + v i))) := fun D i => by
    rw [← mul_smul, (shear_commutes D i).eq, mul_smul, X.action_assign _ (admissible_span _), image_span, BlockFrame.shear_apply, show basisVector a = (Finsupp.single a 1 : BlockVector p m) from rfl]
    congr 3
    rw [Finsupp.erase_single_ne ha.symm]
    simp [basisVector, v0, add_assoc, add_comm (v i)]
  have hT : ∀ D r, Commute (X.actionHom (BlockFrame.shear 0 (basisVector a)))
      (unitAction ((X.weightPair (Finsupp.single 0 1 + Finsupp.single a 1)).torus p D r)) := by
    refine commute_of_carriesWeights X (shear_carriesWeights fun l hl => Finsupp.single_eq_of_ne ?_)
    rintro rfl
    simp [ha] at hl
  -- Compare the same combined weight before and after the shear.
  have A := WeightedFrame.torus_add_error hSource (UniformPeriodicBound.of_cancels hFixed) t
  have B := WeightedFrame.torus_add_error hZero hTarget t
  simp only [map_mul, map_inv] at A B ⊢
  exact (conjugate_error A B (fun D i => torus_fixes (hFixed D i) D (t i)) hE fun D i => hT D (t i)).trans
    (UniformStepError.of_eq fun D i => (mul_smul _ _ _).symm)

section Right
open Classical in
def torusProduct (𝔞 : List (ℕ × (ι → PrimeFieldClosure p))) (D : ℕ) (i : ι) : (SpectralOperator Ω)ˣ :=
  (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.singlePair l.1).torus p D (Units.mk0 _ h)).prod
open Classical in
def activeVector (m : ℕ) (𝔞 : List (ℕ × (ι → PrimeFieldClosure p))) (i : ι) : BlockVector p m := (𝔞.map fun l => if l.2 i = 0 then 0 else basisVector l.1).sum
def comparisonOrbit (𝔞 : List (ℕ × (ι → PrimeFieldClosure p))) (D : ℕ) (i : ι) : Ω.UnitFiltration := unitAction (torusProduct X 𝔞 D i) • X.assign (vectorSpan (basisVector 0 + activeVector m 𝔞 i))

variable {𝔞 other : List (ℕ × (ι → PrimeFieldClosure p))} {l : ℕ × (ι → PrimeFieldClosure p)} {i : ι}
theorem torusProduct_skip (h : l.2 i = 0) (D : ℕ) : torusProduct X (l :: 𝔞) D i = torusProduct X 𝔞 D i := by simp [torusProduct, h]
theorem torusProduct_cons (h : l.2 i ≠ 0) (D : ℕ) :
    torusProduct X (l :: 𝔞) D i = (X.singlePair l.1).torus p D (Units.mk0 _ h) * torusProduct X 𝔞 D i := by simp [torusProduct, h]
theorem activeVector_skip (h : l.2 i = 0) : activeVector m (l :: 𝔞) i = activeVector m 𝔞 i := by simp [activeVector, h]
theorem activeVector_cons (h : l.2 i ≠ 0) : activeVector m (l :: 𝔞) i = basisVector l.1 + activeVector m 𝔞 i := by simp [activeVector, h]

theorem finite_range_activeVector (𝔞 : List (ℕ × (ι → PrimeFieldClosure p))) : (Set.range (activeVector m 𝔞)).Finite := by
  induction 𝔞 with
  | nil => exact (Set.finite_singleton 0).subset (by rintro _ ⟨i, rfl⟩; rfl)
  | cons l 𝔞 ih =>
    refine (ih.union (ih.image (basisVector l.1 + ·))).subset ?_
    rintro _ ⟨i, rfl⟩
    by_cases h : l.2 i = 0
    · exact Or.inl ⟨i, (activeVector_skip h).symm⟩
    · exact Or.inr ⟨_, ⟨i, rfl⟩, (activeVector_cons h).symm⟩

theorem activeVector_eq_zero {a : ℕ} (h : ∀ l ∈ 𝔞, l.1 ≠ a) (i : ι) : activeVector m 𝔞 i a = 0 := by
  induction 𝔞 with
  | nil => rfl
  | cons l 𝔞 ih =>
    have ih := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    by_cases hl : l.2 i = 0
    · rwa [activeVector_skip hl]
    · rw [activeVector_cons hl, Finsupp.add_apply, ih, Finsupp.single_eq_of_ne (h l List.mem_cons_self).symm, add_zero]

theorem torusProduct_induction {P : (SpectralOperator Ω)ˣ → Prop} (one : P 1) (mul : ∀ u u', P u → P u' → P (u * u')) {D : ℕ}
    (tor : ∀ l ∈ 𝔞, ∀ t, P ((X.singlePair l.1).torus p D t)) (i : ι) : P (torusProduct X 𝔞 D i) := by
  refine List.prod_induction P mul one fun u hu => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
  split_ifs
  exacts [one, tor l hl _]

theorem commutesWith_torusProduct (a D : ℕ) (i : ι) : (X.singlePair a).CommutesWith (torusProduct X 𝔞 D i).1 :=
  torusProduct_induction X (P := fun u => (X.singlePair a).CommutesWith u.1) (fun _ => Commute.one_right _) (fun _ _ => OppositePair.CommutesWith.mul)
    (fun _ _ _ => X.commutesWith_weightPair _ _ _) i

theorem commute_torusProduct {a : ℕ} (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) (ha : ∀ l ∈ 𝔞, l.1 ≠ a) (D : ℕ) (i : ι) :
    Commute (X.actionHom (BlockFrame.shear 0 (basisVector a))) (unitAction (torusProduct X 𝔞 D i)) := by
  refine torusProduct_induction X (P := fun u => Commute (X.actionHom (BlockFrame.shear 0 (basisVector a))) (unitAction u)) (by simp)
    (fun u u' h h' => by rw [map_mul]; exact h.mul_right h') (fun l hl t => ?_) i
  refine commute_of_carriesWeights X (shear_carriesWeights fun b hb => Finsupp.single_eq_of_ne ?_) D t
  rintro rfl
  exact hb (by rw [Finsupp.single_eq_of_ne (ha l hl).symm, Finsupp.single_eq_of_ne (h0 l hl).symm])

include bound in
theorem comparisonOrbit_periodic (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) : UniformPeriodicBound (X.singlePair 0) p (comparisonOrbit X 𝔞) :=
  (periodic_of_finite_range X bound (v := fun i => basisVector 0 + activeVector m 𝔞 i)
    (((finite_range_activeVector 𝔞).image (basisVector 0 + ·)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩))
    fun i => by simp [basisVector, activeVector_eq_zero h0]).unitAction fun D i => commutesWith_torusProduct X 0 D i

theorem comparisonOrbit_perm (h : 𝔞.Perm other) (D : ℕ) (i : ι) : comparisonOrbit X 𝔞 D i = comparisonOrbit X other D i := by
  have hv : activeVector m 𝔞 i = activeVector m other i := (h.map _).sum_eq
  have ht : torusProduct X 𝔞 D i = torusProduct X other D i := by
    refine (h.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun l l' => ?_))
    split_ifs
    · exact Commute.one_left _
    · exact Commute.one_left _
    · exact Commute.one_right _
    · exact Commute.units_val_iff.1 (X.commutesWith_weightPair _ _ _ _)
  rw [comparisonOrbit, comparisonOrbit, hv, ht]

include bound in
theorem insert_letter (h0 : ∀ l' ∈ l :: 𝔞, l'.1 ≠ 0) (ha : ∀ l' ∈ 𝔞, l'.1 ≠ l.1) :
    UniformStepError p (fun D i => X.project.letterAt 0 (basisVector l.1) D (l.2 i) • comparisonOrbit X 𝔞 D i) (comparisonOrbit X (l :: 𝔞)) := by
  have tail_nonzero : ∀ l' ∈ 𝔞, l'.1 ≠ 0 := fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')
  refine split_error (fun i => l.2 i = 0) (UniformStepError.of_eq fun D i => ?_) ?_
  · rw [comparisonOrbit, comparisonOrbit, torusProduct_skip X i.2, activeVector_skip i.2, i.2, FrameSystem.letterAt_zero, one_smul]
  · have S := insert_nonzero X bound (ι := {i // ¬ l.2 i = 0}) (h0 l List.mem_cons_self) (fun i => Units.mk0 _ i.2)
      (s := fun D i => torusProduct X 𝔞 D i) (v := fun i => activeVector m 𝔞 i)
      ((finite_range_activeVector 𝔞).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)) (fun i => activeVector_eq_zero tail_nonzero _)
      (fun i => activeVector_eq_zero ha _) (fun D i => commutesWith_torusProduct X _ D _) (fun D i => commutesWith_torusProduct X _ D _)
      fun D i => commute_torusProduct X tail_nonzero ha D _
    refine (UniformStepError.of_eq fun D i => ?_).trans (S.trans (UniformStepError.of_eq fun D i => ?_))
    · rw [FrameSystem.letterAt, dite_eq_right i.2, comparisonOrbit, ← X.singlePair_eq_project] <;> rfl
    · rw [comparisonOrbit, torusProduct_cons X i.2, activeVector_cons i.2]
end Right

end BasisTori
end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
end
