import RationalAbc.LocalEstimate.SpectralWords
import RationalAbc.LocalEstimate.WeightRestriction

/-!
# Transforming the totals of a labelled word

Archive P.M61821. A word records vectors and scalar-valued labels. Collect
the vectors with the same label by addition, giving its finitely supported
total. WordMotion already defines this operation, constructs a canonical
word for each total, and proves the normalization argument. Its permutation
hypothesis follows here from regularity of normalized lines.

The key step compares the orbit of χ placed along basis vector a with
the orbit after multiplying χ by a symbol. A background total y may remain
present, provided its coefficient at a vanishes at every label. Nonzero
labels are handled by a torus action. To allow zeros, split the scalar
function into a unit-valued function and the indicator of its support.
Apply the corresponding shear only on that support.
-/

noncomputable section
open RationalAbcReading.Lifts Filter
namespace RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
open MetricCone ValuedSpace BlockSubmodule BlockLaws

variable {p m : ℕ} [Fact p.Prime] {Ω : ValuedSpace.{0} (PrimeFieldClosure p)}
    {κ : ℝ} {ops : FrameOperations Ω} (X : WeightedFrame m Ω κ ops) {ι : Type}

theorem along_neg (χ : SymbolRing (ι → PrimeFieldClosure p)) (w : BlockVector p m) : along (-χ) w = -along χ w := by
  ext1 t
  simp [along]
theorem along_apply (χ : SymbolRing (ι → PrimeFieldClosure p)) (w : BlockVector p m) (t : ι → PrimeFieldClosure p) : along χ w t = χ.coeff t • w := rfl
theorem along_mul (s : ι → PrimeFieldClosure p) (χ : SymbolRing (ι → PrimeFieldClosure p)) (w : BlockVector p m) :
    along (symbolOf s * χ) w = (along χ w).mapDomain (s * ·) := by
  induction χ using MonoidAlgebra.induction_linear with
  | zero => simp [along_zero]
  | add χ χ' h h' => rw [mul_add, along_add, along_add, Finsupp.mapDomain_add, h, h']
  | single t z => simp [along, symbolOf, MonoidAlgebra.single_mul_single]
theorem mem_canonicalWord {x : WordTotal p m ι} {l : BlockVector p m × (ι → PrimeFieldClosure p)} (h : l ∈ canonicalWord x) : l.1 = x l.2 := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 h
  rfl
theorem off_axis_add {a b : ℕ} (hab : a ≠ b) (χ : SymbolRing (ι → PrimeFieldClosure p)) {y : WordTotal p m ι} (hy : ∀ t, y t a = 0)
    (t : ι → PrimeFieldClosure p) : (along χ (basisVector b) + y : WordTotal p m ι) t a = 0 := by
  rw [Finsupp.add_apply, Finsupp.add_apply, hy, along_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne hab,
    _root_.smul_zero, add_zero]
private theorem total_relabel (s : ι → PrimeFieldClosure p) (𝔴 : BlockWord p m ι) :
    total (𝔴.map fun l => (l.1, s * l.2)) = (total 𝔴).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [total]
  | cons l 𝔴 ih => rw [List.map_cons, total_cons, total_cons, ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
private def copyAxis (a b : ℕ) : WordTotal p m ι →+ WordTotal p m ι :=
  Finsupp.mapRange.addMonoidHom
    ((Finsupp.lapply (R := ZMod (p ^ (m + 1))) a).smulRight (basisVector b : BlockVector p m)).toAddMonoidHom
private theorem copyAxis_apply (a b : ℕ) (x : WordTotal p m ι) (t : ι → PrimeFieldClosure p) : copyAxis a b x t = x t a • basisVector b := rfl
private theorem total_insert_copies (a b : ℕ) (s : ι → PrimeFieldClosure p) (𝔴 : BlockWord p m ι) :
    total (𝔴.flatMap fun l => [l, (l.1 a • basisVector b, s * l.2)]) = total 𝔴 + (copyAxis a b (total 𝔴)).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [total]
  | cons l 𝔴 ih =>
    have h : copyAxis a b (Finsupp.single l.2 l.1 : WordTotal p m ι) = Finsupp.single l.2 (l.1 a • basisVector b) :=
      Finsupp.mapRange_single (hf := map_zero _)
    rw [List.flatMap_cons, total_append, ih, total_cons, total_cons, total_cons, map_add, h, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, show total ([] : BlockWord p m ι) = 0 from rfl]
    abel

namespace WeightedFrame
variable (bound : X.NormalizedLines)

-- P.M39982:45–51. The shear and both torus factors fix this filtration.
theorem letter_fixes (a : ℕ) (u : BlockVector p m) (D : ℕ) (t : PrimeFieldClosure p)
    {N : BlockSubmodule p m} (h : Admissible N) (hN : N ≤ frameHyperplane 1 a) :
    X.project.letterAt a u D t • X.assign N = X.assign N := by
  have graded : GradedBy (Finsupp.single a 1) N := by
    simpa only [sup_bot_eq] using WeightProjection.gradedBy_single hN (N' := ⊥) bot_le 1
  have fixed : ∀ v ∈ N, (BlockFrame.shear a u).1 v = v :=
    fun _ hv => shear_fixes_of_zero u (mem_standardHyperplane.1 (hN hv))
  have img : BlockFrame.image (BlockFrame.shear a u) N = N := by
    refine frameImage_eq fun v => ⟨fun hv => ?_, fun hv => by rwa [fixed v hv]⟩
    have eq := (BlockFrame.shear a u).1.injective (fixed _ hv)
    rwa [← eq]
  rw [X.letter_formula]
  split_ifs with ht
  · exact one_smul _ _
  · let T := (X.singlePair a).torus p D (Units.mk0 t ht)
    have fix : unitAction T • X.assign N = X.assign N :=
      unitAction_eq_of_stable fun c => OppositePair.spectralEval_stable (X.cancels_of_graded h graded c) _
    rw [mul_smul, mul_smul, fix, X.action_assign _ h, img, map_inv]
    exact inv_smul_eq_iff.2 fix.symm

-- P.M61821:70–92 are the existing normalization proof in WordMotion.
include bound in
theorem normalize (w : BlockWord p m ι) :
    UniformStepError p (X.project.familyOrbit w) (X.project.familyOrbit (canonicalWord (total w))) := by
  rw [← X.project.orbit_eq, ← X.project.orbit_eq]
  exact X.project.shears.normalize (X.permutationLaw bound) w

include bound in
theorem of_equal_total {𝔴 w' : BlockWord p m ι} (h : total 𝔴 = total w') : UniformStepError p (X.project.familyOrbit 𝔴) (X.project.familyOrbit w') :=
  (X.normalize bound 𝔴).trans (h ▸ (X.normalize bound w').symm)
def canonicalAction (x : WordTotal p m ι) : ℕ → ι → valuePreservingAutos (Ω.Sub Unit) := X.project.familyAction (canonicalWord x)
def canonicalOrbit (x : WordTotal p m ι) : ℕ → ι → Ω.UnitFiltration := X.project.familyOrbit (canonicalWord x)
include bound in
theorem normalize_total (𝔴 : BlockWord p m ι) : UniformStepError p (X.project.familyOrbit 𝔴) (X.canonicalOrbit (total 𝔴)) := X.of_equal_total bound (total_canonical _).symm
theorem canonicalOrbit_zero (D : ℕ) (i : ι) : X.canonicalOrbit (0 : WordTotal p m ι) D i = X.assign (vectorSpan (basisVector 0)) := by
  simp [canonicalOrbit, canonicalWord, empty_orbit]
include bound in
theorem translate_word (𝔴 : BlockWord p m ι) (x : WordTotal p m ι) : UniformStepError p (fun D i => X.project.familyAction 𝔴 D i • X.canonicalOrbit x D i) (X.canonicalOrbit (total 𝔴 + x)) :=
  (UniformStepError.of_eq fun D i => (X.project.familyOrbit_append 𝔴 (canonicalWord x) D i).symm).trans (X.of_equal_total bound (by rw [total_append, total_canonical, total_canonical]))
include bound in
theorem translate (x y : WordTotal p m ι) : UniformStepError p (fun D i => X.canonicalAction x D i • X.canonicalOrbit y D i) (X.canonicalOrbit (x + y)) := by
  simpa only [total_canonical, canonicalAction] using X.translate_word bound (canonicalWord x) y
theorem canonicalAction_fixes (x : WordTotal p m ι) (D : ℕ) (i : ι) {N : BlockSubmodule p m} (h : Admissible N) (hN : N ≤ frameHyperplane 1 0) :
    X.canonicalAction x D i • X.assign N = X.assign N := by
  rw [canonicalAction]
  induction canonicalWord x with
  | nil => exact one_smul _ _
  | cons l 𝔴 ih => rw [familyAction_cons, mul_smul, ih, X.letter_fixes 0 _ D _ h hN]
include bound in
theorem single_one (w : BlockVector p m) : UniformStepError p (X.canonicalOrbit (Finsupp.single (1 : ι → PrimeFieldClosure p) w)) fun _ _ => (X.laws.toBlockLaws.perturbedPair w).up := by
  have h : total [(w, (1 : ι → PrimeFieldClosure p))] = Finsupp.single 1 w := by simp [total]
  refine (h ▸ (X.normalize_total bound [(w, 1)]).symm).trans (UniformStepError.of_eq fun D i => ?_)
  have h1 : Units.mk0 (1 : PrimeFieldClosure p) one_ne_zero = 1 := Units.ext rfl
  rw [familyOrbit_cons, empty_orbit]
  change X.project.letterAt 0 w D 1 • _ = _
  rw [X.letter_formula, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.action_assign _ (line_admissible _), frameImage_span, BlockFrame.shear_apply, Finsupp.single_eq_same, one_smul] <;> rfl
theorem canonicalOrbit_over {𝒩 : Set (BlockSubmodule p m)} {W : BlockSubmodule p m} (hW : ∀ u ∈ W, vectorSpan (basisVector 0 + u.erase 0) ∈ 𝒩) (hH : frameHyperplane 1 0 ∈ 𝒩)
    {x : WordTotal p m ι} (h : ∀ t, x t ∈ W) (D : ℕ) (i : ι) : X.Over 𝒩 (X.canonicalOrbit x D i) := by
  refine X.project.wordOrbit_over hW hH D (w := FrameSystem.atIndex (canonicalWord x) i) fun l hl => ?_
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  exact mem_canonicalWord hl' ▸ h l'.2

variable {a b : ℕ} (ha : a ≠ 0) (χ : SymbolRing (ι → PrimeFieldClosure p)) {y : WordTotal p m ι} (hy : ∀ t, y t a = 0)
include bound ha hy
-- Nonzero labels shift by conjugating the entire word.
theorem torus_along (r : ι → (PrimeFieldClosure p)ˣ) : UniformStepError p (fun D i => unitAction ((X.singlePair a).torus p D (r i)) • X.canonicalOrbit (along χ (basisVector a) + y) D i)
    (X.canonicalOrbit (along (symbolOf (fun i => (r i : PrimeFieldClosure p)) * χ) (basisVector a) + y)) := by
  have c₁ : ∀ D i, RespectsSpectralAction (X.weightPair (Finsupp.single 0 1 + Finsupp.single a 1)) (X.canonicalAction (along χ (basisVector a)) D i) :=
    X.word_respects fun x hx l _ hl => by
      obtain rfl : l = a := by
        by_contra h
        exact hl (by rw [mem_canonicalWord hx, along_apply, Finsupp.smul_apply, Finsupp.single_eq_of_ne h, _root_.smul_zero])
      simp [ha, ha.symm]
  have c₂ : ∀ D i, RespectsSpectralAction (X.singlePair a) (X.canonicalAction y D i) := X.word_respects fun x hx l _ hl => by
    have h : l ≠ a := fun h => hl (by rw [mem_canonicalWord hx, h, hy])
    rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne ha.symm]
  have y₀ : UniformPeriodicBound (X.singlePair 0) p (X.canonicalOrbit y) := X.periodic bound _
  have yAxis : UniformPeriodicBound (X.singlePair a) p (X.canonicalOrbit y) :=
    GaussianGrid.UniformPeriodicBound.smul_of_commuting (UniformPeriodicBound.of_cancels fun _ _ => X.cancels_of_graded (line_admissible (basisVector 0)) (basisLine_graded _ 0)) c₂
  have fix : ∀ D i, unitAction ((X.singlePair a).torus p D (r i)) • X.canonicalOrbit y D i = X.canonicalOrbit y D i := fun D i => by
    rw [canonicalOrbit, familyOrbit_eq, ← mul_smul, ← canonicalAction, ← (c₂ D i).commute_torus, mul_smul, singlePair, torus_fixed_basis]
  have q₀ := (X.periodic bound (canonicalWord (along χ (basisVector a) + y))).of_uniformStepError (X.translate bound _ y).symm
  have qAxis := periodic_add (GaussianGrid.UniformPeriodicBound.smul_of_commuting (periodic_add y₀ yAxis) c₁) (periodic_neg q₀)
  rw [add_neg_cancel_comm] at qAxis
  have s₁ := ((torus_add_error q₀ qAxis r).smul fun D i => unitAction ((X.singlePair 0).torus p D (r i))⁻¹).symm
  have s₂ := (torus_add_error y₀ yAxis r).smul fun D i => unitAction ((X.singlePair 0).torus p D (r i))⁻¹ * X.canonicalAction (along χ (basisVector a)) D i
  have s₃ := X.translate_word bound ((canonicalWord (along χ (basisVector a))).map fun x => (x.1, (fun i => (r i : PrimeFieldClosure p)) * x.2)) y
  rw [total_relabel, total_canonical, ← along_mul] at s₃
  refine ((X.translate bound _ y).symm.smul _).trans (((UniformStepError.of_eq fun D i => ?_).trans s₁).trans
    (((UniformStepError.of_eq fun D i => ?_).trans s₂).trans ((UniformStepError.of_eq fun D i => ?_).trans s₃)))
  · rw [map_mul, mul_smul, map_inv]
    exact (inv_smul_smul _ _).symm
  · rw [mul_smul, ← mul_smul _ (X.canonicalAction _ D i), ← (c₁ D i).commute_torus, mul_smul]
  · rw [map_mul, mul_smul (unitAction _) (unitAction _), ← X.familyAction_scale, mul_smul _ (unitAction _)]
    exact congrArg _ (congrArg _ (fix D i))
-- To include zero labels, insert a shear only at an active index.
theorem letter_along (hb : b ≠ 0) (hab : a ≠ b) (s : ι → PrimeFieldClosure p) :
    UniformStepError p (fun D i => X.project.letterAt a (basisVector b) D (s i) • X.canonicalOrbit (along χ (basisVector a) + y) D i)
      (X.canonicalOrbit (along χ (basisVector a) + (along (symbolOf s * χ) (basisVector b) + y))) := by
  classical
  let r : ι → (PrimeFieldClosure p)ˣ := fun i => if h : s i = 0 then 1 else Units.mk0 _ h
  let ε : ι → PrimeFieldClosure p := fun i => if s i = 0 then 0 else 1
  let g : ι → valuePreservingAutos (Ω.Sub Unit) := fun i => if s i = 0 then 1 else X.actionHom (BlockFrame.shear a (basisVector b))
  have hs : symbolOf ε * symbolOf (fun i => (r i : PrimeFieldClosure p)) = symbolOf s := by
    rw [symbolOf, symbolOf, MonoidAlgebra.single_mul_single, one_mul, symbolOf]
    congr 1
    funext i
    by_cases h : s i = 0 <;> simp [ε, r, h]
  have hγ : ∀ D i, X.project.letterAt a (basisVector b) D (s i) =
      (unitAction ((X.singlePair a).torus p D (r i)))⁻¹ * g i * unitAction ((X.singlePair a).torus p D (r i)) := fun D i => by
    by_cases h : s i = 0 <;> simp [X.letter_formula, r, g, h]
  have hy' := off_axis_add hab (symbolOf s * χ) hy
  set χ' := symbolOf (fun i => (r i : PrimeFieldClosure p)) * χ with hχ'
  have hc : copyAxis a b (along χ' (basisVector a) + y) = along χ' (basisVector b) := by
    ext1 t
    rw [copyAxis_apply, Finsupp.add_apply, Finsupp.add_apply, hy, add_zero, along_apply, along_apply, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_assoc, one_smul]
  have s₁ := (X.torus_along bound ha χ hy r).smul fun _ i => g i
  have s₂ := X.normalize_total bound ((canonicalWord (along χ' (basisVector a) + y)).flatMap fun l => [l, (l.1 a • basisVector b, ε * l.2)])
  rw [total_insert_copies, total_canonical, hc, ← along_mul, hχ', ← mul_assoc, hs, add_assoc, add_comm y] at s₂
  have s₃ := (s₁.trans ((UniformStepError.of_eq fun D i => X.conditional_shear_orbit ha hb hab s _ D i).trans s₂)).trans (X.torus_along bound ha χ hy' r).symm
  refine (UniformStepError.of_eq fun D i => ?_).trans ((s₃.smul fun D i => (unitAction ((X.singlePair a).torus p D (r i)))⁻¹).trans
    (UniformStepError.of_eq fun D i => inv_smul_smul _ _))
  rw [hγ, mul_smul, mul_smul]
-- Apply the forward estimate to a background with the new term already subtracted.
theorem inverse_letter_along (hb : b ≠ 0) (hab : a ≠ b) (s : ι → PrimeFieldClosure p) :
    UniformStepError p (fun D i => (X.project.letterAt a (basisVector b) D (s i))⁻¹ • X.canonicalOrbit (along χ (basisVector a) + y) D i)
      (X.canonicalOrbit (along χ (basisVector a) + (along (-(symbolOf s * χ)) (basisVector b) + y))) := by
  have hy' := off_axis_add hab (-(symbolOf s * χ)) hy
  have h := X.letter_along bound ha χ hy' hb hab s
  have cancel : along (symbolOf s * χ) (basisVector b) +
      (along (-(symbolOf s * χ)) (basisVector b) + y) = y := by
    rw [along_neg]
    exact add_neg_cancel_left (along (symbolOf s * χ) (basisVector b) : WordTotal p m ι) y
  rw [cancel] at h
  exact (h.smul fun D i => (X.project.letterAt a (basisVector b) D (s i))⁻¹).symm.trans (UniformStepError.of_eq fun D i => inv_smul_smul _ _)
end WeightedFrame

end RationalAbcReading.LocalGeometry.LinearSystems.Coordinates.GaussianGrid
end
