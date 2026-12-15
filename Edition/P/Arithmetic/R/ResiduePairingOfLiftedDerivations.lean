/- Reading edition
Studies a residue pairing between lifted derivations and quadratic differentials, proving
monotonicity of pole conditions, a residue sum formula, bilinearity, vanishing on
multiples of the differential, and independence of the chosen lift.
-/

import P.Arithmetic.F.FunctionFieldTraceProgramStatements
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Conjugation

open scoped Classical

namespace Scheme4

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (X : Frame k F)

theorem polesBound_mono (hP : existsUniformizer) {a : Derivation ℤ F F} {D D' : Finset (Place5 k F)} {N N' : ℕ}
    (h : DerivationLocalBound a D (fun P => P.uniformizer5) N) (hD : D ⊆ D') (hN : N ≤ N') (h1 : 1 ≤ N') :
    DerivationLocalBound a D' (fun P => P.uniformizer5) N' := by
  refine ⟨fun P _ => ?_, fun P hP' => h.2 P fun hm => hP' (hD hm)⟩
  by_cases hm : P ∈ D
  · exact ⟨(h.1 P hm).1, P.bounded_mono232 (by omega) (h.1 P hm).2⟩
  · exact ⟨P.order_uniformizer hP, P.bounded_mono232 (by omega) (h.2 P hm)⟩

omit [IsCurveFunctionField k F] in
theorem good_approx_add {d d' : Derivation ℤ k k} {a a' : Derivation ℤ F F} (ha : ExtendsDerivation d a) (ha' : ExtendsDerivation d' a') :
    ExtendsDerivation (d + d') (a + a') := fun c => by
  rw [Derivation.add_apply, Derivation.add_apply, ha c, ha' c, map_add]

omit [IsCurveFunctionField k F] in
theorem good_approx_smul2 (c : k) {d : Derivation ℤ k k} {a : Derivation ℤ F F} (ha : ExtendsDerivation d a) :
    ExtendsDerivation (c • d) (algebraMap k F c • a) := fun e => by
  rw [Derivation.smul_apply, Derivation.smul_apply, ha e, smul_eq_mul, smul_eq_mul, map_mul]

theorem exists_residue_formula_support (hP : existsUniformizer) (derivPoles : DerivationPoleBounds) (residueFormula : KodairaSpencerResidueFormula) {d : Derivation ℤ k k} {a : Derivation ℤ F F}
    (ha : ExtendsDerivation d a) : ∃ (D : Finset (Place5 k F)) (N : ℕ), ∀ D' N', D ⊆ D' → N ≤ N' →
      ∀ q ∈ X.R 2 0, derivationResidueSum X a q = ∑ P ∈ D', P.laurentCoeff P.uniformizer5 (-1) (q / X.D P.uniformizer5 ^ 2 * a P.uniformizer5) := by
  obtain ⟨⟨D, N, h⟩, -⟩ := derivPoles k F X d a ha
  refine ⟨D, N + 1, fun D' N' hD hN q hq => ?_⟩
  exact residueFormula k F X d a D' _ N' ha (polesBound_mono hP h hD (by omega) (by omega)) q hq

theorem pairing_add_derivation (hL : FunctionFieldInputs) (hCf : LaurentExpansionAxioms) (derivPoles : DerivationPoleBounds) (residueFormula : KodairaSpencerResidueFormula) {d d' : Derivation ℤ k k}
    {a a' : Derivation ℤ F F} (ha : ExtendsDerivation d a) (ha' : ExtendsDerivation d' a') (q : F) (hq : q ∈ X.R 2 0) :
    derivationResidueSum X (a + a') q = derivationResidueSum X a q + derivationResidueSum X a' q := by
  obtain ⟨D₁, N₁, e₁⟩ := exists_residue_formula_support X hL.valNeZero derivPoles residueFormula ha
  obtain ⟨D₂, N₂, e₂⟩ := exists_residue_formula_support X hL.valNeZero derivPoles residueFormula ha'
  obtain ⟨D₃, N₃, e₃⟩ := exists_residue_formula_support X hL.valNeZero derivPoles residueFormula (good_approx_add ha ha')
  rw [e₁ (D₁ ∪ D₂ ∪ D₃) (N₁ + N₂ + N₃) (fun P hP => by simp [hP]) (by omega) q hq,
    e₂ (D₁ ∪ D₂ ∪ D₃) (N₁ + N₂ + N₃) (fun P hP => by simp [hP]) (by omega) q hq,
    e₃ (D₁ ∪ D₂ ∪ D₃) (N₁ + N₂ + N₃) (fun P hP => by simp [hP]) (by omega) q hq,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Derivation.add_apply, mul_add]
  exact (hCf k F X P _ (P.order_uniformizer hL.valNeZero)).1 _ _ _

theorem pairing_smul_derivation (hL : FunctionFieldInputs) (hCf : LaurentExpansionAxioms) (derivPoles : DerivationPoleBounds) (residueFormula : KodairaSpencerResidueFormula) (c : k) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} (ha : ExtendsDerivation d a) (q : F) (hq : q ∈ X.R 2 0) :
    derivationResidueSum X (algebraMap k F c • a) q = c * derivationResidueSum X a q := by
  obtain ⟨D₁, N₁, e₁⟩ := exists_residue_formula_support X hL.valNeZero derivPoles residueFormula ha
  obtain ⟨D₂, N₂, e₂⟩ := exists_residue_formula_support X hL.valNeZero derivPoles residueFormula (good_approx_smul2 c ha)
  rw [e₁ (D₁ ∪ D₂) (N₁ + N₂) Finset.subset_union_left (by omega) q hq,
    e₂ (D₁ ∪ D₂) (N₁ + N₂) Finset.subset_union_right (by omega) q hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← (hCf k F X P _ (P.order_uniformizer hL.valNeZero)).2.1, Derivation.smul_apply, smul_eq_mul,
    Algebra.smul_def]
  ring_nf

theorem pairing_add (hL : FunctionFieldInputs) (hCf : LaurentExpansionAxioms) (derivPoles : DerivationPoleBounds) (residueFormula : KodairaSpencerResidueFormula) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} (ha : ExtendsDerivation d a) (q q' : F) (hq : q ∈ X.R 2 0) (hq' : q' ∈ X.R 2 0) :
    derivationResidueSum X a (q + q') = derivationResidueSum X a q + derivationResidueSum X a q' := by
  obtain ⟨D, N, e⟩ := exists_residue_formula_support X hL.valNeZero derivPoles residueFormula ha
  rw [e D N le_rfl le_rfl _ (add_mem hq hq'), e D N le_rfl le_rfl q hq, e D N le_rfl le_rfl q' hq',
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [add_div, add_mul]
  exact (hCf k F X P _ (P.order_uniformizer hL.valNeZero)).1 _ _ _

theorem pairing_smul2 (hL : FunctionFieldInputs) (hCf : LaurentExpansionAxioms) (derivPoles : DerivationPoleBounds) (residueFormula : KodairaSpencerResidueFormula) {d : Derivation ℤ k k}
    {a : Derivation ℤ F F} (ha : ExtendsDerivation d a) (c : k) (q : F) (hq : q ∈ X.R 2 0) :
    derivationResidueSum X a (c • q) = c * derivationResidueSum X a q := by
  obtain ⟨D, N, e⟩ := exists_residue_formula_support X hL.valNeZero derivPoles residueFormula ha
  rw [e D N le_rfl le_rfl _ (Submodule.smul_mem _ c hq), e D N le_rfl le_rfl q hq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← (hCf k F X P _ (P.order_uniformizer hL.valNeZero)).2.1, Algebra.smul_def, Algebra.smul_def]
  ring_nf

theorem pairing_nodeDerivation_eq_zero (hL : FunctionFieldInputs) (hDiffSpec3 : DerivationLiftAxioms) (f q : F) : derivationResidueSum X (scaledDerivation2 X f) q = 0 := by
  have h : ∀ P : Place5 k F, X.residue4 P (q * scaledDerivation2 X f P.uniformizer5 / X.D P.uniformizer5) = X.residue4 P (q * f) := fun P => by
    rw [((hDiffSpec3 k F X).2.1 f).2]
    have := Frame.derivation_ne_zero_of_order_one3 hL.valZero hL.valMul2 hL.valInv X P (P.order_uniformizer hL.valNeZero)
    congr 1
    field_simp
  obtain ⟨S, hS, hsum⟩ := hL.normFull k F X (q * f)
  unfold derivationResidueSum
  rw [finsum_congr h, finsum_eq_sum_of_support_subset _ (s := S) fun P hP => ?_]
  · exact hsum
  · by_contra hn
    exact hP (hS P hn)

theorem pairing_eq_of_same_base (hL : FunctionFieldInputs) (hCf : LaurentExpansionAxioms) (hDiffSpec3 : DerivationLiftAxioms) (derivPoles : DerivationPoleBounds) (residueFormula : KodairaSpencerResidueFormula)
    {d : Derivation ℤ k k} {a a' : Derivation ℤ F F} (ha : ExtendsDerivation d a) (ha' : ExtendsDerivation d a') (q : F)
    (hq : q ∈ X.R 2 0) : derivationResidueSum X a' q = derivationResidueSum X a q := by
  rw [((hDiffSpec3 k F X).2.2.2 d a ha).1 a' ha', pairing_add_derivation X hL hCf derivPoles residueFormula ha ((hDiffSpec3 k F X).2.1 _).1 q hq,
    pairing_nodeDerivation_eq_zero X hL hDiffSpec3, add_zero]

end Scheme4

open Scheme4 in
theorem residue_pairing_well_defined : PairingLinearStep := by
  intro hL hCf hDiffSpec3 derivPoles residueFormula k F _ _ _ _ X
  choose A hA using fun d : Derivation ℤ k k => ((hDiffSpec3 k F X).1 d 0).exists
  refine ⟨LinearMap.mk₂ k (fun d (q : X.R 2 0) => derivationResidueSum X (A d) q) (fun d d' q => ?_) (fun c d q => ?_)
    (fun d q q' => ?_) (fun c d q => ?_), fun d a ha q => ?_⟩
  · rw [← pairing_eq_of_same_base X hL hCf hDiffSpec3 derivPoles residueFormula (hA (d + d')).1 (good_approx_add (hA d).1 (hA d').1) q q.2,
      pairing_add_derivation X hL hCf derivPoles residueFormula (hA d).1 (hA d').1 q q.2]
  · rw [smul_eq_mul, ← pairing_smul_derivation X hL hCf derivPoles residueFormula c (hA d).1 q q.2]
    exact (pairing_eq_of_same_base X hL hCf hDiffSpec3 derivPoles residueFormula (hA (c • d)).1 (good_approx_smul2 c (hA d).1) q q.2).symm
  · rw [Submodule.coe_add]
    exact pairing_add X hL hCf derivPoles residueFormula (hA d).1 q q' q.2 q'.2
  · rw [Submodule.coe_smul, smul_eq_mul]
    exact pairing_smul2 X hL hCf derivPoles residueFormula (hA d).1 c q q.2
  · rw [LinearMap.mk₂_apply]
    exact pairing_eq_of_same_base X hL hCf hDiffSpec3 derivPoles residueFormula (hA d).1 ha q q.2

end ArithmeticCore.ValuedFunctionFields.Conjugation
