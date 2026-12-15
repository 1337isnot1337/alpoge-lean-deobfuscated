/- Reading edition
Derives a lower bound on Gram pairings of a weighted pair of prime power combinations by
shifting coordinate forms with a finite renaming and controlling the shift with entropy
and distance estimates.
-/

module
public import P.Auxiliary.C.CoordinatePairTestTriplesPart2
import P.Auxiliary.T.TopWeightZetaGeometry
import P.PrimeCoordinates.S.SignedDigitExpansionPartitions

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone UniformCoordinates

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def zetaSumTriple (ζ : PrimePowerCombination W n) (E : Fin 2 → SampleDomain → ZMod (p ^ n)) (v : Fin 3) : W.M.F :=
  ζ (fun _ : Unit => ![E 0, E 0 + E 1, E 1] v) fun q => top n 1 q.2
def weightedPairCombination (ζ : PrimePowerCombination W n) (E : Fin 2 → SampleDomain → ZMod (p ^ n)) : W.M.F := ζ E fun q => top n (![2, 1] q.1) q.2

omit [NeZero p] in
private theorem three_forms_eq_zeta_triple (E : Fin 2 → SampleDomain → ZMod (p ^ n)) :
    zetaSumTriple ζ E = ![zeta ζ (E 0), zeta ζ fun ω => E 0 ω + E 1 ω, zeta ζ (E 1)] := by
  funext v; fin_cases v <;> rfl

omit [NeZero p] in
private theorem weighted_pair_eq_top_weights (E : Fin 2 → SampleDomain → ZMod (p ^ n)) : weightedPairCombination ζ E = ζ E (effective_height_results n ![2, 1]) := rfl

private theorem weighted_pair_eq_box_of_zetas (h : PrimePowerCombinationLaws ζ κ κ₁ l) {E : Fin 2 → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω) :
    weightedPairCombination ζ E = zeta ζ (E 0) ⊞₂ (zeta ζ (E 0) ⊞₂ zeta ζ (E 1)) := by
  have e : (![2, 1] : Fin 2 → ℝ≥0) = Pi.single 0 1 + 1 := by
    funext v; fin_cases v <;> norm_num
  rw [weighted_pair_eq_top_weights, e, block_top_add, h.add _ _ _ hE, zeta_single_top_weight h hE, zeta_pair_sum h hE]

private theorem weighted_pair_norm_sq (h : PrimePowerCombinationLaws ζ κ κ₁ l) {E : Fin 2 → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω) :
    MetricCone.norm2 (weightedPairCombination ζ E) ^ 2 = 5 * (n * κ) := by
  rw [← MetricCone.inner_self, weighted_pair_eq_top_weights, gram_zeta_top_weights h hE]
  simp [Fin.sum_univ_two]
  norm_num

theorem weighted_pair_of_combination_laws (h : PrimePowerCombinationLaws ζ κ κ₁ l) {E : Fin 2 → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω) :
    let hP := perfectFieldFiltration p (zeroOneInfinity _) (zetaSumTriple ζ E) (0 : AlgebraicClosure (ZMod p))
    dist hP (weightedPairCombination ζ E) ^ 2 ≤ 5 * (n * κ) - MetricCone.norm2 hP ^ 2 := by
  intro hP
  have hPairE : PrimeCoordinates.Uniform2 (PrimeCoordinates.pair2 (E 0) (E 1)) :=
    PrimeCoordinates.Locality.nondegenerate_comp_equiv hE (finTwoArrowEquiv _)
  have three := norm_sq_threePoint_le_gram_add W.mass p (zeta ζ (E 0)) (zeta ζ fun ω => E 0 ω + E 1 ω) (zeta ζ (E 1))
  simp only at three
  rw [zeta_sum_shear h hPairE, ← three_forms_eq_zeta_triple] at three
  have sup := inner_box_left_of_compatible hP (zeta ζ (E 0)) (zeta ζ (E 0) ⊞₂ zeta ζ (E 1))
  rw [← weighted_pair_eq_box_of_zetas h hE] at sup
  have le : MetricCone.norm2 hP ^ 2 ≤ MetricCone.pairing2 hP (weightedPairCombination ζ E) := by
    rw [MetricCone.inner_comm hP, MetricCone.inner_comm hP] at sup
    exact three.trans sup
  rw [MetricCone.dist_sq_eq_norm_sq_sub_inner, weighted_pair_norm_sq h hE]
  linarith

private def coordinateForms (q l₁ l₂ : ℕ) : Fin 3 → SampleDomain → ℕ := ![natCoordinate q l₁, fun ω => natCoordinate q l₁ ω + natCoordinate q l₂ ω, natCoordinate q l₂]

private theorem triple_determined_by_pair {q l₁ l₂ : ℕ} (v : Fin 3) :
    PrimeCoordinates.determinedBy (coordinateForms q l₁ l₂ v) (PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  fin_cases v <;> simp [coordinateForms, e₁, e₂]

private theorem pair_natCoordinate_loc (q l₁ l₂ : ℕ) : PrimeCoordinates.Loc (PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂)) := ⟨_, pair_dependsOn_support⟩

omit [NeZero p] in
private theorem scaledPairFiltration_eq_shiftedStep {q l₁ l₂ : ℕ} :
    scaledPairFiltration W l q l₁ l₂ = component2 W (3 / 2 * l) (PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂)) := rfl

private def shift (E : Fin 2 → SampleDomain → ZMod (p ^ n)) (q l₁ l₂ : ℕ) (α : Fin 2) (ω : SampleDomain) : ZMod (p ^ n) :=
  E α ω + ![(natCoordinate q l₁ ω : ZMod (p ^ n)), natCoordinate q l₂ ω] α

omit [Fact p.Prime] in
private theorem triple_forms_nondegenerate_determined {E : Fin 2 → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω) (v : Fin 3) :
    Uniform2 (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) ∧
      PrimeCoordinates.determinedBy (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) (fun ω α => E α ω) := by
  have u := PrimeCoordinates.nondegenerate_family_iff.1 hE
  fin_cases v
  · exact ⟨u.1 0, fun ω ω' e => congrFun e 0⟩
  · exact ⟨(PrimeCoordinates.nondegenerate_pair_iff.1 (UniformCoordinates.nondegenerate_pair_add_left (UniformCoordinates.nondegenerate_fin_two_iff_pair.1 hE))).1,
      fun ω ω' e => by
        have e₀ : E 0 ω = E 0 ω' := congrFun e 0
        have e₁ : E 1 ω = E 1 ω' := congrFun e 1
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]; rw [e₀, e₁]⟩
  · exact ⟨u.1 1, fun ω ω' e => congrFun e 1⟩

omit [Fact p.Prime] in
private theorem shift_nondegenerate_and_indep {E : Fin 2 → SampleDomain → ZMod (p ^ n)} {q l₁ l₂ : ℕ} (hE : Uniform2 fun ω α => E α ω)
    (hi : Indep (fun ω α => E α ω) (PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂))) :
    (Uniform2 fun ω α => shift E q l₁ l₂ α ω) ∧
      Indep (fun ω α => shift E q l₁ l₂ α ω) (PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂)) :=
  hi.shearMatrix hE fun z => Equiv.addRight ![(z.1 : ZMod (p ^ n)), z.2]

omit [Fact p.Prime] in
private theorem exists_rename_shift_fixing_pair {E : Fin 2 → SampleDomain → ZMod (p ^ n)} {q l₁ l₂ : ℕ} (hE : Uniform2 fun ω α => E α ω)
    (hi : Indep (fun ω α => E α ω) (PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂))) :
    ∃ g : finiteRenamingGroup, (∀ α, rename2 g (E α) = shift E q l₁ l₂ α) ∧
      rename2 g (PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂)) = PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂) := by
  obtain ⟨g, h₁, h₂⟩ := PrimeCoordinates.exists_renaming_conditional_perm hE hi fun z => Equiv.addRight ![(z.1 : ZMod (p ^ n)), z.2]
  exact ⟨g, fun α => funext fun ω => congrFun (congrFun h₁ ω) α, h₂⟩

private theorem gram_zeta_weighted_pair_eq (h : PrimePowerCombinationLaws ζ κ κ₁ l) {E : Fin 2 → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hi : Indep (fun ω α => E α ω) (PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂))) :
    MetricCone.pairing2 (zeta ζ (E 0)) (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂) = 2 * (n * κ) := by
  have e := gram_add_generated_fixed h hE hi (zero_generated_fixed _) (shiftedStep_generated_fixed (3 / 2 * l) (pair_natCoordinate_loc q l₁ l₂))
    (effective_height_results n (Pi.single 0 1)) (effective_height_results n ![2, 1])
  rw [MetricCone.box_zero, MetricCone.gram_zero_left4, add_zero, gram_zeta_top_weights h hE, zeta_single_top_weight h hE] at e
  rw [scaledPairFiltration_eq_shiftedStep,
    weighted_pair_eq_top_weights (ζ := ζ) E, e]
  simp [Fin.sum_univ_two]

private theorem gram_zeta_add_weighted_pair_le (h : PrimePowerCombinationLaws ζ κ κ₁ l) {E : Fin 2 → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω)
    {Δ : Type} {A : SampleDomain → ZMod (p ^ n)} {Z : SampleDomain → Δ} (hA : Uniform2 A) (hIndep68 : Indep A Z)
    (hi : Indep (fun ω α => E α ω) (PrimeCoordinates.pair2 A Z)) (c : ℝ≥0) :
    MetricCone.pairing2 (zeta ζ fun ω => A ω + E 0 ω) (weightedPairCombination ζ E ⊞₂ component2 W c (PrimeCoordinates.pair2 A Z)) ≤ c * (n * κ₁) := by
  have u0 : Uniform2 (E 0) := (PrimeCoordinates.nondegenerate_family_iff.1 hE).1 0
  have i0 : Indep A (E 0) := (hi.mono (fun ω ω' e => congrFun e 0) (PrimeCoordinates.Locality.fst_factors_through_pair A Z)).symm
  have shearMatrix := zeta_sum_shear h (PrimeCoordinates.nondegenerate_pair_iff.2 ⟨hA, u0, i0⟩)
  have hLocPairAZ : PrimeCoordinates.Loc (PrimeCoordinates.pair2 A Z) := hA.1.pair2 hIndep68.2.1
  have hAux := zeta_generated_fixed_of_determined h hA (PrimeCoordinates.Locality.fst_factors_through_pair A Z)
  have fL := shiftedStep_generated_fixed (W := W) c hLocPairAZ
  have both := gram_add_generated_fixed h hE hi hAux fL (effective_height_results n (Pi.single 0 1)) (effective_height_results n ![2, 1])
  have one := gram_add_generated_fixed h hE hi (zero_generated_fixed _) fL (effective_height_results n (Pi.single 0 1)) (effective_height_results n ![2, 1])
  rw [zeta_single_top_weight h hE, ← weighted_pair_eq_top_weights (ζ := ζ) E, gram_zeta_pair_step h hA hIndep68] at both
  rw [zeta_single_top_weight h hE, ← weighted_pair_eq_top_weights (ζ := ζ) E, MetricCone.box_zero, MetricCone.gram_zero_left4, add_zero] at one
  have sup := MetricCone.inner_box_left_of_compatible (weightedPairCombination ζ E ⊞₂ component2 W c (PrimeCoordinates.pair2 A Z)) (zeta ζ fun ω => A ω + E 0 ω) (zeta ζ (E 0))
  rw [shearMatrix, MetricCone.box_comm (zeta ζ A), MetricCone.inner_comm _ (zeta ζ (E 0) ⊞₂ _), both,
    MetricCone.inner_comm _ (zeta ζ (E 0)), one, MetricCone.inner_comm] at sup
  linarith

omit [NeZero p] in
private theorem sum_dist_coordinate_triples_le {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (z : Fin 3 → W.M.F) :
    ∑ v, dist (z v ⊞₂ component2 W l (coordinateForms q l₁ l₂ v)) (z v ⊞₂ coordinateSumTriple W l q l₁ l₂ v) ≤ l * √(Real.log 2) := by
  have hDistBound : ∀ v, dist (z v ⊞₂ component2 W l (coordinateForms q l₁ l₂ v)) (z v ⊞₂ coordinateSumTriple W l q l₁ l₂ v) ≤
      dist (component2 W l (coordinateForms q l₁ l₂ v)) (component2 W l (modularSumTriple q l₁ l₂ v)) := fun v => by
    rw [triple_eq_shiftedStep]
    simpa using MetricCone.dist_box_eq_of_compatible (z v) (component2 W l (coordinateForms q l₁ l₂ v)) (z v) (component2 W l (modularSumTriple q l₁ l₂ v))
  have hLocSum2 : PrimeCoordinates.Loc (fun ω => natCoordinate q l₁ ω + natCoordinate q l₂ ω) := (pair_natCoordinate_loc q l₁ l₂).of_determined (triple_determined_by_pair 1)
  have hLocSumMod : PrimeCoordinates.Loc fun ω => (natCoordinate q l₁ ω + natCoordinate q l₂ ω) % q := hLocSum2.comp (· % q)
  have hHEq : PrimeCoordinates.H (PrimeCoordinates.pair2 (fun ω => natCoordinate q l₁ ω + natCoordinate q l₂ ω) fun ω => (natCoordinate q l₁ ω + natCoordinate q l₂ ω) % q) =
      PrimeCoordinates.H (fun ω => natCoordinate q l₁ ω + natCoordinate q l₂ ω) :=
    le_antisymm (PrimeCoordinates.entropy_le_of_measurable hLocSum2 fun _ _ e => by simp only [PrimeCoordinates.pair2, e])
      (PrimeCoordinates.entropy_le_of_measurable (hLocSum2.pair2 hLocSumMod) (PrimeCoordinates.Locality.fst_factors_through_pair _ _))
  have carry := UniformCoordinates.entropy_sub_mod_le_log_two hLocSum2 (q := q) fun ω => by
    have := UniformCoordinates.raw_coord_lt hq l₁ ω; have := UniformCoordinates.raw_coord_lt hq l₂ ω; omega
  have mid : dist (component2 W l fun ω => natCoordinate q l₁ ω + natCoordinate q l₂ ω) (component2 W l fun ω => (natCoordinate q l₁ ω + natCoordinate q l₂ ω) % q) ≤
      l * √(Real.log 2) := by
    refine (dist_shiftedStep_le2 W l hLocSum2 hLocSumMod).trans ?_
    rw [hHEq, sub_self, Real.sqrt_zero, add_zero]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt carry) l.2
  rw [Fin.sum_univ_three]
  have e0 := hDistBound 0
  have e1 := hDistBound 1
  have e2 := hDistBound 2
  simp only [coordinateForms, modularSumTriple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, dist_self] at e0 e1 e2 ⊢
  linarith [e1.trans mid]

private theorem smul_triple_add_filtration_eq_self (h : PrimePowerCombinationLaws ζ κ κ₁ l) {E : Fin 2 → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hi : Indep (fun ω α => E α ω) (PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂))) {g : finiteRenamingGroup}
    (hg : ∀ α, rename2 g (E α) = shift E q l₁ l₂ α)
    (hW : rename2 g (PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂)) = PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂)) (v : Fin 3) :
    g • (zetaSumTriple ζ E v ⊞₂ component2 W l (coordinateForms q l₁ l₂ v)) = zetaSumTriple ζ E v ⊞₂ component2 W l (coordinateForms q l₁ l₂ v) := by
  obtain ⟨hu, hf⟩ := triple_forms_nondegenerate_determined hE v
  have automorph_fixes_of_fixes_field : rename2 g (coordinateForms q l₁ l₂ v) = coordinateForms q l₁ l₂ v := funext fun ω =>
    triple_determined_by_pair v _ _ (congrFun hW ω)
  have hLocSum2 := (pair_natCoordinate_loc q l₁ l₂).of_determined (triple_determined_by_pair (q := q) (l₁ := l₁) (l₂ := l₂) v)
  have ind : Indep (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) (coordinateForms q l₁ l₂ v) := hi.mono hf (triple_determined_by_pair v)
  have hEvalEq : rename2 g (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) =
      fun ω => ![E 0, fun ω => E 0 ω + E 1 ω, E 1] v ω + (coordinateForms q l₁ l₂ v ω : ZMod (p ^ n)) := by
    have h0 := hg 0
    have h1 := hg 1
    funext ω
    have a0 := congrFun h0 ω
    have a1 := congrFun h1 ω
    simp only [rename2, Function.comp_apply, shift] at a0 a1
    fin_cases v <;> simp [coordinateForms, a0, a1]
    ring
  have hZetaEq : ![zeta ζ (E 0), zeta ζ fun ω => E 0 ω + E 1 ω, zeta ζ (E 1)] v =
      zeta ζ (![E 0, fun ω => E 0 ω + E 1 ω, E 1] v) := by fin_cases v <;> rfl
  rw [PrimeCoordinates.smul_box2, three_forms_eq_zeta_triple, smul_rvFiltration W g l hLocSum2, automorph_fixes_of_fixes_field, hZetaEq, smul_zeta_eq_zeta_rename h hu g, hEvalEq]
  exact zeta_add_independent_shift h hu ind fun s : ℕ => (s : ZMod (p ^ n))

private theorem dist_shifted_pair_combination_le (h : PrimePowerCombinationLaws ζ κ κ₁ l) {E : Fin 2 → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hi : Indep (fun ω α => E α ω) (PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂))) {δ : ℝ}
    (hδ : dist (perfectFieldFiltration p (zeroOneInfinity _) (fun v => zetaSumTriple ζ E v ⊞₂ coordinateSumTriple W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂) ≤ δ) :
    dist (weightedPairCombination ζ (shift E q l₁ l₂) ⊞₂ scaledPairFiltration W l q l₁ l₂) (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂) ≤
      2 * δ + 2 * l * √(Real.log 2) := by
  obtain ⟨g, hg, hW⟩ := exists_rename_shift_fixing_pair hE hi
  have hDistLe : dist (perfectFieldFiltration p (zeroOneInfinity _) (fun v => zetaSumTriple ζ E v ⊞₂ component2 W l (coordinateForms q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))
      (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂) ≤ δ + l * √(Real.log 2) := by
    have hMassBound := (dist_and_norm_charPGlued_le W.mass p standardThreePoints_injective (fun v => zetaSumTriple ζ E v ⊞₂ component2 W l (coordinateForms q l₁ l₂ v))
      (fun v => zetaSumTriple ζ E v ⊞₂ coordinateSumTriple W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p))).1.trans
      (sum_dist_coordinate_triples_le hq (zetaSumTriple ζ E))
    linarith [dist_triangle
      (perfectFieldFiltration p (zeroOneInfinity _) (fun v => zetaSumTriple ζ E v ⊞₂ component2 W l (coordinateForms q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))
      (perfectFieldFiltration p (zeroOneInfinity _) (fun v => zetaSumTriple ζ E v ⊞₂ coordinateSumTriple W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂)]
  have hSmulEq : g • perfectFieldFiltration p (zeroOneInfinity _) (fun v => zetaSumTriple ζ E v ⊞₂ component2 W l (coordinateForms q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)) =
      perfectFieldFiltration p (zeroOneInfinity _) (fun v => zetaSumTriple ζ E v ⊞₂ component2 W l (coordinateForms q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)) := by
    rw [smul_charPGlued p W g standardThreePoints_injective]
    congr 1
    funext v
    exact smul_triple_add_filtration_eq_self h hE hi hg hW v
  have hSmulShift : g • (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂) = weightedPairCombination ζ (shift E q l₁ l₂) ⊞₂ scaledPairFiltration W l q l₁ l₂ := by
    rw [PrimeCoordinates.smul_box2, weighted_pair_eq_top_weights (ζ := ζ) E, h.hEquivariant E _ g hE,
      show (fun α => rename2 g (E α)) = shift E q l₁ l₂ from funext hg,
      ← weighted_pair_eq_top_weights (ζ := ζ) (shift E q l₁ l₂), scaledPairFiltration_eq_shiftedStep,
      smul_rvFiltration W g _ (pair_natCoordinate_loc q l₁ l₂), hW]
  rw [← hSmulShift]
  have degree_blockSum_ge := dist_triangle (g • (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂))
    (g • perfectFieldFiltration p (zeroOneInfinity _) (fun v => zetaSumTriple ζ E v ⊞₂ component2 W l (coordinateForms q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))
    (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂)
  rw [_root_.dist_smul, hSmulEq] at degree_blockSum_ge
  linarith [dist_comm (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂)
    (perfectFieldFiltration p (zeroOneInfinity _) (fun v => zetaSumTriple ζ E v ⊞₂ component2 W l (coordinateForms q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)))]

private theorem ncard_range_bounded_pairs_le_sq {Z : SampleDomain → ℕ × ℕ} {q : ℕ} (h : ∀ ω, (Z ω).1 < q ∧ (Z ω).2 < q) :
    (Set.range Z).ncard ≤ q * q := by
  have sub : Set.range Z ⊆ ((Finset.range q ×ˢ Finset.range q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro _ ⟨ω, rfl⟩
    simp [h ω]
  calc (Set.range Z).ncard ≤ ((Finset.range q ×ˢ Finset.range q : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).ncard :=
        Set.ncard_le_ncard sub (Finset.finite_toSet _)
    _ = q * q := by rw [Set.ncard_coe_finset, Finset.card_product, Finset.card_range]

private theorem binEntropy_add_mul_le_of_le {π ε a : ℝ} {q : ℕ} (h0 : 0 ≤ π) (h : π ≤ ε) (hε' : ε ≤ 1 / 2) (ha : 0 ≤ a)
    (hab : a ≤ 3 * Real.log q) : Real.binEntropy π + π * a ≤ Real.binEntropy ε + 3 * ε * Real.log q := by
  linarith [UniformCoordinates.bin_entropy_add_mul_mono h0 h hε' ha hab]

private theorem gram_weighted_pair_le_entropy_bound (h : PrimePowerCombinationLaws ζ κ κ₁ l) {E : Fin 2 → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂)))
    {ε : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2) :
    MetricCone.pairing2 (zeta ζ (shift E q l₁ l₂ 0)) (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂) ≤ 3 / 2 * l * (n * κ₁) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  have hqPos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hLogQNonneg : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
  have Npos : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) n
  have hN : p ^ n ≤ q := by
    have : ((p ^ n : ℕ) : ℝ) ≤ q := by push_cast; nlinarith
    exact_mod_cast this
  have hRatioLeEps : ((p ^ n : ℕ) : ℝ) / q ≤ ε := by rw [div_le_iff₀ hqPos]; push_cast; linarith
  obtain ⟨Y, hYMem, hA, hIndep68, hYSpec, hpr⟩ := UniformCoordinates.exists_nearby_uniform_residue (N := p ^ n) hq hl hN hi
  have isType_prod := hpr.trans hRatioLeEps
  have hCoordinatePair := pair_natCoordinate_loc q l₁ l₂
  have hLocPair : PrimeCoordinates.Loc (PrimeCoordinates.pair2 Y (natCoordinate q l₂)) := hYSpec.2.1
  have hi' : Indep (fun ω α => E α ω) (PrimeCoordinates.pair2 (fun ω => (Y ω : ZMod (p ^ n)))
      (PrimeCoordinates.pair2 (fun ω => Y ω / p ^ n) (natCoordinate q l₂))) :=
    hYSpec.mono (PrimeCoordinates.Locality.factors_through_self _) fun ω ω' e => by
      obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      simp [e₁, e₂]
  have cc : ((3 / 2 * l : ℝ≥0) : ℝ) = 3 / 2 * (l : ℝ) := by push_cast; ring
  have exact := gram_zeta_add_weighted_pair_le h hE hA hIndep68 hi' (3 / 2 * l)
  rw [cc] at exact
  have u0 : Uniform2 (E 0) := (PrimeCoordinates.nondegenerate_family_iff.1 hE).1 0
  have us : Uniform2 (shift E q l₁ l₂ 0) := (PrimeCoordinates.nondegenerate_family_iff.1 (shift_nondegenerate_and_indep hE hi).1).1 0
  have i0 : Indep (fun ω => (Y ω : ZMod (p ^ n))) (E 0) :=
    (hi'.mono (fun _ _ e => congrFun e 0) (PrimeCoordinates.Locality.fst_factors_through_pair _ _)).symm
  have hShiftProp : Uniform2 fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω :=
    (PrimeCoordinates.nondegenerate_pair_iff.1 (UniformCoordinates.nondegenerate_pair_add_left (PrimeCoordinates.nondegenerate_pair_iff.2 ⟨hA, u0, i0⟩))).1
  set B := Real.binEntropy ε + 3 * ε * Real.log q with hB
  have d₁ : dist (zeta ζ (shift E q l₁ l₂ 0)) (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) ≤ 4 * l * √B := by
    refine (dist_zeta_le_entropy h us hShiftProp).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity))
    have e : (fun ω => shift E q l₁ l₂ 0 ω - ((Y ω : ZMod (p ^ n)) + E 0 ω)) =
        fun ω => ((natCoordinate q l₁ ω : ℕ) : ZMod (p ^ n)) - (Y ω : ZMod (p ^ n)) := by
      funext ω
      simp only [shift, Matrix.cons_val_zero]
      ring
    have local_diffeomorph_on_regular_locus : PrimeCoordinates.Loc fun ω => ((natCoordinate q l₁ ω : ℕ) : ZMod (p ^ n)) - (Y ω : ZMod (p ^ n)) :=
      (hCoordinatePair.pair2 hLocPair).comp fun x => ((x.1.1 : ℕ) : ZMod (p ^ n)) - (x.2.1 : ZMod (p ^ n))
    have hMismatchLe : (PrimeCoordinates.prob fun ω => ((natCoordinate q l₁ ω : ℕ) : ZMod (p ^ n)) - (Y ω : ZMod (p ^ n)) ≠ 0) ≤ ε :=
      (UniformCoordinates.prob_mono fun ω hNonzero heq => hNonzero (by rw [heq, sub_self])).trans isType_prod
    rw [e]
    refine (PrimeCoordinates.entropy_le_fano_const local_diffeomorph_on_regular_locus 0).trans (binEntropy_add_mul_le_of_le (UniformCoordinates.prob_nonneg _) hMismatchLe hε' ?_ ?_)
    · exact Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
    · rw [ZMod.card]
      have : Real.log ((p ^ n : ℕ) : ℝ) ≤ Real.log q := Real.log_le_log (by exact_mod_cast Nat.pos_of_neZero _)
        (by exact_mod_cast hN)
      linarith

  have hEnergyBound2 := weighted_pair_norm_sq h hE
  have hNKappaNonneg : 0 ≤ (n : ℝ) * κ := by nlinarith [sq_nonneg (MetricCone.norm2 (weightedPairCombination ζ E))]
  have hSpec := (triple_pair_norms_and_gram W l hq hl).1
  have hSqSqrt := Real.sq_sqrt hNKappaNonneg
  have sq := Real.sq_sqrt hLogQNonneg
  have hNormBound : MetricCone.norm2 (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂) ≤ 3 * (√(n * κ) + l * √(Real.log q)) := by
    have degree_blockSum_ge : MetricCone.norm2 (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂) ≤ MetricCone.norm2 (weightedPairCombination ζ E) + MetricCone.norm2 (scaledPairFiltration W l q l₁ l₂) := by
      have := MetricCone.dist_box_eq_of_compatible (weightedPairCombination ζ E) (scaledPairFiltration W l q l₁ l₂) 0 0
      rwa [MetricCone.box_zero] at this
    have a : MetricCone.norm2 (weightedPairCombination ζ E) ≤ 3 * √(n * κ) := by
      refine (pow_le_pow_iff_left₀ (MetricCone.normOf_nonneg _) (by positivity) two_ne_zero).1 ?_
      rw [hEnergyBound2, mul_pow, hSqSqrt]
      linarith
    have b : MetricCone.norm2 (scaledPairFiltration W l q l₁ l₂) ≤ 3 * (l * √(Real.log q)) := by
      refine (pow_le_pow_iff_left₀ (MetricCone.normOf_nonneg _) (by positivity) two_ne_zero).1 ?_
      rw [hSpec, mul_pow, mul_pow, sq]
      have X := mul_nonneg (sq_nonneg (l : ℝ)) hLogQNonneg
      linarith
    linarith
  have hPairEstimate7 : component2 W (3 / 2 * l) (PrimeCoordinates.pair2 (fun ω => (Y ω : ZMod (p ^ n)))
      (PrimeCoordinates.pair2 (fun ω => Y ω / p ^ n) (natCoordinate q l₂))) = component2 W (3 / 2 * l) (PrimeCoordinates.pair2 Y (natCoordinate q l₂)) := by
    unfold component2
    refine congrArg _ (PrimeCoordinates.partitionElement_eq_of_refines (fun ω ω' e => ?_) fun ω ω' e => ?_)
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      simp [e₁, e₂]
    · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
      obtain ⟨e₃, e₄⟩ := Prod.mk.inj e₂
      have v : ((Y ω : ℕ) : ZMod (p ^ n)).val = ((Y ω' : ℕ) : ZMod (p ^ n)).val := congrArg ZMod.val e₁
      simp only [ZMod.val_natCast] at v
      simp only [PrimeCoordinates.pair2, Prod.mk.injEq]
      have e₅ : Y ω / p ^ n = Y ω' / p ^ n := e₃
      exact ⟨by rw [← Nat.div_add_mod (Y ω) (p ^ n), ← Nat.div_add_mod (Y ω') (p ^ n), e₅, v], e₄⟩
  have hPairMismatch : (PrimeCoordinates.prob fun ω => PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂) ω ≠ PrimeCoordinates.pair2 Y (natCoordinate q l₂) ω) ≤ ε :=
    (UniformCoordinates.prob_mono fun ω hNonzero heq => hNonzero (by simp [PrimeCoordinates.pair2, heq])).trans isType_prod
  have hPairMismatchSymm : (PrimeCoordinates.prob fun ω => PrimeCoordinates.pair2 Y (natCoordinate q l₂) ω ≠ PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂) ω) ≤ ε :=
    (UniformCoordinates.prob_mono fun ω hNonzero heq => hNonzero (by simp [PrimeCoordinates.pair2, heq])).trans isType_prod
  have lq : Real.log ((q * q : ℕ) : ℝ) ≤ 3 * Real.log q := by
    push_cast
    rw [Real.log_mul hqPos.ne' hqPos.ne']
    linarith
  have hLogQqNonneg : 0 ≤ Real.log ((q * q : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity))
  have hPairBound := ncard_range_bounded_pairs_le_sq (Z := PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂)) fun ω =>
    ⟨UniformCoordinates.raw_coord_lt hq l₁ ω, UniformCoordinates.raw_coord_lt hq l₂ ω⟩
  have hYPairBound := ncard_range_bounded_pairs_le_sq (Z := PrimeCoordinates.pair2 Y (natCoordinate q l₂)) fun ω => ⟨hYMem ω, UniformCoordinates.raw_coord_lt hq l₂ ω⟩
  have swap : PrimeCoordinates.H (PrimeCoordinates.pair2 (PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂)) (PrimeCoordinates.pair2 Y (natCoordinate q l₂))) =
      PrimeCoordinates.H (PrimeCoordinates.pair2 (PrimeCoordinates.pair2 Y (natCoordinate q l₂)) (PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂))) :=
    le_antisymm (PrimeCoordinates.entropy_le_of_measurable (hLocPair.pair2 hCoordinatePair) fun _ _ e => by
        simp only [PrimeCoordinates.pair2] at e ⊢; rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2])
      (PrimeCoordinates.entropy_le_of_measurable (hCoordinatePair.pair2 hLocPair) fun _ _ e => by
        simp only [PrimeCoordinates.pair2] at e ⊢; rw [(Prod.mk.inj e).1, (Prod.mk.inj e).2])
  have t₁ := (PrimeCoordinates.entropy_pair_sub_le_fano hCoordinatePair hLocPair hPairBound).trans (binEntropy_add_mul_le_of_le (UniformCoordinates.prob_nonneg _) hPairMismatch hε' hLogQqNonneg lq)
  have t₂ := (PrimeCoordinates.entropy_pair_sub_le_fano hLocPair hCoordinatePair hYPairBound).trans (binEntropy_add_mul_le_of_le (UniformCoordinates.prob_nonneg _) hPairMismatchSymm hε' hLogQqNonneg lq)
  rw [← swap] at t₂
  have hDistShift : dist (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂)
      (weightedPairCombination ζ E ⊞₂ component2 W (3 / 2 * l) (PrimeCoordinates.pair2 (fun ω => (Y ω : ZMod (p ^ n)))
      (PrimeCoordinates.pair2 (fun ω => Y ω / p ^ n) (natCoordinate q l₂)))) ≤ 3 * l * √B := by
    refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, zero_add, hPairEstimate7, scaledPairFiltration_eq_shiftedStep]
    refine (dist_shiftedStep_le2 W _ hCoordinatePair hLocPair).trans ?_
    rw [cc]
    have s₁ := Real.sqrt_le_sqrt t₁
    have s₂ := Real.sqrt_le_sqrt t₂
    have : (0 : ℝ) ≤ 3 / 2 * l := by positivity
    calc 3 / 2 * (l : ℝ) * (_ + _) ≤ 3 / 2 * l * (√B + √B) := mul_le_mul_of_nonneg_left (add_le_add s₁ s₂) this
      _ = 3 * l * √B := by ring
  have q₁ := MetricCone.inner_four_point_le (zeta ζ (shift E q l₁ l₂ 0)) (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω)
    (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂) 0
  have q₂ := MetricCone.inner_four_point_le (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) 0 (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂)
    (weightedPairCombination ζ E ⊞₂ component2 W (3 / 2 * l) (PrimeCoordinates.pair2 (fun ω => (Y ω : ZMod (p ^ n)))
      (PrimeCoordinates.pair2 (fun ω => Y ω / p ^ n) (natCoordinate q l₂))))
  simp only [MetricCone.inner_zero_right2, MetricCone.gram_zero_left4, sub_zero, add_zero] at q₁ q₂
  have hxPolar : dist (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) 0 = √(n * κ) := norm_zeta_eq_sqrt h hShiftProp
  rw [hxPolar] at q₂
  have m₁ := mul_le_mul d₁ hNormBound (MetricCone.normOf_nonneg _) (by positivity)
  have m₂ := mul_le_mul_of_nonneg_left hDistShift (Real.sqrt_nonneg (n * κ))
  have e₁ : 0 ≤ (l : ℝ) * √B * √(n * κ) := by positivity
  have e₂ : 0 ≤ (l : ℝ) * √B * (l * √(Real.log q)) := by positivity
  have hd : dist (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂) 0 = MetricCone.norm2 (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂) := rfl
  rw [hd] at q₁
  have f₁ : MetricCone.pairing2 (zeta ζ (shift E q l₁ l₂ 0)) (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂) ≤ 3 / 2 * l * (n * κ₁) +
      4 * l * √B * (3 * (√(n * κ) + l * √(Real.log q))) + √(n * κ) * (3 * l * √B) := by
    linarith
  have f₂ : 4 * l * √B * (3 * (√(n * κ) + l * √(Real.log q))) + √(n * κ) * (3 * l * √B) ≤
      30 * l * √B * (√(n * κ) + l * √(Real.log q)) := by
    ring_nf
    ring_nf at e₁ e₂
    linarith
  linarith

theorem prime_power_shift_inequality (h : PrimePowerCombinationLaws ζ κ κ₁ l) {E : Fin 2 → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂)))
    {ε δ : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2)
    (hδ : dist (perfectFieldFiltration p (zeroOneInfinity _) (fun v => zetaSumTriple ζ E v ⊞₂ coordinateSumTriple W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂) ≤ δ) :
    2 * (n * κ) - 3 / 2 * l * (n * κ₁) ≤ √(n * κ) * (2 * δ + 2 * l * √(Real.log 2)) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  obtain ⟨hs, his⟩ := shift_nondegenerate_and_indep hE hi
  have lower := gram_zeta_weighted_pair_eq h hs his
  have upper := gram_weighted_pair_le_entropy_bound h hE hq hl hi hε hε'
  have four := dist_shifted_pair_combination_le h hE hq hi hδ
  have hTriangle := MetricCone.inner_four_point_le (zeta ζ (shift E q l₁ l₂ 0)) 0 (weightedPairCombination ζ (shift E q l₁ l₂) ⊞₂ scaledPairFiltration W l q l₁ l₂)
    (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂)
  simp only [MetricCone.gram_zero_left4, sub_zero, add_zero] at hTriangle
  have hxPolar : dist (zeta ζ (shift E q l₁ l₂ 0)) 0 = √(n * κ) := norm_zeta_eq_sqrt h ((PrimeCoordinates.nondegenerate_family_iff.1 hs).1 0)
  rw [hxPolar] at hTriangle
  have m := mul_le_mul_of_nonneg_left four (Real.sqrt_nonneg (n * κ))
  linarith

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
