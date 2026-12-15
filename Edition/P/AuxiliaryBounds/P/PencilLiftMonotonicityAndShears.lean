/- Reading edition
Proves monotonicity of lifts in their weight, invariance under p-multiple shears, and
invariance of the pencil combination under invertible 2×2 matrices of a nondegenerate
pair, plus Gaussian moments of lifts.
-/

module

public import P.AuxiliaryBounds.W.WeightedLiftAlgebra

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Le
export _root_.AuxiliaryTheory.PrimeCoordinates.Le (shift_nsmul)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Le
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Uniform2
export _root_.AuxiliaryTheory.PrimeCoordinates.Uniform2 (rename2)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Uniform2
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (digits_bijective finsetBoxSum_congr partition_element_le_self)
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
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportData W} {η l : ℝ} {G : DigitFamily W j}

theorem Uniform2.pair_digits {n : ℕ} {L L' : SampleDomain → ZMod (p ^ n)} (h : Uniform2 (pair2 L L')) :
    Uniform2 fun ω (a : Fin 2 × Fin n) => (slotCompression p a.2 ∘ ![L, L'] a.1) ω :=
  h.fin_two_of_pair.comp (uniform_fibers_equiv ((Equiv.arrowCongr (Equiv.refl _)
    (Equiv.ofBijective _ (digits_bijective n))).trans (Equiv.curry (Fin 2) (Fin n) (ZMod p)).symm))
theorem LinearCombinations.linear_combination_fin_two {R : Type} [CommRing R] (a : Fin 2 → R) (E₁ E₂ : SampleDomain → R) :
    ratio_scalar_descends a ![E₁, E₂] = fun ω => a 0 * E₁ ω + a 1 * E₂ ω := by
  funext ω
  simp [ratio_scalar_descends, Fin.sum_univ_two]
namespace GrowthLiftData
open DenseLattice LinearCombinations
variable [W.IsDense] {O : GrowthLiftData D η l G} (h : Orthogonal2 p η l) (hG : Good D η l j G)
  {ϱ secondWeight : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : DigitFamily W (j + 1)}
include h hG
private theorem Lift.box_pair_matches_growth_and_map (hq : O.Lift ϱ γ q) (hq' : O.Lift secondWeight γ' q') (g : LinearGroup p j) :
    IsEventualGramLift G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (secondWeight : ℝ))
      (q (evenForm (basisImage g 0)) ⊞₂ q' (evenForm (basisImage g 1))) ∧
    O.inducedMap (q (evenForm (basisImage g 0)) ⊞₂ q' (evenForm (basisImage g 1))) =
      O.inducedMap (ϱ • G.up (j + 1) (evenForm (basisImage g 0)) ⊞₂ secondWeight • G.up (j + 1) (evenForm (basisImage g 1))) ⊞₂
        (O.Z.F γ (reduceCoeffs (basisImage g 0)) ⊞₂ O.Z.F γ' (reduceCoeffs (basisImage g 1))) := by
  have m := hq.eventually_matches_growth_apply h hG g 0
  have m' := hq'.eventually_matches_growth_apply h hG g 1
  refine ⟨m.box h hG m', ?_⟩
  have d₀ := reduce_coeffs_survives_ne_zero g 0
  have d₁ := reduce_coeffs_survives_ne_zero g 1
  rw [O.map_box2 h hG m.mem_hom_iff_intertwines m'.mem_hom_iff_intertwines, hq.map_apply_even_linear_form h hG d₀, hq'.map_apply_even_linear_form h hG d₁,
    O.box_smul_growth_pair_interchange h hG (O.orthogonal_with_zero_gram_f h hG g hq.weight3 d₀) (O.orthogonal_with_zero_gram_f h hG g hq'.weight3 d₁),
    O.map_box2 h hG ((eventually_matches_growth_up h hG g 0).smul h hG ϱ).mem_hom_iff_intertwines ((eventually_matches_growth_up h hG g 1).smul h hG secondWeight).mem_hom_iff_intertwines,
    O.transfer_smul2, O.transfer_smul2]
private theorem Lift.box_add_nsmul_of_reduced_shear (hq : O.Lift ϱ γ q) (hq' : O.Lift secondWeight γ' q') (hGammaLe10 : ϱ ≤ secondWeight) (m : ℕ)
    (coordinateTransport : O.Z.F γ (Finsupp.single 0 1 + (m : ZMod p) • Finsupp.single 1 1) ⊞₂
        O.Z.F γ' (Finsupp.single 1 1) =
      O.Z.F γ (Finsupp.single 0 1) ⊞₂ O.Z.F γ' (Finsupp.single 1 1))
    {L L'} (hL : Uniform2 (pair2 L L')) :
    q (fun ω => L ω + m • L' ω) ⊞₂ q' L' = q L ⊞₂ q' L' := by
  have u₀ := nondegenerate_even_form_pair_zero_one (1 : LinearGroup p j)
  obtain ⟨σ, rfl, rfl⟩ := u₀.conj_pair hL
  obtain ⟨g, g₀, g₁⟩ := exists_basis_images_of_independent_reductions (a := (basisVector 0 + (m : ZMod (p ^ (j + 1))) • basisVector 1 : PrimePowerCoordSpace p j))
    (b := basisVector 1) (by rw [reduce_coeffs_add, reduce_coeffs_smul, reduce_coeffs_basis, reduce_coeffs_basis]; exact linear_independent_sheared_pair _)
  have f₀ : evenForm (basisImage g 0) = fun ω => evenForm (basisImage 1 0) ω + m • evenForm (basisImage 1 1) ω := by
    funext ω
    simp only [evenForm, g₀, linear_form_add, linear_form_smul, identity_generator_eq_standard_coordinate, nsmul_eq_mul]
  have f₁ : evenForm (basisImage g 1) = evenForm (basisImage 1 1) := by rw [g₁, identity_generator_eq_standard_coordinate]
  change q (rename2 σ fun ω => evenForm (basisImage 1 0) ω + m • evenForm (basisImage 1 1) ω) ⊞₂ q' (rename2 σ (evenForm (basisImage 1 1))) =
    q (rename2 σ (evenForm (basisImage 1 0))) ⊞₂ q' (rename2 σ (evenForm (basisImage 1 1)))
  rw [← hq.symmetric2.eqv σ _ (u₀.pair_add_comp_left (m • ·)).of_pair_left, ← hq'.symmetric2.eqv σ _ u₀.snd,
    ← hq.symmetric2.eqv σ _ u₀.of_pair_left, ← smul_box2, ← smul_box2]
  congr 1
  have P := hq.box_pair_matches_growth_and_map h hG hq' g
  have P₁ := hq.box_pair_matches_growth_and_map h hG hq' 1
  rw [f₀, f₁] at P
  have sh : ∀ x : DigitFamily W (j + 1), Eqv x → Le x x →
      ϱ • x (fun ω => evenForm (basisImage 1 0) ω + m • evenForm (basisImage 1 1) ω) ⊞₂ secondWeight • x (evenForm (basisImage 1 1)) =
        ϱ • x (evenForm (basisImage 1 0)) ⊞₂ secondWeight • x (evenForm (basisImage 1 1)) := fun x e l =>
    Le.shift_nsmul (e.smul ϱ) (e.smul secondWeight) (l.smul_mono4 hGammaLe10) m u₀
  have theta : weightedBoxSum W evenEmbedding g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (secondWeight : ℝ)) =
      weightedBoxSum W evenEmbedding (1 : LinearGroup p j) (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (secondWeight : ℝ)) := by
    rw [signed_coordinate_sum_two_nonneg_singles, signed_coordinate_sum_two_nonneg_singles, f₀, f₁]
    exact sh _ partitionElement_equivariant partition_element_le_self
  refine O.eq_of_map_eq h hG (P.1.congr h hG theta).mem_hom_iff_intertwines P₁.1.mem_hom_iff_intertwines ?_
  have up := hG.up_properties_of_le h j.le_succ
  rw [P.2, P₁.2, sh _ up.1.eqv up.2.1, g₀, g₁, identity_generator_eq_standard_coordinate, identity_generator_eq_standard_coordinate, reduce_coeffs_add, reduce_coeffs_smul, reduce_coeffs_basis,
    reduce_coeffs_basis, slot_compression_zero_eq_val_cast2, map_natCast, coordinateTransport]
theorem Lift.mono (hq : O.Lift ϱ γ q) (hq' : O.Lift secondWeight γ' q') (hGammaLe10 : ϱ ≤ secondWeight)
    (hγ : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) : Le q q' := fun L L' hL => by
  simpa using hq.box_add_nsmul_of_reduced_shear h hG hq' hGammaLe10 1 (by simpa using O.Z.absorb_shear_of_weight_le hq.weight3 hq'.weight3 hγ) hL
theorem lift_smul_up (O : GrowthLiftData D η l G) (ϱ : ℝ≥0) :
    O.Lift ϱ 0 fun E => ϱ • G.up (j + 1) E := by
  simpa using (O.lift_up h hG).smul h hG ϱ
theorem Lift.shift (hq : O.Lift ϱ γ q) (hGammaLe10 : ϱ ≤ secondWeight) {L L'} (hL : Uniform2 (pair2 L L')) :
    q (fun ω => L ω + p * L' ω) ⊞₂ secondWeight • G.up (j + 1) L' =
      q L ⊞₂ secondWeight • G.up (j + 1) L' := by
  simpa [nsmul_eq_mul] using hq.box_add_nsmul_of_reduced_shear h hG (O.lift_smul_up h hG secondWeight) hGammaLe10 p (by simp) hL
private theorem Lift.box_up_invariant_under_triangular_mod_p (hq : O.Lift ϱ γ q) (E₁ E₂ : SampleDomain → ZMod (p ^ (j + 1)))
    (a b c d : ZMod (p ^ (j + 1))) (hE : Uniform2 (pair2 E₁ E₂)) (hb : slotCompression p 0 b = 0)
    (hu : IsUnit (a * d - b * c)) {F₁ F₂} (h₁ : F₁ = fun ω => a * E₁ ω + b * E₂ ω)
    (h₂ : F₂ = fun ω => c * E₁ ω + d * E₂ ω) :
    q F₁ ⊞₂ ϱ • G.up (j + 1) F₂ = q E₁ ⊞₂ ϱ • G.up (j + 1) E₂ := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have up := hG.up_properties_of_le h j.le_succ
  have hPrimePowerAux := slot_compression_zero_eq_val_cast2 (p := p) (j := j)
  have hd := (isUnit_iff_digit_zero_ne_zero _).1 hu
  rw [hPrimePowerAux, map_sub, map_mul, map_mul, ← hPrimePowerAux b, hb, zero_mul, sub_zero, ← hPrimePowerAux, ← hPrimePowerAux] at hd
  obtain ⟨u, rfl⟩ := (isUnit_iff_digit_zero_ne_zero a).2 (left_ne_zero_of_mul hd)
  obtain ⟨m, hm, hm'⟩ : ∃ m : ℕ, (m : ZMod (p ^ (j + 1))) = ↑u⁻¹ * b ∧ (m : ZMod p) = 0 := by
    refine ⟨_, ZMod.natCast_zmod_val _, ?_⟩
    have := hPrimePowerAux (↑u⁻¹ * b)
    rw [map_mul, ← hPrimePowerAux b, hb, mul_zero] at this
    simpa [slotCompression] using this
  obtain ⟨w, hw⟩ : IsUnit (d - c * m) := (isUnit_iff_digit_zero_ne_zero _).2 (by
    rw [hPrimePowerAux, map_sub, map_mul, map_natCast, hm', mul_zero, sub_zero, ← hPrimePowerAux]
    exact right_ne_zero_of_mul hd)
  have hSmulImage := hE.pair_add_comp_left (m • ·)
  have hW : Uniform2 (pair2 (fun ω => (w : ZMod (p ^ (j + 1))) * E₂ ω) fun ω => E₁ ω + m • E₂ ω) :=
    hSmulImage.swap.box_add_nsmul_of_reduced_shear fun _ => Units.mulLeft w
  have e₁ : F₁ = fun ω => ↑u * (E₁ ω + m • E₂ ω) := h₁.trans (funext fun ω => by
    rw [nsmul_eq_mul, hm]
    linear_combination (-(b * E₂ ω)) * u.mul_inv)
  have e₂ : F₂ = fun ω => ↑w * E₂ ω + c.val • (E₁ ω + m • E₂ ω) := h₂.trans (funext fun ω => by
    rw [nsmul_eq_mul, nsmul_eq_mul, hw, ZMod.natCast_zmod_val]
    ring)
  rw [e₁, e₂, hq.scaleParameter h hG u hSmulImage.of_pair_left, box_comm (q fun ω => E₁ ω + m • E₂ ω),
    Le.shift_nsmul (up.1.eqv.smul ϱ) hq.symmetric2.eqv
      ((O.lift_smul_up h hG ϱ).mono h hG hq le_rfl fun _ _ => zero_le) _ hW,
    up.2.2.2.1 w E₂ hE.snd, box_comm (ϱ • G.up (j + 1) E₂)]
  exact hq.box_add_nsmul_of_reduced_shear h hG (O.lift_smul_up h hG ϱ) le_rfl m (by rw [hm', zero_smul, add_zero]) hE
theorem Lift.box_up_eq_shifted_step_of_unit_matrix (hq : O.Lift ϱ γ q) {E₁ E₂} (hE : Uniform2 (pair2 E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) (hg : IsUnit g) (s : OnePoint (ZMod p))
    (hs : match s with
      | OnePoint.infty => slotCompression p 0 (g 0 0) = 0
      | (s : ZMod p) => slotCompression p 0 (g 0 1) = s * slotCompression p 0 (g 0 0)) :
    q (ratio_scalar_descends (g 0) ![E₁, E₂]) ⊞₂ ϱ • G.up (j + 1) (ratio_scalar_descends (g 1) ![E₁, E₂]) =
      component2 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ s := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hd := (Matrix.isUnit_iff_isUnit_det (A := g)).1 hg
  rw [Matrix.det_fin_two] at hd
  rw [linear_combination_fin_two, linear_combination_fin_two]
  cases s using OnePoint.rec with
  | infty =>
    exact hq.box_up_invariant_under_triangular_mod_p h hG E₂ E₁ (g 0 1) (g 0 0) (g 1 1) (g 1 0) hE.swap hs
      (by convert hd.neg using 1; ring) (funext fun ω => by ring) (funext fun ω => by ring)
  | coe s =>
    refine hq.box_up_invariant_under_triangular_mod_p h hG (fun ω => E₁ ω + (s.val : ZMod (p ^ (j + 1))) * E₂ ω) E₂ (g 0 0)
      (g 0 1 - s.val * g 0 0) (g 1 0) (g 1 1 - s.val * g 1 0) (hE.pair_add_comp_left (s.val * ·)) ?_
      (by convert hd using 1; ring) (funext fun ω => by ring) (funext fun ω => by ring)
    rw [slot_compression_zero_eq_val_cast2, map_sub, map_mul, map_natCast, ZMod.natCast_zmod_val, ← slot_compression_zero_eq_val_cast2,
      ← slot_compression_zero_eq_val_cast2]
    exact sub_eq_zero.2 hs
set_option linter.unusedSectionVars false in
theorem Lift.has_gaussian_moments_of_nondegenerate (hq : O.Lift ϱ γ q) (hq' : O.Lift secondWeight γ' q') {L L'} (hL : Uniform2 (pair2 L L')) :
    HasGaussianMoments (q L) ∧ HasGaussianMoments (q L ⊞₂ q' L') := by
  have hp : 3 ≤ p := by have := h.hSevenLeP4; omega
  set tracePair := ![degreeWeight η l j ϱ γ, degreeWeight η l j secondWeight γ']
  have hγ : ∀ α i, isAdmissibleWeight p (tracePair α i) :=
    Fin.forall_fin_two.2 ⟨is_admissible_weight_degree_weight hq.weight3, is_admissible_weight_degree_weight hq'.weight3⟩
  refine ⟨(ControlledApprox.slotCompression hL.of_pair_left hp (hγ 0) (hq.controlled_approx_of_same_point L hL.of_pair_left)).2, ?_⟩
  have xs : ∀ α, ControlledApprox (prefixPartitionSum W (j + 1) (![L, L'] α)) (![q L, q' L'] α)
      (digitWeightedSum D (j + 1) (tracePair α) (![L, L'] α)) :=
    Fin.forall_fin_two.2 ⟨hq.controlled_approx_of_same_point L hL.of_pair_left, hq'.controlled_approx_of_same_point L' hL.snd⟩
  have fx : ∀ α, Invariant2 (![L, L'] α) (![q L, q' L'] α) :=
    Fin.forall_fin_two.2 ⟨hq.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hL.of_pair_left, hq'.symmetric2.eqv.perm_apply_eq_of_fixes_torsion hL.snd⟩
  have one : ∀ α, ratio_scalar_descends ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] =
      ![L, L'] α := fun α => funext fun ω => by simp [ratio_scalar_descends, Matrix.one_apply]
  have hIdentityRowAction : ∀ α i, digitLinearCombination i ((1 : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1)))) α) ![L, L'] =
      slotCompression p i ∘ ![L, L'] α := fun α i => funext fun ω => by
    simp [digitLinearCombination, ratio_scalar_descends, Matrix.one_apply, apply_ite (slotCompression p 0), slot_compression_zero_eq_val_cast2]
  have controlled_approx_of_same_point := chart2 (D := D) hL.fin_two_of_pair 1 isUnit_one tracePair hγ ![q L, q' L']
    (fun α => by rw [one]; exact fx α) (fun α => by rw [one]; exact xs α) hp
  simp only [hIdentityRowAction] at controlled_approx_of_same_point
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat (E := fun a : Fin 2 × Fin (j + 1) => slotCompression p a.2 ∘ ![L, L'] a.1)
    hL.pair_digits
  have sub := D.has_gaussian_moments_of_nondegenerate hp (E := fun a : Fin 2 × Fin (j + 1) => slotCompression p a.2 ∘ ![L, L'] a.1)
    hL.pair_digits (fun a => tracePair a.1 a.2) fun a => hγ _ _
  rw [flat.finsetBoxSum_prod fun a => mem _ a (hγ _ _)] at sub
  rw [finsetBoxSum_congr fun α _ => flat.finsetBoxSum_range fun i hi => mem _ (α, ⟨i, hi⟩) (hγ α i),
    finset_box_sum_of_subset_pair (zero_ne_one (α := Fin 2)) (fun α _ => by fin_cases α <;> simp)
      (by simp)] at controlled_approx_of_same_point
  rw [HasGaussianMoments] at sub ⊢
  rwa [← controlled_approx_of_same_point.extendedGroupLaw.1, ← controlled_approx_of_same_point.extendedGroupLaw.2.1] at sub
end GrowthLiftData

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
