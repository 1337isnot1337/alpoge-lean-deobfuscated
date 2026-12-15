/- Reading edition
Relates weighted supports of projective pencil forms to a standard family, shows shear
matrices are invertible and preserve digit structure, and combines controlled
approximations for sheared pairs.
-/

module

public import P.AuxiliaryBounds.B.BoxSumControlledApproximation

public import P.PrimeCoordinates.F.FibreInterpolationOverPrimeProjectiveLine

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Locality
export _root_.AuxiliaryTheory.PrimeCoordinates.Locality (same_law_of_nondegenerate)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Locality
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (cone_sum_fin_two fibre_interp_empty fibre_interp_eq_of_zero_elsewhere nondegenerate_shear)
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

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} [W.IsDense]

private theorem pencil_line_basis_ne_zero (v : OnePoint (ZMod p)) : pencilLine p (e p 0) (e p 1) v ≠ 0 := by
  intro h
  induction v using OnePoint.rec <;> simpa [pencilLine, e] using congrArg (fun f : CoordSpace p => (f 0, f 1)) h

private theorem projective_form_eq_triple_form_pencil_line (v : OnePoint (ZMod p)) : projectiveForm (tripleForm p (.refl ℕ) (e p 0))
    (tripleForm p (.refl ℕ) (e p 1)) v = tripleForm p (.refl ℕ) (pencilLine p (e p 0) (e p 1) v) := by
  induction v using OnePoint.rec <;> funext ω <;> simp [projectiveForm, pencilLine, linear_form_add, linear_form_smul]

omit [W.IsDense] in
private theorem exists_renaming_projective_support (D : WeightedSupportData W) {a b : SampleDomain → ZMod p} (h : Uniform2 (pair2 a b)) :
    ∃ g : RenamingGroup, ∀ γ, isAdmissibleWeight p γ → ∀ v, D.digitCone γ (projectiveForm a b v) =
      g • (D.B (.refl ℕ)).F γ (pencilLine p (e p 0) (e p 1) v) := by
  have h0 := Admissibility.nondegenerate_pair_linear_forms (ι := .refl ℕ) (Admissibility.linearIndependent_pair_basisVectors (p := p))
  obtain ⟨g, ha, hb⟩ :=
    Locality.conj_pair h0.1 h.1 (Locality.same_law_of_nondegenerate h0 h)
  refine ⟨g, fun γ hγ v => ?_⟩
  rw [D.link _ _ _ hγ (pencil_line_basis_ne_zero v),
    D.eqv γ hγ g _ (Admissibility.nondegenerate_tripleForm2 (pencil_line_basis_ne_zero v)), ← projective_form_eq_triple_form_pencil_line v, ← ha, ← hb]
  induction v using OnePoint.rec <;> rfl

private theorem refl_family_of_globally_fixed (D : WeightedSupportData W) {u : W.M.F} (hu : GloballyFixed u) :
    (D.B (.refl ℕ)).isCancelledAll u := by
  refine (D.B _).cancelled_of_gram_nonneg (fun d hd => ?_) fun φ hφ => ?_
  · have hf := Admissibility.nondegenerate_tripleForm2 (ι := .refl ℕ) hd
    rw [D.link _ 1 d Admissibility.admissible_one hd, inner_comm, ((D.symmetric2 Admissibility.admissible_one).outputNode _ hf).gram_eq_zero_of_finite_support
      (((D.eqv 1 Admissibility.admissible_one).perm_apply_eq_of_fixes_torsion hf).finitely_supported hf.1) hu]
  · obtain ⟨n, hn⟩ := (Admissibility.eventually_supportedIn_range_of_admissible hφ).exists
    rw [show (D.B _).H 1 φ = Admissibility.hyperplaneElement2 W (.refl ℕ) (Finset.range n) φ from
      D.hyperplane_eq _ φ n (Admissibility.supportedIn_range_iff.1 hn) hφ.1, inner_comm,
      (Admissibility.inFixedPolar_hyperplaneElement _ φ).gram_eq_zero_of_finite_support ⟨_, Admissibility.supportedOn_hyperplaneElement _ φ⟩ hu]

section SaturatedFiltration

variable (D : WeightedSupportData W) {e e' : SampleDomain → ZMod p} {γ γ' : ℝ → ℝ≥0}

variable (he : Uniform2 (pair2 e e')) (hγ : isAdmissibleWeight p γ) (C : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p))

include he hγ

theorem norm_sq_fibre_interp_eq_integral : norm2 (fibreInterp p C (fun v => D.digitCone γ (projectiveForm e e' v)) s) ^ 2 =
    ∫ μ, (exists_integrand_fibre_interp_norm_sq C).choose μ (γ μ) ∂D.m := by
  obtain ⟨g, hg⟩ := exists_renaming_projective_support D he
  simp only [hg γ hγ, ← smul_fibre_interp]
  rw [← inner_self, inner_smul_smul2, inner_self, ← D.dimension_eq (.refl ℕ)]
  exact (exists_integrand_fibre_interp_norm_sq C).choose_spec.2.2 _ _ _ _ Admissibility.linearIndependent_pair_basisVectors γ hγ s

theorem fibre_interp_add_disjoint_weights (hγ' : isAdmissibleWeight p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    fibreInterp p C (fun v => D.digitCone (γ + γ') (projectiveForm e e' v)) s =
      fibreInterp p C (fun v => D.digitCone γ (projectiveForm e e' v)) s ⊞₂
        fibreInterp p C (fun v => D.digitCone γ' (projectiveForm e e' v)) s := by
  obtain ⟨g, hg⟩ := exists_renaming_projective_support D he
  simp only [hg _ hγ, hg _ hγ', hg _ (hγ.add hγ'), ← smul_fibre_interp]
  rw [(D.B _).fibre_interp_add_weights_of_disjoint Admissibility.linearIndependent_pair_basisVectors hγ hγ' h0, smul_box2]

theorem in_fixed_polar_fibre_interp_support : InFixedPolar (fibreInterp p C (fun v => D.digitCone γ (projectiveForm e e' v)) s) := by
  classical
  obtain ⟨g, hg⟩ := exists_renaming_projective_support D he
  simp only [hg γ hγ, ← smul_fibre_interp]
  refine InFixedPolar.g (fun u hu => ?_) g
  rcases C.eq_empty_or_nonempty with rfl | ⟨a, hC⟩
  · rw [fibre_interp_empty, gram_zero_left4]
  have h := ((D.B _).fibre_interp_add_of_fixed Admissibility.linearIndependent_pair_basisVectors hγ C (fun v => if v = a then u else 0)
    (fun v _ => by split_ifs; exacts [refl_family_of_globally_fixed D hu, (D.B _).isFibreClosedCone_cancelled.cone.zero]) s).2
  rw [fibre_interp_eq_of_zero_elsewhere hC (fun v _ hWitness => ite_eq_right_iff.2 fun h => absurd h hWitness),
    ite_eq_left_iff.2 fun h => absurd rfl h] at h
  exact h.le

omit [W.IsDense] in
theorem fixed_weighted_support_projective_form (v : OnePoint (ZMod p)) : Invariant2 (pair2 e e') (D.digitCone γ (projectiveForm e e' v)) :=
  ((D.eqv γ hγ).perm_apply_eq_of_fixes_torsion ((nondegenerate_shear he v).1.comp (uniform_fibers_surjective_add_hom (AddMonoidHom.fst (ZMod p) (ZMod p))
    Prod.fst_surjective))).mono fun ω ω' h => congrArg Prod.fst ((nondegenerate_shear he v).2.1 ω ω' h)

omit [W.IsDense] in
theorem fixed_by_stabilizer_fibre_interp_support : Invariant2 (pair2 e e') (fibreInterp p C (fun v => D.digitCone γ (projectiveForm e e' v)) s) :=
  (is_fibre_closed_subcone_fixed_by_stabilizer (pair2 e e')).fib C _ s fun v _ => fixed_weighted_support_projective_form D he hγ v

theorem weighted_support_projective_pair :
    D.digitCone γ (projectiveForm e e' s) ⊞₂ D.digitCone γ (projectiveCompanion e e' s) = D.digitCone γ e ⊞₂ D.digitCone γ e' := by
  obtain ⟨g, hg⟩ := exists_renaming_projective_support D he
  have hWitness := hg γ hγ
  induction s using OnePoint.rec with
  | infty => exact box_comm _ _
  | coe t =>
    have h₀ : D.digitCone γ e = _ := (funext fun ω => by simp [projectiveForm] :
      projectiveForm e e' ((0 : ZMod p) : OnePoint (ZMod p)) = e) ▸ hWitness ((0 : ZMod p) : OnePoint (ZMod p))
    rw [hWitness, show D.digitCone γ (projectiveCompanion e e' (t : OnePoint (ZMod p))) = _ from hWitness OnePoint.infty, h₀,
      show D.digitCone γ e' = _ from hWitness OnePoint.infty, ← smul_box2, ← smul_box2]
    congr 1
    rcases eq_or_ne t 0 with rfl | ht
    · rfl
    have hind : LinearIndependent (ZMod p) ![PrimeCoordinates.e p 0, t • PrimeCoordinates.e p 1] :=
      LinearIndependent.pair_iff.2 fun a b hab => by
        simpa [ht] using LinearIndependent.pair_iff.1 (Admissibility.linearIndependent_pair_basisVectors (p := p)) a (b * t)
          (by rwa [mul_smul])
    simp only [pencilLine]
    rw [← (D.B _).F_smul_digit hγ ht (PrimeCoordinates.e p 1), (D.B _).F_add_box_eq hγ hind, zero_smul, add_zero]

end SaturatedFiltration

section Frames

variable {n : ℕ}

omit [W.IsDense] in
theorem IsDigitSupportFlat.weighted_digit_sums_mem {D : WeightedSupportData W} {E₁ E₂ : SampleDomain → ZMod (p ^ n)} {𝒦 : Set W.M.F}
    (h : IsDigitSupportFlat D ![E₁, E₂] 𝒦) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, isAdmissibleWeight p (γ i)) :
    PrimeCoordinates.digitWeightedSum D n γ E₁ ∈ 𝒦 ∧ PrimeCoordinates.digitWeightedSum D n γ E₂ ∈ 𝒦 :=
  ⟨h.digitWeightedSum hγ 0, h.digitWeightedSum hγ 1⟩

def projectiveMatrix (R : Type) [CommRing R] : OnePoint (ZMod p) → Matrix (Fin 2) (Fin 2) R
  | OnePoint.infty => !![0, 1; 1, 0]
  | (s : ZMod p) => !![1, s.val; 0, 1]

def digitwiseProjectiveForm (E₁ E₂ : SampleDomain → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : SampleDomain → ZMod (p ^ n) :=
  digitwiseLinearCombination (projectiveMatrix _ s 0) ![E₁, E₂]

omit [Fact p.Prime] in
theorem is_unit_projective_matrix (R : Type) [CommRing R] (s : OnePoint (ZMod p)) :
    IsUnit (projectiveMatrix R s) := by
  rw [Matrix.isUnit_iff_isUnit_det]; cases s <;> simp [projectiveMatrix]

omit [Fact p.Prime] in
theorem projective_matrix_row_combinations {R : Type} [CommRing R] (E₁ E₂ : SampleDomain → R) (s : OnePoint (ZMod p)) :
    ratio_scalar_descends (projectiveMatrix R s 0) ![E₁, E₂] = projectiveForm E₁ E₂ s ∧
      ratio_scalar_descends (projectiveMatrix R s 1) ![E₁, E₂] = projectiveCompanion E₁ E₂ s := by
  cases s <;> constructor <;> funext ω <;> simp [ratio_scalar_descends, projectiveMatrix, projectiveForm, projectiveCompanion]

variable (E₁ E₂ : SampleDomain → ZMod (p ^ (n + 1))) (s : OnePoint (ZMod p))

theorem slot_compression_digitwise_projective_form {i : ℕ} (hi : i < n + 1) :
    slotCompression p i ∘ digitwiseProjectiveForm E₁ E₂ s = projectiveForm (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) s := by
  rw [digitwiseProjectiveForm, slot_compression_digitwise_linear_combination _ _ hi]
  funext ω
  cases s with
  | infty => simp [digitLinearCombination, ratio_scalar_descends, projectiveMatrix, projectiveForm, slot_compression_zero_eq_cast2]
  | coe x =>
    simp [digitLinearCombination, ratio_scalar_descends, projectiveMatrix, projectiveForm, slot_compression_zero_eq_cast2]
    left
    rw [ZMod.cast_eq_val x, ZMod.cast_eq_val, ZMod.val_natCast, Nat.mod_eq_of_lt,
      ZMod.natCast_zmod_val]
    exact (ZMod.val_lt x).trans_le (Nat.le_self_pow (by omega) p)

omit [Fact p.Prime] in
theorem slot_compression_projective_companion (i : ℕ) :
    slotCompression p i ∘ projectiveCompanion E₁ E₂ s = projectiveCompanion (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂) s := by
  cases s <;> rfl

private theorem digitwise_combination_eq_projective_companion : digitwiseLinearCombination (projectiveMatrix _ s 1) ![E₁, E₂] = projectiveCompanion E₁ E₂ s := by
  funext ω
  refine (digits_bijective (p := p) (n + 1)).1 (funext fun k => ?_)
  have h := congrFun (slot_compression_digitwise_linear_combination (projectiveMatrix _ s 1) ![E₁, E₂] k.2) ω
  simp only [Function.comp_apply] at h ⊢
  rw [h]
  cases s <;> simp [digitLinearCombination, ratio_scalar_descends, projectiveMatrix, projectiveCompanion, slot_compression_zero_eq_cast2]

theorem same_residue_partitions_projective_pair : SamePrefixFibres ![E₁, E₂] ![digitwiseProjectiveForm E₁ E₂ s, projectiveCompanion E₁ E₂ s] := by
  convert same_prefix_fibres_digitwise_matrix ![E₁, E₂] (is_unit_projective_matrix _ s) using 1
  funext α
  fin_cases α
  exacts [rfl, (digitwise_combination_eq_projective_companion E₁ E₂ s).symm]

variable {E₁ E₂} {D : WeightedSupportData W} (hE : Uniform2 (pair2 E₁ E₂))

include hE

theorem nondegenerate_digitwise_projective_pair : Uniform2 (pair2 (digitwiseProjectiveForm E₁ E₂ s) (projectiveCompanion E₁ E₂ s)) :=
  nondegenerate_fin_two_iff_pair.1 ((same_residue_partitions_projective_pair E₁ E₂ s).exists_uniform_multiplier_of_lifts (nondegenerate_fin_two_iff_pair.2 hE))

theorem nondegenerate_digit_comp2 {i : ℕ} (hi : i < n + 1) : Uniform2 (pair2 (slotCompression p i ∘ E₁) (slotCompression p i ∘ E₂)) :=
  (nondegenerate_digit_family (nondegenerate_fin_two_iff_pair.2 hE)).comp (uniform_fibers_surjective_add_hom
    ((Pi.evalAddMonoidHom (fun _ : Fin 2 × Fin (n + 1) => ZMod p) (0, ⟨i, hi⟩)).prod
      (Pi.evalAddMonoidHom (fun _ : Fin 2 × Fin (n + 1) => ZMod p) (1, ⟨i, hi⟩)))
    fun values => ⟨fun a => if a.1 = 0 then values.1 else values.2, by simp⟩)

theorem controlled_approx_projective_pair (hp : 3 ≤ p) {γ γ' : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, isAdmissibleWeight p (γ i))
    (hγ' : ∀ i, isAdmissibleWeight p (γ' i)) {x y : W.M.F} (hx : Invariant2 (projectiveForm E₁ E₂ s) x)
    (hy : Invariant2 (projectiveCompanion E₁ E₂ s) y)
    (hxPolar : ControlledApprox (prefixPartitionSum W _ (projectiveForm E₁ E₂ s)) x (digitWeightedSum D _ γ (projectiveForm E₁ E₂ s)))
    (ny : ControlledApprox (prefixPartitionSum W _ (projectiveCompanion E₁ E₂ s)) y (digitWeightedSum D _ γ' (projectiveCompanion E₁ E₂ s))) :
    ControlledApprox (familyResidueSum W _ ![E₁, E₂]) (x ⊞₂ y)
      (digitWeightedSum D _ γ (digitwiseProjectiveForm E₁ E₂ s) ⊞₂ digitWeightedSum D _ γ' (projectiveCompanion E₁ E₂ s)) := by
  have hl := projective_matrix_row_combinations E₁ E₂ s
  simpa only [cone_sum_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    digitwise_combination_eq_projective_companion, digitwiseProjectiveForm] using controlled_approx_digitwise_matrix_sum (D := D) (nondegenerate_fin_two_iff_pair.2 hE)
      (is_unit_projective_matrix _ s) (γ := ![γ, γ']) (Fin.forall_fin_two.2 ⟨hγ, hγ'⟩) (x := ![x, y])
      (Fin.forall_fin_two.2 ⟨hl.1 ▸ hx, hl.2 ▸ hy⟩) (Fin.forall_fin_two.2 ⟨hl.1 ▸ hxPolar, hl.2 ▸ ny⟩) hp

theorem weighted_digit_sum_projective_pair {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, isAdmissibleWeight p (δ i)) :
    digitWeightedSum D _ δ (digitwiseProjectiveForm E₁ E₂ s) ⊞₂ digitWeightedSum D _ δ (projectiveCompanion E₁ E₂ s) =
      digitWeightedSum D _ δ E₁ ⊞₂ digitWeightedSum D _ δ E₂ := by
  obtain ⟨K₁, h₁⟩ := exists_digit_support_flat D (nondegenerate_fin_two_iff_pair.2 hE)
  obtain ⟨K₂, h₂⟩ := exists_digit_support_flat D (nondegenerate_fin_two_iff_pair.2 (nondegenerate_digitwise_projective_pair s hE))
  have hb {F K} (h : IsDigitSupportFlat D F K) (a : Fin 2) (i) (hi : i ∈ Finset.range (n + 1)) :
      D.digitCone (δ i) (slotCompression p i ∘ F a) ∈ K := h.digitCone (hδ i) a i (Finset.mem_range.1 hi)
  refine (h₂.flat.finsetBoxSum_box (hb h₂ 0) (hb h₂ 1)).symm.trans
    ((finsetBoxSum_congr fun i hi => ?_).trans (h₁.flat.finsetBoxSum_box (hb h₁ 0) (hb h₁ 1)))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [slot_compression_digitwise_projective_form E₁ E₂ s (Finset.mem_range.1 hi), slot_compression_projective_companion]
  exact weighted_support_projective_pair D (nondegenerate_digit_comp2 hE (Finset.mem_range.1 hi)) (hδ i) s

end Frames

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
