/- Reading edition
Shows integral upper and torus parts split from integral products, reduces non-integral
root elements via opposite roots and coweights, and concludes an Iwasawa decomposition g =
u·t·k over a valuation ring.
-/

import P.PureShimura.B.BruhatDecompositionViaMonomialElements
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R] {Λ : AuxVar2 l} {A : Subring R} {Ψ PsiSub : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : SquareMatrix n R}

theorem homogeneous_of_subtype_map {M : SquareMatrix n A} (h : harm H.L (A.subtype.mapMatrix M)) : harm H.L M := fun y => Matrix.ext fun a b => Subtype.ext (by
  have := partitionEntropy (h fun i => (y i : R)) a b
  simpa [Matrix.mul_apply, PureShimura2.ad, Matrix.sum_apply, mulVec, dotProduct] using this)
theorem upper_mem_of_entries_mem (γ : TaggedIndex H R) (γ' : TaggedIndex H A) (h : g ∈ Upper H Λ ⊤ ν) (e : ∀ a b, g a b ∈ A) : g ∈ Upper H Λ A ν := by
  obtain ⟨M, rfl⟩ : ∃ M : SquareMatrix n A, g = A.subtype.mapMatrix M := ⟨of fun a b => ⟨g a b, e a b⟩, rfl⟩
  obtain ⟨h1, h2⟩ := (mem_upper_iff_homogeneous γ).1 h
  refine (unipotent_map_subtype A γ'.two _).le ⟨M, (mem_upper_iff_homogeneous γ').2 ⟨homogeneous_of_subtype_map h1, fun a b f => Subtype.ext ?_⟩, rfl⟩
  have := h2 a b f
  rwa [← map_one A.subtype.mapMatrix, ← map_sub] at this
theorem upper_diag_eq_one (γ : TaggedIndex H R) (h : g ∈ Upper H Λ ⊤ ν) (a) : g a a = 1 := by
  simpa [HasIntegralGrading] using partitionEntropy (proj_mul_upper_mul_proj γ h (H.wt a)) a a
theorem mul_apply_mem (h : ∀ a b, g a b ∈ A) (h' : ∀ a b, g' a b ∈ A) (a b) : (g * g') a b ∈ A := by
  rw [Matrix.mul_apply]; exact sum_mem fun s _ => mul_mem (h _ _) (h' _ _)
theorem AdmissibleRing.upper_torus_integral_split (γ' : AdmissibleRing H A) {u t : SquareMatrix n R} (hu : u ∈ Upper H Λ ⊤ ν) (ht : t ∈ T H ⊤) (e : ∀ a b, (u * t) a b ∈ A) :
    u ∈ Upper H Λ A ν ∧ t ∈ T H A := by
  have γ := γ'.map A.subtype
  obtain ⟨v, -, rfl⟩ := mem_torus_iff.1 ht
  have h1 : torusElement2 H v ∈ T H A := γ.tor (torusElement_isHomogeneous v) (torusElement_mul_inv v) (diagonal_mem (Set.mem_singleton _) _) fun i => by
    simpa [torusElement2, upper_diag_eq_one γ.toTaggedIndex hu] using e i i
  obtain ⟨t', t1, t2⟩ := T_le_units h1
  refine ⟨upper_mem_of_entries_mem γ.toTaggedIndex γ'.toTaggedIndex hu fun a b => ?_, h1⟩
  rw [← mul_one u, ← t2, ← mul_assoc]
  exact mul_apply_mem e (G_entries_mem γ'.two (T_le_G (Λ := Λ) t1)) a b
theorem exists_right_inv_of_isUnit {z : A} (h : IsUnit z) : ∃ r ∈ A, (z : R) * r = 1 :=
  let ⟨r, hr⟩ := h.exists_right_inv; ⟨r, r.2, by simpa using congrArg Subtype.val hr⟩
section
variable {K : Type} [Field K] {O : ValuationSubring K} (γ' : AdmissibleRing H O.toSubring) {g : SquareMatrix n K}
include γ'
theorem AdmissibleRing.exists_root_decomposition_of_nonintegral (hi : H.wt i ≠ 0) (k1_2 : H.wt i ∈ Λ) (e : H.wt i + H.wt j = 0) (a : Kˣ) (ha : a.1 ∉ O) :
    ∃ m ρ b, LocalPowers H i j m ρ ∧ ∃ k ∈ G H Λ O.toSubring, x H i a.1 = x H j b * H.scale2 ρ a * k := by
  have γ := γ'.map O.toSubring.subtype
  have hInvMem : a⁻¹.1 ∈ O.toSubring := by rw [Units.val_inv_eq_inv_val]; exact (O.mem_or_inv_mem a.1).resolve_left ha
  have hj := wt_ne_zero_of_add_eq_zero e hi
  obtain ⟨m, ν, c, hm⟩ := γ'.coordStepRel_spec i j hi e
  obtain ⟨r, r1, r2⟩ := exists_right_inv_of_isUnit hm
  rw [SubringClass.coe_intCast] at r2
  obtain ⟨b, hbMem, hTwoAEq⟩ : ∃ b ∈ O.toSubring, 2 * a.1 = 2 + m * a.1 * b := ⟨2 * (1 - a⁻¹.1) * r,
    mul_mem (mul_mem (ofNat_mem _ 2) (sub_mem (one_mem _) hInvMem)) r1, by
      linear_combination (-2 * a.1 * (1 - a⁻¹.1)) * r2 + 2 * a.mul_inv⟩
  have := c.one2 γ.toTaggedIndex (IsUnit.of_mul_eq_one r r2) a.1 b a hTwoAEq
  rw [a.mul_inv] at this
  refine ⟨m, ν, b * a⁻¹.1, c, _, mul_mem (rootElt_mem_G hi k1_2 (one_mem _)) (rootElt_mem_G hj (mem_of_add_eq_zero e k1_2) (neg_mem hbMem)), ?_⟩
  rw [← mul_assoc, ← this, mul_assoc, root_mul_neg γ.toTaggedIndex hj, mul_one]
theorem AdmissibleRing.exists_decomp4 (hμ : IsRegularCoweight H Λ μ) (hg : g ∈ G H Λ ⊤) : ∃ u ∈ Upper H Λ ⊤ μ, ∃ t ∈ T H ⊤, ∃ k ∈ G H Λ O.toSubring, g = u * t * k := by
  have γ := γ'.map O.toSubring.subtype
  have := exists_decomposition3 γ.toTaggedIndex γ.standard_statement (Z := {z | ∃ t, ∃ k ∈ G H Λ O.toSubring, z = torusElement2 H t * k}) ?_ hμ
    ⟨1, 1, one_mem _, by rw [torusElement_one, one_mul]⟩ (by rintro t _ ⟨s, k, b, rfl⟩; exact ⟨t * s, k, b, by rw [← mul_assoc, torusElement_mul]⟩) hg
  · obtain ⟨u, a, _, ⟨t, k, b, rfl⟩, e⟩ := this
    exact ⟨u, a, _, torusElement_mem_torus t, k, b, e.trans (mul_assoc _ _ _).symm⟩
  rintro i j hi k1_2 e a _ ⟨t, k, hk, rfl⟩
  rw [← mul_assoc, root_elt_mul_torus]
  generalize (selectCoordinateBlock t (H.wt i))⁻¹.1 * a = a
  by_cases ha : a ∈ O
  · exact ⟨0, _, ⟨t, _, mul_mem (rootElt_mem_G hi k1_2 (show a ∈ O.toSubring from ha)) hk, rfl⟩, by rw [rootElt_zero, one_mul, mul_assoc]⟩
  obtain ⟨a, rfl⟩ : IsUnit a := isUnit_iff_ne_zero.2 fun z => ha (z ▸ zero_mem O)
  obtain ⟨m, ρ, b, -, k', k2, f⟩ := γ'.exists_root_decomposition_of_nonintegral hi k1_2 e a ha
  refine ⟨selectCoordinateBlock t (H.wt j) * b, _, ⟨t * fun s => a ^ ρ s, _, mul_mem k2 hk, rfl⟩, ?_⟩
  rw [← torusElement_mul, mul_assoc (torusElement2 H t) (torusElement2 H _), ← mul_assoc (x H j _), ← torus_mul_root_elt, f, tensorPow_eq_torusElt]
  simp only [mul_assoc]
theorem AdmissibleRing.int (hg : g ∈ G H Λ ⊤) (h : ∀ a b, g a b ∈ O) : g ∈ G H Λ O.toSubring := by
  obtain ⟨u, a, t, b, k, d, rfl⟩ := γ'.exists_decomp4 (ones_coweight_regular γ'.standard_statement) hg
  obtain ⟨k', k1_2, k2⟩ := G_le_units (γ'.map O.toSubring.subtype).toTaggedIndex d
  obtain ⟨p, q⟩ := γ'.upper_torus_integral_split a b fun s r => by
    rw [← mul_one (u * t), ← k2, ← mul_assoc]
    exact mul_apply_mem h (G_entries_mem γ'.two k1_2) s r
  exact mul_mem (mul_mem (upper_le_G p) (T_le_G q)) d
end

theorem iwasawa_decomposition : IwasawaDecomposition := fun n l H σ => by
  obtain ⟨c, hc⟩ := exists_factorial_threshold σ
  refine ⟨c + 1, by omega, fun Λ K _ O ok g hg => ?_⟩
  have γ' := hc _ (by omega) _ ok.scaleParameter
  exact ⟨γ'.int hg, γ'.exists_decomp4 (ones_coweight_regular σ) hg⟩

end PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
