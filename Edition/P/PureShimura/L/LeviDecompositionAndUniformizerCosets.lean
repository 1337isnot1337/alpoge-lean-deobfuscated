/- Reading edition
Defines a Levi decomposition property for invertible leading minors, proves Bruhat type
decompositions over local rings and subrings, and studies torus elements built from
uniformizer powers and their cosets.
-/

import P.PureShimura.I.IwasawaDecompositionOverValuationRings
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R] {Λ : AuxVar2 l} {A : Subring R} {Ψ PsiSub : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : SquareMatrix n R}

open IsLocalRing
variable (H Λ R) in
def leviDecompProperty : Prop := ∀ ν, ∀ g ∈ G H Λ (⊤ : Subring R), IsUnit (lead H ν g) →
  ∃ u ∈ Upper H Λ (⊤ : Subring R) (-ν), ∃ u' ∈ Upper H Λ (⊤ : Subring R) ν, ∃ m ∈ G H (hPrimeCase Λ ν) (⊤ : Subring R), g = u * m * u'
theorem withinBounds_top_of_factorial {c : ℕ} (h : IsUnit (c.factorial : R)) : withinBounds c (⊤ : Subring R) := let ⟨b, hb⟩ := h.exists_left_inv; ⟨b, trivial, hb⟩
theorem factorial_le_tensorPow {c c' : ℕ} (h : c ≤ c') (u : IsUnit (c'.factorial : R)) : IsUnit (c.factorial : R) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial h)) u
theorem exists_factorial_threshold_local (hundred_le_lam : boundedCommonFieldExtension) (σ : Std H) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (R : Type) [CommRing R] [IsLocalRing R],
    IsUnit (c.factorial : R) → AdmissibleRing H R ∧ ∀ Λ, leviDecompProperty H R Λ := by
  obtain ⟨c1, h1⟩ := exists_factorial_threshold σ
  obtain ⟨c2, -, h2⟩ := hundred_le_lam n l H σ
  refine ⟨c1 + c2, fun c hc R _ _ u => ?_⟩
  have γ := h1 c (by omega) R u
  refine ⟨γ, fun Λ ν g hg => (h2 Λ R (withinBounds_top_of_factorial (factorial_le_tensorPow (by omega) u)) ν g ⟨?_, isHomogeneous_of_mem γ.toTaggedIndex hg⟩).2 inferInstance hg⟩
  obtain ⟨g', -, e⟩ := G_le_units γ.toTaggedIndex hg
  exact ⟨⟨g, g', e, mul_eq_one_comm.1 e⟩, rfl⟩
theorem isUnit_lead [IsLocalRing R] (e : g * g' = 1) (h : ∀ a b, (H.wt a - H.wt b) ⬝ᵥ ν < 0 → ¬IsUnit (g a b)) : IsUnit (lead H ν g) := by
  have d := twoBlockTriangular_det ((residue R).mapMatrix g) (fun a => 0 ≤ H.wt a ⬝ᵥ ν) fun a p b q =>
    (residue_eq_zero_iff _).2 (h a b (by
      have p' : ¬0 ≤ H.wt a ⬝ᵥ ν := p
      have q' : 0 ≤ H.wt b ⬝ᵥ ν := q
      rw [sub_dotProduct]; omega))
  have u : IsUnit ((residue R).mapMatrix g).det := by rw [← RingHom.map_det]; exact (isUnit_det_of_right_inverse e).map _
  rw [d] at u
  refine (residue_ne_zero_iff_isUnit _).1 ?_
  rw [lead, RingHom.map_det]
  exact (isUnit_of_mul_isUnit_left u).ne_zero
theorem upper_entry_eq_zero (γ : TaggedIndex H R) (h : g ∈ Upper H Λ ⊤ ν) {a b} (e : a ≠ b) (f : (H.wt a - H.wt b) ⬝ᵥ ν ≤ 0) : g a b = 0 := by
  have := ((mem_upper_iff_homogeneous γ).1 h).2 a b fun z => f.not_gt z.2
  rwa [Matrix.sub_apply, one_apply_ne e, sub_zero] at this
theorem upper_mem_top (h : g ∈ Upper H Λ A ν) : g ∈ Upper H Λ ⊤ ν :=
  unipotent_induction (P := (· ∈ Upper H Λ ⊤ ν)) (one_mem _) (fun _ _ b _ _ => rootElt_mem_upper b.1 b.2 trivial) (fun _ _ => mul_mem) h
theorem mem_kernel_lattice_iff {v} : v ∈ hPrimeCase Λ ν ↔ v ∈ Λ ∧ v ⬝ᵥ ν = 0 := Iff.rfl
theorem mem_torus_of_mem_centralizer_group (r : IsRegularCoweight H Λ ν) (h : g ∈ G H (hPrimeCase Λ ν) A) : g ∈ T H A :=
  G_induction (Λ := hPrimeCase Λ ν) (P := (· ∈ T H A)) (fun u a => mem_torus_iff.2 ⟨u, a, rfl⟩)
    (fun i a b _ _ => (r i a (mem_kernel_lattice_iff.1 b).1 (mem_kernel_lattice_iff.1 b).2).elim) (fun _ _ => mul_mem) h
theorem AdmissibleRing.exists_bruhat_decomp_local [IsLocalRing R] (γ : AdmissibleRing H R) (hundred_le_lam : leviDecompProperty H R Λ) (hμ : IsRegularCoweight H Λ μ) (hν : IsRegularCoweight H Λ ν) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ Upper H Λ ⊤ μ, ∃ s ∈ weylRepresentativeSet H Λ ⊤, ∃ v ∈ Upper H Λ ⊤ (-ν), ∃ t ∈ T H ⊤, ∃ v' ∈ Upper H Λ ⊤ ν, g = u * s * (v * t * v') := by
  obtain ⟨u, a, s, b, y, ⟨theta_mem_projective_cone, y2⟩, rfl⟩ := γ.exists_bruhat_factor_into_set hμ hν (J := {y | y ∈ G H Λ ⊤ ∧ (residue R).mapMatrix y ∈ Upper H Λ ⊤ ν})
    ⟨one_mem _, by rw [map_one]; exact one_mem _⟩ (fun i a p q r y hy => ⟨mul_mem (rootElt_mem_G p q trivial) hy.1, by
      rw [map_mul, mapMatrix_root _ γ.two]
      refine r.elim (fun r => mul_mem (rootElt_mem_upper q r trivial) hy.2) fun r => ?_
      rw [(residue_eq_zero_iff _).2 r, rootElt_zero, one_mul]; exact hy.2⟩) hg
  obtain ⟨y', -, e⟩ := G_le_units γ.toTaggedIndex theta_mem_projective_cone
  obtain ⟨v, v1, v', v2, t, t1, rfl⟩ := hundred_le_lam ν y theta_mem_projective_cone (isUnit_lead e fun a b f => (residue_eq_zero_iff _).1
    (upper_entry_eq_zero (γ.map (residue R)).toTaggedIndex y2 (fun z => by simp [z] at f) f.le))
  exact ⟨u, a, s, b, v, v1, t, mem_torus_of_mem_centralizer_group hν t1, v', v2, rfl⟩
section
variable (h2 : IsUnit (2 : A)) {M : SquareMatrix n A}
include h2
theorem upper_subtype_map_mem (h : M ∈ Upper H Λ ⊤ ν) : A.subtype.mapMatrix M ∈ Upper H Λ A ν := (unipotent_map_subtype A h2 _).le ⟨M, h, rfl⟩
theorem map_mem_G2 (h : M ∈ G H Λ ⊤) : A.subtype.mapMatrix M ∈ G H Λ A := (exists_unit_preimage_of_mem_G A h2 _).le ⟨M, h, rfl⟩
theorem weyl_subtype_map_mem (h : M ∈ weylRepresentativeSet H Λ ⊤) : A.subtype.mapMatrix M ∈ weylRepresentativeSet H Λ A :=
  let ⟨a, w, b, c⟩ := h; ⟨map_mem_G2 h2 a, w, fun s t f => congrArg Subtype.val (b s t f), c⟩
theorem group_le_map (h : g ∈ G H Λ A) : ∃ M ∈ G H Λ (⊤ : Subring A), g = A.subtype.mapMatrix M :=
  let ⟨M, a, b⟩ := (exists_unit_preimage_of_mem_G A h2 Λ).ge h; ⟨M, a, b.symm⟩
end
section
variable [IsLocalRing A] (γ : AdmissibleRing H A) (hundred_le_lam : leviDecompProperty H A Λ)
include γ hundred_le_lam
theorem AdmissibleRing.exists_bruhat_decomp_subring (hμ : IsRegularCoweight H Λ μ) (hν : IsRegularCoweight H Λ ν) (hg : g ∈ G H Λ A) :
    ∃ u ∈ Upper H Λ A μ, ∃ s ∈ weylRepresentativeSet H Λ A, ∃ v ∈ Upper H Λ A (-ν), ∃ t ∈ T H A, ∃ v' ∈ Upper H Λ A ν, g = u * s * (v * t * v') := by
  obtain ⟨M, a, rfl⟩ := group_le_map γ.two hg
  obtain ⟨u, a1, s, a2, v, a3, t, hTIterate, v', hVPrimeIterate, rfl⟩ := γ.exists_bruhat_decomp_local hundred_le_lam hμ hν a
  exact ⟨_, upper_subtype_map_mem γ.two a1, _, weyl_subtype_map_mem γ.two a2, _, upper_subtype_map_mem γ.two a3, A.subtype.mapMatrix t, (torus_map_subtype A).le ⟨t, hTIterate, rfl⟩, _,
    upper_subtype_map_mem γ.two hVPrimeIterate, by simp only [map_mul]⟩
theorem AdmissibleRing.eq_of_mutual_pairing_two (hg : g ∈ G H Λ A) (h : ∀ a b, (H.wt a - H.wt b) ⬝ᵥ ν < 0 → ∀ r ∈ A, g a b * r ≠ 1) :
    ∃ u ∈ Upper H Λ A (-ν), ∃ m ∈ G H (hPrimeCase Λ ν) A, ∃ u' ∈ Upper H Λ A ν, g = u * m * u' := by
  obtain ⟨M, a, rfl⟩ := group_le_map γ.two hg
  obtain ⟨M', -, e⟩ := G_le_units γ.toTaggedIndex a
  obtain ⟨v, v1, v', v2, t, t1, rfl⟩ := hundred_le_lam ν M a (isUnit_lead e fun a b f z => let ⟨r, r1, r2⟩ := exists_right_inv_of_isUnit z; h a b f r r1 r2)
  exact ⟨_, upper_subtype_map_mem γ.two v1, _, map_mem_G2 γ.two t1, _, upper_subtype_map_mem γ.two v2, by simp only [map_mul]⟩
end

variable {ϖ : Rˣ} {r : ℤ}
theorem uniformizer_zpow_mem (h : ϖ.1 ∈ A) (hr : 0 ≤ r) : (ϖ ^ r).1 ∈ A := by
  lift r to ℕ using hr; rw [_root_.zpow_natCast, Units.val_pow_eq_pow_val]; exact pow_mem h _
theorem zpow_mem_iff_nonneg (h : ϖ.1 ∈ A) (h' : ϖ⁻¹.1 ∉ A) : (ϖ ^ r).1 ∈ A ↔ 0 ≤ r := ⟨fun a => by_contra fun f => h' (by
  have := mul_mem a (uniformizer_zpow_mem h (r := -r - 1) (by omega))
  rwa [← Units.val_mul, ← _root_.zpow_add, show r + (-r - 1) = -1 by ring, _root_.zpow_neg_one] at this), uniformizer_zpow_mem h⟩
theorem tensorPow_mul_neg (ν) (ϖ : Rˣ) : H.scale2 ν ϖ * H.scale2 (-ν) ϖ = 1 := by rw [tensorPow_add, add_neg_cancel]; simp [WeightedLieData.scale2]
theorem torusElt_mem_torus2 (ν) (ϖ : Rˣ) : H.scale2 ν ϖ ∈ T H (⊤ : Subring R) := tensorPow_eq_torusElt (H := H) ν ϖ ▸ torusElement_mem_torus _
theorem WittMultiIndex.scale2 {w : IntLatticeAut l} (h : WittMultiIndex H w g) (e : ∀ v, w v ⬝ᵥ μ = v ⬝ᵥ ν) (ϖ : Rˣ) : g * H.scale2 ν ϖ = H.scale2 μ ϖ * g := Matrix.ext fun a b => by
  rw [WeightedLieData.scale2, WeightedLieData.scale2, mul_diagonal, diagonal_mul]
  by_cases f : H.wt a = w (H.wt b)
  · rw [f, e, mul_comm]
  · rw [h a b f, zero_mul, mul_zero]
theorem commute_torusElt_of_orthogonal (h : g ∈ G H Λ A) (k : ∀ v ∈ Λ, v ⬝ᵥ ν = 0) (ϖ : Rˣ) : g * H.scale2 ν ϖ = H.scale2 ν ϖ * g := Matrix.ext fun a b => by
  rw [WeightedLieData.scale2, mul_diagonal, diagonal_mul]
  by_cases f : H.wt a - H.wt b ∈ Λ
  · rw [sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (k _ f)), mul_comm]
  · rw [mem_weightSpace_of_mem h a b f, zero_mul, mul_zero]
theorem exists_dual_of_addEquiv (w : IntLatticeAut l) (ν : Fin l → ℤ) : ∃ μ, ∀ v, w v ⬝ᵥ μ = v ⬝ᵥ ν := by
  refine ⟨fun k => w.symm (Pi.single k 1) ⬝ᵥ ν, fun v => ?_⟩
  conv_rhs => rw [← w.symm_apply_apply v, pi_eq_sum_univ' (w v), map_sum, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [map_zsmul, smul_dotProduct, smul_eq_mul]
variable (H Λ A) in
def SameCoset (a b : SquareMatrix n R) : Prop := ∃ k ∈ G H Λ A, a = b * k
variable {a b c : SquareMatrix n R}
theorem SameCoset.rfl : SameCoset H Λ A a a := ⟨1, one_mem _, (mul_one _).symm⟩
theorem SameCoset.of_eq2 (h : a = b) : SameCoset H Λ A a b := h ▸ .rfl
theorem SameCoset.trans (h : SameCoset H Λ A a b) (h' : SameCoset H Λ A b c) : SameCoset H Λ A a c :=
  let ⟨_, p, q⟩ := h; let ⟨_, p', q'⟩ := h'; ⟨_, mul_mem p' p, by rw [q, q', mul_assoc]⟩
theorem SameCoset.symm (h : SameCoset H Λ A a b) (γ : TaggedIndex H R) : SameCoset H Λ A b a :=
  let ⟨_, p, q⟩ := h; let ⟨k, p', q'⟩ := G_le_units γ p; ⟨k, p', by rw [q, mul_assoc, q', mul_one]⟩
theorem SameCoset.mul (h : SameCoset H Λ A a b) (c : SquareMatrix n R) : SameCoset H Λ A (c * a) (c * b) := let ⟨k, p, q⟩ := h; ⟨k, p, by rw [q, mul_assoc]⟩
theorem sameCoset_mul_tensorPow (h : ϖ.1 ∈ A) (hg : g ∈ U H A Ψ) (k : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Ψ → H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν ≤ 0) :
    SameCoset H Λ A (g * H.scale2 ν ϖ) (H.scale2 ν ϖ) := by
  obtain ⟨y, theta_mem_projective_cone, y2⟩ := exists_mul_comm_of_unipotent (g := H.scale2 (-ν) ϖ) (G H Λ A) (fun i p q s t => ⟨_, rootElt_mem_G p (k i p q).1 (mul_mem (uniformizer_zpow_mem h (by
    have := (k i p q).2; rw [dotProduct_neg]; omega)) t), torusElt_mul_rootElt _ _ i s⟩) hg
  exact ⟨y, theta_mem_projective_cone, by rw [← one_mul g, ← tensorPow_mul_neg (H := H) ν ϖ, mul_assoc _ _ g, y2, mul_assoc, mul_assoc, mul_eq_one_comm.1 (tensorPow_mul_neg ν ϖ), mul_one]⟩
theorem rightCoset_torus_mul_torusElt (hg : g ∈ T H A) : SameCoset H Λ A (g * H.scale2 ν ϖ) (H.scale2 ν ϖ) := ⟨g, T_le_G hg, (torus_weight_preserving hg).scale2 (fun _ => _root_.rfl) ϖ⟩
theorem AdmissibleRing.exists_weyl_rep_sl2 (γ : AdmissibleRing H A) (c : LocalPowers H i j m ν) (hm : IsUnit (m : A)) : ∃ b ∈ A, WittMultiIndex H (reflection3 _ ν c.two) (x H i 1 * x H j b * x H i 1) := by
  obtain ⟨p, hp, up⟩ := cellsFromWires γ.toTaggedIndex hm
  obtain ⟨r, r1, r2⟩ := exists_right_inv_of_isUnit up
  have hSubtypeMulEq : A.subtype p * r = 1 := r2
  exact ⟨-r, neg_mem r1, weyl_elt_permutes_by_reflection (γ.map A.subtype).toTaggedIndex c (p := A.subtype p)
    (by simpa only [map_mul, map_ofNat, map_intCast] using congrArg A.subtype hp) (by linear_combination -hSubtypeMulEq)⟩

end PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
