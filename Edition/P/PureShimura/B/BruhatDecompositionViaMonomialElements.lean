/- Reading edition
Defines Weyl-admissible monomial group elements, proves their closure, inversion and
reflection factorizations using weight projections, and combines these to obtain a Bruhat
decomposition with finitely many monomial representatives.
-/

import P.PureShimura.R.RegularCoweightsAndWeylPermutations
import P.PureShimura.W.WeylMonoidReflectionTheory
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R] {Λ : AuxVar2 l} {A : Subring R} {Ψ PsiSub : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : SquareMatrix n R}

variable {w w' : IntLatticeAut l}
variable (H Λ) in
def IsInWeylGroup (w : IntLatticeAut l) : Prop := ∃ ω ∈ weylSubmonoid H Λ, ∀ v, w v = ω v
theorem IsInWeylGroup.one2 : IsInWeylGroup H Λ (.refl _) := ⟨1, one_mem _, fun _ => rfl⟩
theorem IsInWeylGroup.mul (h : IsInWeylGroup H Λ w) (h' : IsInWeylGroup H Λ w') : IsInWeylGroup H Λ (w'.trans w) :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, mul_mem a c, fun v => by rw [AddEquiv.trans_apply, b, d]; rfl⟩
theorem IsInWeylGroup.inv2 (h : IsInWeylGroup H Λ w) : IsInWeylGroup H Λ w.symm :=
  let ⟨_, a, b⟩ := h; let ⟨ω, c, d, _⟩ := weylMonoid_le_invertible a
  ⟨ω, c, fun v => w.symm_apply_eq.2 (by rw [b]; exact (LinearMap.congr_fun d v).symm)⟩
variable (H Λ A) in
def weylRepresentativeSet : Set (SquareMatrix n R) := {g | g ∈ G H Λ A ∧ ∃ w, WittMultiIndex H w g ∧ IsInWeylGroup H Λ w}
theorem weylRepresentativeSet.mul (h : g ∈ weylRepresentativeSet H Λ A) (h' : g' ∈ weylRepresentativeSet H Λ A) : g * g' ∈ weylRepresentativeSet H Λ A :=
  let ⟨a, _, b, b'⟩ := h; let ⟨c, _, d, d'⟩ := h'; ⟨mul_mem a c, _, b.mul d, b'.mul d'⟩
theorem weylRepresentativeSet.tor (h : g ∈ T H A) : g ∈ weylRepresentativeSet H Λ A := ⟨T_le_G h, _, torus_weight_preserving h, .one2⟩
theorem weylRepresentativeSet.inv2 (γ : TaggedIndex H R) (h : g ∈ weylRepresentativeSet H Λ A) : ∃ g' ∈ weylRepresentativeSet H Λ A, g * g' = 1 :=
  let ⟨a, _, b, b'⟩ := h; let ⟨g', c, d⟩ := G_le_units γ a; ⟨g', ⟨c, _, b.inv2 d, b'.inv2⟩, d⟩
theorem weylRepresentativeSet.N [Nontrivial R] (γ : TaggedIndex H R) (h : g ∈ weylRepresentativeSet H Λ A) : g ∈ N H Λ A :=
  let ⟨a, _, b, _⟩ := h; ⟨a, fun j hj => let ⟨i, e, _⟩ := b.ex γ a j; ⟨i, b.mapVector hj e⟩⟩
theorem cellsFromWires (γ : TaggedIndex H R) (hm : IsUnit (m : R)) : ∃ p : R, 2 * p = m ∧ IsUnit p :=
  ⟨Ring.inverse 2 * m, by rw [← mul_assoc, Ring.mul_inverse_cancel _ γ.two, one_mul], γ.two.ringInverse.mul hm⟩
theorem AdmissibleRing.exists_reflection_factorization (γ : AdmissibleRing H R) (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) (e : H.wt i + H.wt j = 0) : ∃ p : R, IsUnit p ∧ ∀ a ∈ A, ∀ b ∈ A,
    p * b * a = -1 → ∃ s ∈ weylRepresentativeSet H Λ A, x H i a = x H j (-b) * s * x H j (-b) := by
  have hj := wt_ne_zero_of_add_eq_zero e hi
  obtain ⟨m, ν, c, hm⟩ := γ.coordStepRel_spec j i hj ((add_comm _ _).trans e)
  obtain ⟨p, hp, up⟩ := cellsFromWires γ.toTaggedIndex hm
  refine ⟨p, up, fun a ha b hb f => ⟨_, ⟨mul_mem (mul_mem (rootElt_mem_G hj (mem_of_add_eq_zero e h) hb) (rootElt_mem_G hi h ha)) (rootElt_mem_G hj (mem_of_add_eq_zero e h) hb), _,
    weyl_elt_permutes_by_reflection γ.toTaggedIndex c hp f, _, reflection_mem_weylMonoid c (mem_of_add_eq_zero e h), fun _ => rfl⟩, ?_⟩⟩
  rw [mul_assoc, mul_assoc, root_mul_neg γ.toTaggedIndex hj, mul_one, ← mul_assoc, mul_eq_one_comm.1 (root_mul_neg γ.toTaggedIndex hj b), one_mul]
theorem WittMultiIndex.pass [Nontrivial R] (γ : TaggedIndex H R) (hg : g ∈ G H Λ A) (h : WittMultiIndex H w g) (hi : H.wt i ≠ 0) (k : H.wt i ∈ Λ) :
    ∃ i' c, H.wt i' = w.symm (H.wt i) ∧ H.wt i' ≠ 0 ∧ H.wt i' ∈ Λ ∧ ∀ a, x H i a * g = g * x H i' (c * a) := by
  obtain ⟨g', g1, e⟩ := G_le_units γ hg
  obtain ⟨i', e1, e2⟩ := (h.inv2 e).ex γ g1 i
  refine ⟨i', g' i' i, e1, e1 ▸ (map_ne_zero_iff _ w.symm.injective).2 hi, by simpa using add_mem e2 k, fun a => ?_⟩
  rw [← one_mul (x H i a), ← e, mul_assoc g, (h.inv2 e).conj (isHomogeneous_of_mem γ g1) hi e1, mul_assoc, mul_assoc, mul_eq_one_comm.1 e, mul_one]
theorem proj_mul_upper_mul_proj (γ : TaggedIndex H R) (h : g ∈ Upper H Λ ⊤ ν) (v) : HasIntegralGrading H R v * g * HasIntegralGrading H R v = HasIntegralGrading H R v := Matrix.ext fun a b => by
  rw [HasIntegralGrading, mul_diagonal, diagonal_mul, diagonal_apply]
  by_cases f : H.wt a = H.wt b
  · rw [sub_eq_zero.1 (show g a b - (1 : SquareMatrix n R) a b = 0 from ((mem_upper_iff_homogeneous γ).1 h).2 a b fun z => ne_zero_of_mem_level z (sub_eq_zero.2 f)), one_apply, ← f]
    split_ifs <;> simp
  · rw [if_neg fun z : a = b => f (by rw [z])]
    split_ifs with p q
    exacts [(f (p.trans q.symm)).elim, mul_zero _, by simp, by simp]
theorem weightProj_idem (v) : HasIntegralGrading H R v * HasIntegralGrading H R v = HasIntegralGrading H R v := by
  rw [HasIntegralGrading, diagonal_mul_diagonal]; congr 1; funext a; split_ifs <;> simp
theorem huSpec3 {P Q u u' : SquareMatrix n R} (h1 : g * Q = P * g * Q) (h2 : P * g' = g' * Q) (h3 : P * u * P = P) (h4 : Q * u' * Q = Q)
    (e : u * g = g' * u') : g * Q = g' * Q :=
  calc g * Q = P * u * P * g * Q := by rw [h3, ← h1]
    _ = P * u * (P * g * Q) := by simp only [mul_assoc]
    _ = P * (u * g) * Q := by rw [← h1]; simp only [mul_assoc]
    _ = g' * (Q * u' * Q) := by rw [e, ← mul_assoc, h2]; simp only [mul_assoc]
    _ = g' * Q := by rw [h4]
theorem AdmissibleRing.perm_apply_eq_of_fixes_torsion (γ : AdmissibleRing H R) (h : harm H.L g) (e : g * HasIntegralGrading H R 0 = HasIntegralGrading H R 0) : g ∈ TaggedSlotIndex H R {0} := fun a b f => by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 (show H.wt a - H.wt b ≠ 0 from f)
  obtain ⟨z, hz⟩ := γ.toTaggedIndex.tripleUltrafilter (ad_degree_commutator (Pi.single k 1))
  have z0 : HasIntegralGrading H R 0 *ᵥ z = z := funext fun s => by
    rw [HasIntegralGrading, mulVec_diagonal]
    split_ifs with p
    exacts [one_mul _, by rw [γ.toTaggedIndex.apply_eq_zero_of_ad_mem (S := {0}) (y := z) (hz ▸ degree_mem_weightZero _) p, mul_zero]]
  have hGFixesZ : g *ᵥ z = z := by rw [← z0, mulVec_mulVec, e]
  have := h z
  rw [hGFixesZ, ← hz] at this
  have := partitionEntropy this a b
  rw [degree4, mul_diagonal, diagonal_mul, dotProduct_single, dotProduct_single, mul_one, mul_one] at this
  exact (γ.sep a b k hk).mul_right_eq_zero.1 (by push_cast; linear_combination -this)
theorem WittMultiIndex.isActiveSlot (h : WittMultiIndex H w g) (v) : g * HasIntegralGrading H R v = HasIntegralGrading H R (w v) * g * HasIntegralGrading H R v := by rw [h.blockProjectionMatrix, mul_assoc, weightProj_idem]
theorem AdmissibleRing.target_matches (γ : AdmissibleRing H R) (hm : harm H.L g) (h0 : g * HasIntegralGrading H R 0 = HasIntegralGrading H R 0 * g * HasIntegralGrading H R 0) (hg : g' ∈ G H Λ A) (h : WittMultiIndex H w g')
    {u u'} (hu : u ∈ Upper H Λ ⊤ μ) (hu' : u' ∈ Upper H Λ ⊤ ν) (e : u * g = g' * u') : g = g' := by
  obtain ⟨s, s1, s2⟩ := G_le_units γ.toTaggedIndex hg
  have h1 := huSpec3 h0 (by simpa only [map_zero] using h.blockProjectionMatrix 0) (proj_mul_upper_mul_proj γ.toTaggedIndex hu 0) (proj_mul_upper_mul_proj γ.toTaggedIndex hu' 0) e
  have h2 := h.mul (weight_preserving_of_degree_zero (γ.perm_apply_eq_of_fixes_torsion ((isHomogeneous_of_mem γ.toTaggedIndex s1).mul hm) (by rw [mul_assoc, h1, ← mul_assoc, mul_eq_one_comm.1 s2, one_mul])))
  rw [← mul_assoc, s2, one_mul] at h2
  ext a b
  simpa [HasIntegralGrading] using partitionEntropy (huSpec3 (h2.isActiveSlot (H.wt b)) (h.blockProjectionMatrix _) (proj_mul_upper_mul_proj γ.toTaggedIndex hu _) (proj_mul_upper_mul_proj γ.toTaggedIndex hu' _) e) a b
theorem killing_commute_zeroProj : PureShimura2.killingMatrix2 H.L R * HasIntegralGrading H R 0 = HasIntegralGrading H R 0 * PureShimura2.killingMatrix2 H.L R := Matrix.ext fun a b => by
  rw [HasIntegralGrading, mul_diagonal, diagonal_mul]
  by_cases f : H.wt a + H.wt b = 0
  · simp [eq_neg_of_add_eq_zero_right f]
  · have : (H.L.c a * H.L.c b).trace = 0 := Finset.sum_eq_zero fun s _ => (Matrix.mul_apply (M := H.L.c a) (N := H.L.c b)).trans <|
      Finset.sum_eq_zero fun t _ => by_contra fun z => f (by
      have h1 := H.inducedMap _ _ _ (left_ne_zero_of_mul z)
      rw [H.inducedMap _ _ _ (right_ne_zero_of_mul z), ← add_assoc] at h1
      simpa using h1)
    simp [PureShimura2.killingMatrix2, this]
theorem ad_single_of_zero_weight (hi : H.wt i = 0) : ad H.L R (Pi.single i 1) = diagonal fun a => (H.L.c i a a : R) := by
  rw [coeff_operator_eigen_eq]; ext a b
  by_cases f : a = b
  · simp [f]
  · simp [f, show H.L.c i a b = 0 from by_contra fun z => f (eq_and_wt_ne_zero_of_structureConst hi z).1]
theorem inv_zeroProj_of_mem_N [IsDomain R] (γ : TaggedIndex H R) (h : g ∈ N H Λ A) (e : g * g' = 1) : g' * HasIntegralGrading H R 0 = HasIntegralGrading H R 0 * g' * HasIntegralGrading H R 0 := by
  have hm := isHomogeneous_of_mem γ h.1
  have h0 : ∀ a j, H.wt a = 0 → H.wt j ≠ 0 → g a j = 0 := fun a j f hj => by_contra fun z => by
    obtain ⟨i, hi⟩ := h.2 j hj
    obtain rfl : a = i := by_contra fun y => z (hi a y)
    have c1 := hm.ad_mulVec_eq_conj e (Pi.single j 1)
    have c2 : ∀ M, g' * (g * M) = M := fun M => by rw [← mul_assoc, mul_eq_one_comm.1 e, one_mul]
    have hConjAdCube : (g * ad H.L R (Pi.single j 1) * g') ^ 3 = g * ad H.L R (Pi.single j 1) ^ 3 * g' := by simp only [pow_succ, pow_zero, one_mul, mul_assoc, c2]
    rw [← c1, γ.ResidueVector j hj, mul_zero, zero_mul, mapVector hi, ad_smul, ad_single_of_zero_weight f, smul_pow, diagonal_pow] at hConjAdCube
    have hSingleEq := γ.inj (y := Pi.single a 1) (by
      rw [ad_single_of_zero_weight f, ← diagonal_zero]; congr 1; funext s
      simpa [z] using partitionEntropy hConjAdCube s s)
    simpa using congrFun hSingleEq a
  have h1 : gᵀ * HasIntegralGrading H R 0 = HasIntegralGrading H R 0 * gᵀ * HasIntegralGrading H R 0 := Matrix.ext fun a b => by
    rw [HasIntegralGrading, mul_diagonal, mul_diagonal, diagonal_mul, transpose_apply]
    by_cases p : H.wt a = 0 <;> by_cases q : H.wt b = 0 <;> simp [p, q, h0]
  have h2 : PureShimura2.killingMatrix2 H.L R * g' = gᵀ * PureShimura2.killingMatrix2 H.L R := by
    conv_lhs => rw [← hm.killingMatrix2 e]
    rw [mul_assoc, e, mul_one]
  refine ((isUnit_iff_isUnit_det _).2 γ.killingMatrix2).mul_left_cancel ?_
  rw [← mul_assoc, h2, mul_assoc, killing_commute_zeroProj, ← mul_assoc, h1, ← mul_assoc, ← mul_assoc, killing_commute_zeroProj, mul_assoc _ _ g', h2]
  simp only [mul_assoc, killing_commute_zeroProj]

theorem AdmissibleRing.exists_bruhat_factor_into_set [Nontrivial R] (γ : AdmissibleRing H R) (hμ : IsRegularCoweight H Λ μ) (hν : IsRegularCoweight H Λ ν) {J : Set (SquareMatrix n R)} (h1 : 1 ∈ J)
    (hIndexJ : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ν ∨ ¬IsUnit a → ∀ y ∈ J, x H i a * y ∈ J) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ Upper H Λ ⊤ μ, ∃ s ∈ weylRepresentativeSet H Λ ⊤, ∃ y ∈ J, g = u * s * y := by
  have := exists_decomposition3 γ.toTaggedIndex γ.standard_statement (Z := {z | ∃ s ∈ weylRepresentativeSet H Λ ⊤, ∃ y ∈ J, z = s * y}) ?_ hμ ⟨1, weylRepresentativeSet.tor (one_mem _), 1, h1, (one_mul _).symm⟩
    (by rintro t _ ⟨s, a, u, b, rfl⟩; exact ⟨_, weylRepresentativeSet.mul (weylRepresentativeSet.tor (torusElement_mem_torus t)) a, u, b, (mul_assoc _ _ _).symm⟩) hg
  · obtain ⟨u, a, _, ⟨s, b, u', c, rfl⟩, e⟩ := this
    exact ⟨u, a, s, b, u', c, e.trans (mul_assoc _ _ _).symm⟩
  rintro i j hi hj2 e a _ ⟨s, ⟨s1, w, s2⟩, u, hu, rfl⟩
  obtain ⟨i', c, e1, p1, p2, hPassSpec⟩ := s2.1.pass γ.toTaggedIndex s1 hi hj2
  obtain ⟨j', d, e2, cartanForm_map_one, complement_mul_add, theta_structure_properties⟩ := s2.1.pass γ.toTaggedIndex s1 (wt_ne_zero_of_add_eq_zero e hi) (mem_of_add_eq_zero e hj2)
  have e' : H.wt i' + H.wt j' = 0 := by rw [e1, e2, ← map_add, e, map_zero]
  by_cases f : 0 < H.wt i' ⬝ᵥ ν ∨ ¬IsUnit (c * a)
  · exact ⟨0, _, ⟨s, ⟨s1, w, s2⟩, _, hIndexJ _ _ p1 p2 f u hu, rfl⟩, by rw [rootElt_zero, one_mul, ← mul_assoc, hPassSpec, mul_assoc]⟩
  obtain ⟨f1, f2⟩ := not_or.1 f
  obtain ⟨p, up, r⟩ := γ.exists_reflection_factorization (A := ⊤) hi hj2 e
  obtain ⟨b, hb⟩ := (up.mul (isUnit_of_mul_isUnit_right (not_not.1 f2))).exists_right_inv
  obtain ⟨s', r1, r2⟩ := r a trivial (-b) trivial (by linear_combination -hb)
  refine ⟨- -b, _, ⟨_, weylRepresentativeSet.mul r1 ⟨s1, w, s2⟩, _, hIndexJ j' (d * - -b) cartanForm_map_one complement_mul_add (Or.inl (by have := hν i' p1 p2; rw [dotProduct_neg_of_add_eq_zero e']; omega))
    u hu, rfl⟩, ?_⟩
  rw [r2, mul_assoc, ← mul_assoc (x H j _) s, theta_structure_properties]
  simp only [mul_assoc]
section
variable {k : Type} [Field k] (γ : AdmissibleRing H k) {g : SquareMatrix n k}
include γ
theorem AdmissibleRing.bruhat_factorization (hμ : IsRegularCoweight H Λ μ) (hν : IsRegularCoweight H Λ ν) (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ Upper H Λ ⊤ μ, ∃ s ∈ weylRepresentativeSet H Λ ⊤, ∃ u' ∈ Upper H Λ ⊤ ν, g = u * s * u' :=
  γ.exists_bruhat_factor_into_set hμ hν (J := {y | y ∈ Upper H Λ (⊤ : Subring k) ν}) (one_mem (Upper H Λ ⊤ ν)) (fun i a _ b c y hy => c.elim
    (fun c => mul_mem (rootElt_mem_upper (A := ⊤) b c trivial) hy) fun c => by
    rwa [not_not.1 (mt isUnit_iff_ne_zero.2 c), rootElt_zero, one_mul]) hg
theorem AdmissibleRing.mem_goodSet_of_mem_N (h : g ∈ N H Λ ⊤) : g ∈ weylRepresentativeSet H Λ ⊤ := by
  obtain ⟨g', a, e⟩ := G_le_units γ.toTaggedIndex h.1
  obtain ⟨u, b, s, ⟨c, w, d, d'⟩, u', f, rfl⟩ := γ.bruhat_factorization (ones_coweight_regular γ.standard_statement) (ones_coweight_regular γ.standard_statement) a
  obtain ⟨v, v1, v2⟩ := exists_inv_mem γ.toTaggedIndex b
  rw [γ.target_matches (isHomogeneous_of_mem γ.toTaggedIndex a) (inv_zeroProj_of_mem_N γ.toTaggedIndex h e) c d v1 f (by rw [← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 v2, one_mul])] at e
  exact ⟨h.1, _, d.inv2 (mul_eq_one_comm.1 e), d'.inv2⟩
end
theorem AdmissibleRing.exists_torus_eq_mul_of_same_weyl (γ : AdmissibleRing H R) (h2 : IsUnit (2 : A)) (a : g ∈ G H Λ A) (b : g' ∈ G H Λ A) (h : WittMultiIndex H w g) (h' : WittMultiIndex H w g') :
    ∃ t ∈ T H A, g = g' * t := by
  obtain ⟨r, r1, r2⟩ := G_le_units γ.toTaggedIndex b
  obtain ⟨s, -, s2⟩ := G_le_units γ.toTaggedIndex (mul_mem r1 a)
  exact ⟨r * g, γ.tor (isHomogeneous_of_mem γ.toTaggedIndex (mul_mem r1 a)) s2 (h.mul_mem_zeroBlock_of_symm (h'.inv2 r2)) fun i => G_entries_mem h2 (mul_mem r1 a) i i,
    by rw [← mul_assoc, r2, one_mul]⟩
theorem AdmissibleRing.exists_finite_coset_reps [Nontrivial R] (γ : AdmissibleRing H R) (h2 : IsUnit (2 : A)) : ∃ r : (Fin n → Fin n) → SquareMatrix n R, (∀ f, r f ∈ weylRepresentativeSet H Λ A) ∧
    ∀ g ∈ weylRepresentativeSet H Λ A, ∃ f, ∃ t ∈ T H A, g = r f * t := by
  let Q : (Fin n → Fin n) → SquareMatrix n R → Prop := fun f g => g ∈ G H Λ A ∧ ∃ w, (WittMultiIndex H w g ∧ IsInWeylGroup H Λ w) ∧ ∀ j, H.wt (f j) = w (H.wt j)
  have : ∀ f, ∃ r ∈ weylRepresentativeSet H Λ A, (∃ g, Q f g) → Q f r := fun f => by
    by_cases h : ∃ g, Q f g
    · obtain ⟨g, a, w, b, c⟩ := h
      exact ⟨g, ⟨a, w, b⟩, fun _ => ⟨a, w, b, c⟩⟩
    · exact ⟨1, weylRepresentativeSet.tor (one_mem _), fun z => (h z).elim⟩
  choose r r1 r2 using this
  refine ⟨r, r1, fun g ⟨a, w, b⟩ => ?_⟩
  choose f hf using b.1.ex γ.toTaggedIndex a
  obtain ⟨cartanForm_map_one, hFRel, complement_mul_add, theta_structure_properties⟩ := r2 f ⟨g, a, w, b, fun j => (hf j).1⟩
  exact ⟨f, γ.exists_torus_eq_mul_of_same_weyl h2 a cartanForm_map_one (fun s t z => b.1 s t (by rwa [← (hf t).1, theta_structure_properties])) complement_mul_add.1⟩

theorem bruhat_decomposition_holds : BruhatDecomposition := fun n l H σ => by
  classical
  obtain ⟨c, hc⟩ := exists_factorial_threshold σ
  refine ⟨c + n ^ n + 1, by omega, fun Λ k _ ok => ?_⟩
  have γ := hc _ (by omega) k ok.unit'
  refine ⟨fun g hg => ?_, fun w a w' b u p u' q e => ?_, ?_⟩
  · obtain ⟨u, a, s, b, r⟩ := γ.bruhat_factorization (ones_coweight_regular σ) (ones_coweight_regular σ) hg
    exact ⟨u, a, s, weylRepresentativeSet.N γ.toTaggedIndex b, r⟩
  · obtain ⟨a1, _, a2, -⟩ := γ.mem_goodSet_of_mem_N a
    obtain ⟨hLeftCond, _, hRightCond, -⟩ := γ.mem_goodSet_of_mem_N b
    exact γ.target_matches (isHomogeneous_of_mem γ.toTaggedIndex a1) (by simpa only [map_zero] using a2.isActiveSlot 0) hLeftCond hRightCond p q e
  · obtain ⟨r, r1, r2⟩ := γ.exists_finite_coset_reps (Λ := Λ) (hc _ (by omega) _ ok.scaleParameter).two
    refine ⟨Finset.univ.image r, Finset.card_image_le.trans (by simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]; omega),
      fun g hg => ?_, fun g hg => ?_⟩
    · obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hg
      exact weylRepresentativeSet.N γ.toTaggedIndex (r1 f)
    · obtain ⟨f, t⟩ := r2 g (γ.mem_goodSet_of_mem_N hg)
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ f), t⟩

end PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
