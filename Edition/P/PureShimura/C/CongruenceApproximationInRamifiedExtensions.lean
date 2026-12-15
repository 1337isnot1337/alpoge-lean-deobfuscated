/- Reading edition
Defines entrywise-integral matrix subrings and approximation modulo a uniformizer, factors
elements congruent to one, and studies a coweight-shifted embedding into a ramified
extension preserving G, unipotents and root elements.
-/

import P.PureShimura.C.CoweightTaggingOfGroupElements
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal
open Matrix PureShimura2.L SecondAuxIndex IsLocalRing
open Transfer4 (WeightedLieData)
open LatticeModel (AdmissibleSubspaceSequence hMulBound6)
variable {n l : ℕ} {H : WeightedLieData n l} {Λ Λ' : AuxVar2 l} {ν μ ρ q : Fin l → ℤ}
section
variable {R : Type} [CommRing R] {A : Subring R} {M M' N N' : SquareMatrix n R} {v : Rˣ}
def integralMatrices (A : Subring R) : Subring (SquareMatrix n R) := (A.subtype.mapMatrix : SquareMatrix n A →+* SquareMatrix n R).range
theorem mem_entrywise_iff : M ∈ integralMatrices A ↔ ∀ i j, M i j ∈ A :=
  ⟨fun ⟨M', e⟩ i j => e ▸ (M' i j).2, fun h => ⟨of fun i j => ⟨_, h i j⟩, rfl⟩⟩
theorem smul_mem5 {a : R} (h : a ∈ A) (k : M ∈ integralMatrices A) : a • M ∈ integralMatrices A := mem_entrywise_iff.2 fun i j => mul_mem h (mem_entrywise_iff.1 k i j)
theorem G_mem_entrywise (γ : degreeFactor3 H A) (h : M ∈ G H Λ A) : M ∈ integralMatrices A := mem_entrywise_iff.2 (SecondAuxIndex.G_entries_mem γ.d.two h)
variable (A v) in
def ApproximableFamily (M N : SquareMatrix n R) : Prop := v⁻¹.1 • (M - N) ∈ integralMatrices A
theorem ApproximableFamily.rfl : ApproximableFamily A v M M := by rw [ApproximableFamily, sub_self, smul_zero]; exact zero_mem _
theorem ApproximableFamily.mul (h : ApproximableFamily A v M N) (h' : ApproximableFamily A v M' N') (a : M' ∈ integralMatrices A) (b : N ∈ integralMatrices A) : ApproximableFamily A v (M * M') (N * N') := by
  convert add_mem (mul_mem h a) (mul_mem b h') using 1
  rw [ApproximableFamily, smul_mul_assoc, mul_smul_comm, ← smul_add, sub_mul, mul_sub, sub_add_sub_cancel]
theorem ApproximableFamily.mem_of_approx (h : ApproximableFamily A v M N) (a : v.1 ∈ A) (b : N ∈ integralMatrices A) : M ∈ integralMatrices A := by
  simpa [smul_smul] using add_mem (smul_mem5 a h) b
theorem ApproximableFamily.powAct (h : ApproximableFamily A v M N) {k k' : SquareMatrix n R} (a : k ∈ integralMatrices A) (b : k' ∈ integralMatrices A) : ApproximableFamily A v (k * M * k') (k * N * k') := by
  convert mul_mem (mul_mem a h) b using 1
  rw [ApproximableFamily, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
theorem mul_unit_mem_iff {e : Rˣ} (h : e ∈ A.toSubmonoid.units) {x : R} : x * e ∈ A ↔ x ∈ A :=
  ⟨fun k => Units.mul_inv_cancel_right x e ▸ mul_mem k h.2, fun k => mul_mem k h.1⟩
theorem exists_reflection_factorization (γ : degreeFactor3 H A) {i j} (hi : H.wt i ≠ 0) (h : H.wt i ∈ Λ) (e : H.wt i + H.wt j = 0) : ∃ c ∈ A, ∀ a : Rˣ,
    ∃ s ∈ weylRepresentativeSet H Λ ⊤, x H i a.1 = x H j (c * a⁻¹.1) * s * x H j (c * a⁻¹.1) := by
  have δ := (γ.map A.subtype).d.toTaggedIndex
  have hj := wt_ne_zero_of_add_eq_zero e hi
  obtain ⟨m, ν, c, hm⟩ := γ.d.coordStepRel_spec j i hj ((add_comm _ _).trans e)
  obtain ⟨p, hp, up⟩ := cellsFromWires γ.d.toTaggedIndex hm
  obtain ⟨r, r1, r2⟩ := exists_right_inv_of_isUnit up
  replace hp := congrArg A.subtype hp
  rw [map_mul, map_ofNat, map_intCast] at hp
  refine ⟨r, r1, fun a => ⟨_, ⟨root_conj_mem_group c (mem_of_add_eq_zero e h) (-(r * a⁻¹.1)) a.1, _, weyl_elt_permutes_by_reflection δ c hp (by
    rw [mul_neg, ← mul_assoc, show A.subtype p * r = 1 from r2, one_mul, neg_mul, a.inv_mul]), _, reflection_mem_weylMonoid c (mem_of_add_eq_zero e h),
      fun _ => _root_.rfl⟩, ?_⟩⟩
  rw [mul_assoc, mul_assoc, mul_eq_one_comm.1 (root_mul_neg δ hj _), mul_one, ← mul_assoc, root_mul_neg δ hj, one_mul]
end
variable {p ε : ℕ} {K F : Type} [Field K] [Field F]
section
variable {O : ValuationSubring F} {v : Fˣ} {g : SquareMatrix n F}
instance : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
theorem decay_iff_approx_one : hMulBound6 O v g ↔ ApproximableFamily O.toSubring v g 1 := by
  simp only [hMulBound6, ApproximableFamily, mem_entrywise_iff, div_eq_inv_mul, Units.val_inv_eq_inv_val]
  rfl
theorem residue_eq_zero_iff10 (d : IsDVRWithUniformizer O v) (a : O) : a ∈ maximalIdeal O ↔ v⁻¹.1 * a.1 ∈ O := by
  obtain ⟨-, h, e⟩ := d
  rw [e, Ideal.mem_span_singleton]
  exact ⟨fun ⟨b, f⟩ => f ▸ (v.inv_mul_cancel_left b.1).symm ▸ b.2, fun k => ⟨⟨_, k⟩, Subtype.ext (v.mul_inv_cancel_left _).symm⟩⟩
theorem residue_eq_one_iff_approx (d : IsDVRWithUniformizer O v) {M : SquareMatrix n O.toSubring} :
    (residue O.toSubring).mapMatrix M = 1 ↔ ApproximableFamily O.toSubring v (O.toSubring.subtype.mapMatrix M) 1 := by
  rw [ApproximableFamily, ← map_one (residue O.toSubring).mapMatrix, ← map_one O.toSubring.subtype.mapMatrix, ← sub_eq_zero, ← map_sub,
    ← map_sub, mem_entrywise_iff, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (residue_eq_zero_iff _).trans (residue_eq_zero_iff10 d _)
theorem congruent_one_factorization (γ : degreeFactor3 H O.toSubring) (d : IsDVRWithUniformizer O v) (h : g ∈ G H Λ ⊤) (c : ApproximableFamily O.toSubring v g 1) :
    ∃ a ∈ Upper H Λ ⊤ (-1), ∃ t ∈ T H O.toSubring, ∃ a' ∈ Upper H Λ ⊤ 1, g = a * t * a' ∧ ApproximableFamily O.toSubring v a 1 ∧
      ApproximableFamily O.toSubring v a' 1 := by
  obtain ⟨M, m, rfl⟩ := SecondAuxIndex.group_le_map γ.d.two (γ.d.int h (mem_entrywise_iff.1 (c.mem_of_approx (isUniformizer_of_dvr d).mem (one_mem _))))
  obtain ⟨M', m', e⟩ := G_le_units γ.d.toTaggedIndex m
  rw [← residue_eq_one_iff_approx d] at c
  obtain ⟨a, a1, t, t1, a', a2, rfl⟩ := γ.x.leadingCoefficientSpace γ.d (residue _) (fun a b => ones_coweight_regular (Λ := ⊤) γ.d.standard_statement a b trivial)
    (isHomogeneous_of_mem γ.d.toTaggedIndex m) e (mem_weightSpace_of_mem m) (mem_weightSpace_of_mem m') c
  rw [map_mul, map_mul] at c ⊢
  obtain ⟨f, -, f'⟩ := model_hom_ext_of_projection (γ.map (residue _)).d (one_mem _) limMatrix_const_one (by rw [one_mul, mul_one, weightProj_idem]) (one_mem _)
    (unipotent_map_top _ γ.d.two a1) (torus_map_mem _ (fun _ _ => trivial) t1) (unipotent_map_top _ γ.d.two a2) (by rw [one_mul, one_mul]; exact c.symm)
  exact ⟨_, unipotent_map_top _ γ.d.two a1, _, torus_map_mem _ (fun a _ => a.2) t1, _, unipotent_map_top _ γ.d.two a2, rfl, (residue_eq_one_iff_approx d).1 f.symm, (residue_eq_one_iff_approx d).1 f'.symm⟩
end
variable (E : AdmissibleSubspaceSequence p ε K F) {a : K} {r : ℤ} {g g' : SquareMatrix n K}
def integralInclusion : E.W.toSubring →+* E.O.toSubring := (E.ι.comp E.W.toSubring.subtype).codRestrict _ fun a => (E.int a).2 a.2
include E in
theorem ramification_pos : (0 : ℤ) < ε := Int.natCast_pos.2 E.basics2.2.2.2.2.2
theorem map_uniformizer_eq_pow : Units.map E.ι E.ϖ = E.v ^ (ε : ℤ) := Units.ext (by
  rw [zpow_natCast, Units.val_pow_eq_pow_val, E.basics2.2.2.2.1, ← map_natCast E.ι, ← E.basics2.2.2.1]; rfl)
theorem embed_uniformizer_zpow2 (s : ℤ) : E.ι (E.ϖ ^ s).1 = (E.v ^ (ε * s)).1 := by
  rw [_root_.zpow_mul, ← map_uniformizer_eq_pow, ← map_zpow]; rfl
theorem map_coweight_scaled (q) : (H.scale2 q E.ϖ).map E.ι = H.scale2 ((ε : ℤ) • q) E.v := (mapMatrix_tensorPow E.ι q _).trans (by rw [map_uniformizer_eq_pow, tensorPow_zsmul])
theorem val (h : a ≠ 0) : ∃ s : ℤ, (a ∈ E.W ↔ 0 ≤ s) ∧ ∀ r : ℤ, E.ι a * (E.v ^ r).1 ∈ E.O ↔ 0 ≤ ε * s + r := by
  obtain ⟨s, e, b, f⟩ := (isUniformizer_of_dvr E.basics2.1).fac (Units.mk0 a h)
  obtain rfl : a = (E.ϖ ^ s).1 * e := congrArg Units.val f
  refine ⟨s, (mul_unit_mem_iff b).trans ((isUniformizer_of_dvr E.basics2.1).pow s), fun r => ?_⟩
  rw [map_mul, mul_right_comm, embed_uniformizer_zpow2, ← Units.val_mul, ← _root_.zpow_add]
  refine Iff.trans ⟨fun k => ?_, fun k => mul_mem k ((E.int e.1).2 b.1)⟩ ((isUniformizer_of_dvr E.basics2.2.1).pow _)
  have := mul_mem k ((E.int e⁻¹.1).2 b.2)
  rwa [mul_assoc, ← map_mul, e.mul_inv, map_one, mul_one] at this
theorem inverseTransport_of_fixing (h : E.ι a * (E.v ^ r).1 ∈ E.O) (k : r < ε) : a ∈ E.W := (eq_or_ne a 0).elim (· ▸ zero_mem _) fun z =>
  let ⟨_, b, c⟩ := val E z; b.2 (by_contra fun f => by nlinarith [(c r).1 h, ramification_pos E])
theorem mul_pow_pred_mem (h : E.ι a * (E.v ^ r).1 ∈ E.O) (k : ¬(ε : ℤ) ∣ r) : E.ι a * (E.v ^ (r - 1)).1 ∈ E.O := by
  obtain rfl | z := eq_or_ne a 0
  · simp
  obtain ⟨s, -, c⟩ := val E z
  have : ε * s + r ≠ 0 := fun f => k ⟨-s, by linarith⟩
  exact (c _).2 (by have := (c r).1 h; omega)
theorem map_entrywise_iff : g.map E.ι ∈ integralMatrices E.O.toSubring ↔ g ∈ integralMatrices E.W.toSubring := by
  rw [mem_entrywise_iff, mem_entrywise_iff]
  exact forall₂_congr fun i j => E.int _
variable (H ν) in
def slotDegree : SquareMatrix n K →* SquareMatrix n F where
  toFun g := H.scale2 (-ν) E.v * g.map E.ι * H.scale2 ν E.v
  map_one' := by rw [Matrix.map_one _ E.ι.map_zero E.ι.map_one, mul_one, tensorPow_neg_mul]
  map_mul' a b := by simp only [Matrix.map_mul, mul_assoc, ← mul_assoc (H.scale2 ν E.v), tensorPow_mul_neg, one_mul]
theorem slotDegree_eq_head_add : slotDegree H ν E g = H.scale2 (-ν) E.v * g.map E.ι * H.scale2 ν E.v := rfl
theorem shifted_conj_apply (i j) : slotDegree H ν E g i j = E.ι (g i j) * (E.v ^ (H.wt i ⬝ᵥ -ν + H.wt j ⬝ᵥ ν)).1 := coweight_conj_apply _ _ _ i j
variable (γ : degreeFactor3 H E.W.toSubring)
include γ
theorem degreeFactor_restrict : degreeFactor3 H K := γ.map E.W.toSubring.subtype
theorem mem_ring : degreeFactor3 H E.O.toSubring := γ.map (integralInclusion E)
theorem degreeFactor_extension : degreeFactor3 H F := (degreeFactor_restrict E γ).map E.ι
theorem map_mem_G_top (h : g ∈ G H Λ ⊤) : g.map E.ι ∈ G H Λ ⊤ := G_map _ (degreeFactor_restrict E γ).d.two (fun _ _ => trivial) h
theorem map_mem_G_integral (h : g ∈ G H Λ E.W.toSubring) : g.map E.ι ∈ G H Λ E.O.toSubring := G_map _ (degreeFactor_restrict E γ).d.two (fun a => (E.int a).2) h
theorem shifted_conj_mem_G (h : g ∈ G H Λ ⊤) : slotDegree H ν E g ∈ G H Λ ⊤ :=
  mul_mem (mul_mem (SecondAuxIndex.T_le_G (torusElt_mem_torus2 _ _)) (map_mem_G_top E γ h)) (SecondAuxIndex.T_le_G (torusElt_mem_torus2 _ _))
theorem shifted_conj_mem_unipotent {Ψ} (h : g ∈ U H ⊤ Ψ) : slotDegree H ν E g ∈ U H ⊤ Ψ := coweight_conj_mem_unipotent (unipotent_map_top _ (degreeFactor_restrict E γ).d.two h)
theorem shifted_conj_root_elt (i) : slotDegree H ν E (x H i a) = x H i (E.ι a * (E.v ^ (H.wt i ⬝ᵥ -ν)).1) := by
  rw [slotDegree_eq_head_add, show (x H i a).map E.ι = _ from mapMatrix_root E.ι (degreeFactor_restrict E γ).d.two i a, torusElt_mul_rootElt, mul_assoc, tensorPow_neg_mul, mul_one, mul_comm]
variable (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ ε)
include hν
theorem mem_of_approx_one (h : g ∈ G H Λ ⊤) (c : ApproximableFamily E.O.toSubring E.v (slotDegree H ν E g) 1) : g ∈ G H Λ E.W.toSubring := by
  have r : IsRegularCoweight H Λ 1 := ones_coweight_regular γ.d.standard_statement
  obtain ⟨a, a1, t, t1, a', a2, e, c1, c2⟩ := congruent_one_factorization (mem_ring E γ) E.basics2.2.1 (shifted_conj_mem_G E γ h) c
  refine γ.d.int h (mem_entrywise_iff (A := E.W.toSubring).1 ?_)
  obtain ⟨u, b, s, ⟨s1, w, s2, -⟩, u', b', rfl⟩ := (degreeFactor_restrict E γ).d.bruhat_factorization r.neg2 r h
  rw [map_mul, map_mul] at e
  obtain ⟨rfl, f, rfl⟩ := model_hom_ext_of_projection (degreeFactor_extension E γ).d (shifted_conj_mem_unipotent E γ b) (isHomogeneous_of_mem (degreeFactor_extension E γ).d.toTaggedIndex (shifted_conj_mem_G E γ s1)) (by
    have := WittMultiIndex.isActiveSlot (w := w) (g := slotDegree H ν E s) (fun i j f => by rw [shifted_conj_apply, s2 i j f, map_zero, zero_mul]) 0
    rwa [map_zero] at this) (shifted_conj_mem_unipotent E γ b') a1 (torus_mem_top t1) a2 e
  have k : ∀ {ρ u}, u ∈ Upper H Λ ⊤ ρ → ApproximableFamily E.O.toSubring E.v (slotDegree H ν E u) 1 → u ∈ integralMatrices E.W.toSubring := fun b c =>
    mem_entrywise_iff.2 (γ.d.upper_entry_mem_of_zero_col b fun i j z => by
      obtain rfl | d := eq_or_ne i j
      · exact (upper_diag_eq_one (degreeFactor_restrict E γ).d.toTaggedIndex b i).symm ▸ one_mem _
      have := mem_entrywise_iff.1 c i j
      rw [Matrix.smul_apply, Matrix.sub_apply, one_apply_ne d, sub_zero, shifted_conj_apply, smul_eq_mul, mul_comm, mul_assoc,
        ← Units.val_mul, ← _root_.zpow_sub_one] at this
      exact inverseTransport_of_fixing E this (by rw [z, zero_dotProduct, dotProduct_neg]; have := abs_le.1 (hν i); omega))
  refine mul_mem (mul_mem (k b c1) ((map_entrywise_iff E).1 ?_)) (k b' c2)
  rw [show s.map E.ι = t by
    rw [← mul_one t, ← tensorPow_mul_neg ν E.v, ← mul_assoc, torus_commute (torus_mem_top t1) (torusElt_mem_torus2 _ _), ← f, slotDegree_eq_head_add]
    simp only [mul_assoc, tensorPow_mul_neg, mul_one]
    rw [← mul_assoc, tensorPow_mul_neg, one_mul]]
  exact G_mem_entrywise (mem_ring E γ) (SecondAuxIndex.T_le_G (Λ := Λ) t1)
theorem eq_of_mutual_pairing_two (L : ∀ v, v ∈ Λ' ↔ v ∈ Λ ∧ (ε : ℤ) ∣ v ⬝ᵥ ν) (h : IwasawaForm H Λ E.W.toSubring E.ϖ g 0)
    (c : slotDegree H ν E g ∈ integralMatrices E.O.toSubring) : ∃ k ∈ G H Λ' E.W.toSubring, ApproximableFamily E.O.toSubring E.v (slotDegree H ν E g) (k.map E.ι) := by
  have σ := γ.d.standard_statement
  have hLeftData := (degreeFactor_restrict E γ).d.toTaggedIndex
  have hTower := (degreeFactor_extension E γ).d.toTaggedIndex
  have φ := isUniformizer_of_dvr E.basics2.2.1
  have ci : ∀ {k}, k ∈ G H Λ' E.W.toSubring → k.map E.ι ∈ integralMatrices E.O.toSubring := fun a => (map_entrywise_iff E).2 (G_mem_entrywise γ a)
  let J : Submonoid (SquareMatrix n K) :=
    { carrier := {g | ∃ k ∈ G H Λ' E.W.toSubring, ApproximableFamily E.O.toSubring E.v (slotDegree H ν E g) (k.map E.ι)}
      one_mem' := ⟨1, one_mem _, by rw [map_one, Matrix.map_one _ E.ι.map_zero E.ι.map_one]; exact .rfl⟩
      mul_mem' := fun ⟨k, a, b⟩ ⟨k', a', b'⟩ => ⟨_, mul_mem a a', by
        rw [map_mul, Matrix.map_mul]
        exact b.mul b' (b'.mem_of_approx φ.mem (ci a')) (ci a)⟩ }
  have hMemJ : ∀ i a, H.wt i ≠ 0 → H.wt i ∈ Λ → E.ι a * (E.v ^ (H.wt i ⬝ᵥ -ν)).1 ∈ E.O → x H i a ∈ J := fun i a i0 hWtMem b => by
    by_cases d : (ε : ℤ) ∣ H.wt i ⬝ᵥ -ν
    · obtain ⟨s, e⟩ := id d
      rw [e, ← embed_uniformizer_zpow2, ← map_mul] at b
      refine ⟨_, SecondAuxIndex.rootElt_mem_G i0 ((L _).2 ⟨hWtMem, by rwa [dotProduct_neg, dvd_neg] at d⟩) ((E.int _).1 b), ?_⟩
      rw [shifted_conj_root_elt E γ, e, ← embed_uniformizer_zpow2, ← map_mul, ← mapMatrix_root E.ι hLeftData.two]
      exact .rfl
    refine ⟨1, one_mem _, ?_⟩
    rw [shifted_conj_root_elt E γ, Matrix.map_one _ E.ι.map_zero E.ι.map_one]
    refine mapMatrix_root E.O.toSubring.subtype (mem_ring E γ).d.two i ⟨_, b⟩ ▸ (residue_eq_one_iff_approx E.basics2.2.1).1 ?_
    rw [mapMatrix_root _ (mem_ring E γ).d.two, (residue_eq_zero_iff (R := E.O.toSubring) _).2 ((residue_eq_zero_iff10 E.basics2.2.1 _).2 (by
      have := mul_pow_pred_mem E b d
      rwa [_root_.zpow_sub_one, Units.val_mul, ← mul_assoc, mul_comm] at this)), rootElt_zero]
  obtain ⟨u, u1, _, ⟨s, s0, j, hjMemJ, hjMemU, rfl⟩, rfl⟩ := exists_decomposition3 hLeftData σ (Z := {z | ∃ s ∈ weylRepresentativeSet H Λ ⊤, ∃ j ∈ J, j ∈ U H ⊤ Λ ∧ z = s * j}) (by
    rintro i j hi k1_2 e a _ ⟨s, ⟨s1, w, s2⟩, y, theta_mem_projective_cone, y2, rfl⟩
    obtain ⟨i', c, e1, p1, p2, hPass⟩ := s2.1.pass hLeftData s1 hi k1_2
    obtain ⟨j', -, e2, hPassFst, hPassSnd, -⟩ := s2.1.pass hLeftData s1 (wt_ne_zero_of_add_eq_zero e hi) (mem_of_add_eq_zero e k1_2)
    have e' : H.wt i' + H.wt j' = 0 := by rw [e1, e2, ← map_add, e, map_zero]
    rw [← mul_assoc, hPass]
    generalize c * a = a
    by_cases f : E.ι a * (E.v ^ (H.wt i' ⬝ᵥ -ν)).1 ∈ E.O
    · exact ⟨0, _, ⟨s, ⟨s1, w, s2⟩, _, mul_mem (hMemJ _ _ p1 p2 f) theta_mem_projective_cone, mul_mem (SecondAuxIndex.rootElt_mem_U p1 p2 trivial) y2, rfl⟩, by
        rw [rootElt_zero, one_mul, mul_assoc]⟩
    obtain ⟨a, rfl⟩ : IsUnit a := isUnit_iff_ne_zero.2 fun z => f (by simp [z])
    obtain ⟨c, c1, c2⟩ := exists_reflection_factorization γ p1 p2 e'
    obtain ⟨s', r1, r2⟩ := c2 a
    refine ⟨s j j' * (c * a⁻¹.1), _, ⟨_, weylRepresentativeSet.mul ⟨s1, w, s2⟩ r1, _, mul_mem (hMemJ j' (c * a⁻¹.1) hPassFst hPassSnd ?_) theta_mem_projective_cone,
      mul_mem (SecondAuxIndex.rootElt_mem_U hPassFst hPassSnd trivial) y2, rfl⟩, ?_⟩
    · rw [map_mul, mul_assoc, dotProduct_neg_of_add_eq_zero e', _root_.zpow_neg, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, map_inv₀,
        ← mul_inv]
      exact mul_mem ((E.int c).2 c1) ((E.O.mem_or_inv_mem _).resolve_left f)
    · rw [r2]
      simp only [← mul_assoc, s2.1.conj (isHomogeneous_of_mem hLeftData s1) hPassFst (show H.wt j = w (H.wt j') by rw [e2, w.apply_symm_apply])])
    (ones_coweight_regular σ) ⟨1, weylRepresentativeSet.tor (one_mem _), 1, one_mem _, one_mem _, (one_mul _).symm⟩ (by
      rintro t _ ⟨s, a, u, b, c, rfl⟩
      exact ⟨_, weylRepresentativeSet.mul (weylRepresentativeSet.tor (torusElement_mem_torus t)) a, u, b, c, (mul_assoc _ _ _).symm⟩) h.mem_G
  obtain ⟨q, s, s1, w, s2, rfl⟩ := weyl_rep_coweight_factor (isUniformizer_of_dvr E.basics2.1) γ s0
  obtain ⟨μ, hμ⟩ := exists_dual_of_addEquiv w ν
  have hq := coweight_diff_mem_coroot_span (isUniformizer_of_dvr E.basics2.1) γ ((IwasawaForm.Upper u1).mul20 (((IwasawaForm.scale2 q).mul_tag_zero_right (.G s1)).mul_tag_zero_right (.U hjMemU))) h
  have e1 : slotDegree H ν E (H.scale2 q E.ϖ * s) = H.scale2 (-ν + (ε : ℤ) • q + μ) E.v * s.map E.ι := by
    rw [slotDegree_eq_head_add, Matrix.map_mul, map_coweight_scaled, ← mul_assoc, tensorPow_add, mul_assoc, WittMultiIndex.scale2 (w := w) (g := s.map E.ι)
      (fun i j f => (congrArg E.ι (s2 i j f)).trans E.ι.map_zero) hμ, ← mul_assoc, tensorPow_add]
  obtain ⟨y, theta_mem_projective_cone, y2⟩ := G_le_units hTower (mul_mem (map_mem_G_integral E γ s1) ((mem_ring E γ).d.int (shifted_conj_mem_G (ν := ν) E γ (U_le_G hjMemU))
    (mem_entrywise_iff.1 (hjMemJ.elim fun _ a => a.2.mem_of_approx φ.mem (ci a.1)))))
  obtain ⟨hTowFst, hTowSnd⟩ := (mem_ring E γ).d.upper_torus_integral_split (shifted_conj_mem_unipotent (ν := ν) E γ u1) (torusElt_mem_torus2 (-ν + (ε : ℤ) • q + μ) E.v) (mem_entrywise_iff.1 (by
    have := mul_mem c (G_mem_entrywise (mem_ring E γ) theta_mem_projective_cone)
    rwa [map_mul, map_mul, e1, mul_assoc (H.scale2 _ _), ← mul_assoc, mul_assoc _ _ y, y2, mul_one] at this))
  have e2 := eq_zero_of_pow_mem φ σ fun i => by
    have := SecondAuxIndex.G_entries_mem (mem_ring E γ).d.two (SecondAuxIndex.T_le_G (Λ := Λ) hTowSnd) i i
    rwa [WeightedLieData.scale2, diagonal_apply_eq] at this
  obtain ⟨s', hsMem, hsSpec⟩ := G_le_units hLeftData s1
  obtain ⟨ω, hOmegaFst, hOmegaSnd⟩ := exists_weyl_shift_of_bounded_coweights (Λ' := Λ') σ (ramification_pos E) (sub_zero q ▸ hq) (fun i a => ⟨hν i, fun b => (L _).2 ⟨a, b⟩⟩) (μ := μ) (fun i _ => by
    obtain ⟨i', e, -⟩ := (s2.inv2 hsSpec).ex hLeftData hsMem i
    rw [← w.apply_symm_apply (H.wt i), hμ, ← e]
    exact hν i') (by rw [eq_neg_of_add_eq_zero_right e2]; abel)
  obtain ⟨k, k1_2, w', hwFst, hwSnd⟩ := exists_G_weyl_rep γ.x hOmegaFst
  obtain ⟨k', hkMem, hkSpec⟩ := G_le_units hLeftData k1_2
  refine (mul_mem ?_ (mul_mem ⟨s, ?_, by rw [e1, e2, coweight_zero_eq_one, one_mul]; exact .rfl⟩ hjMemJ) : _ ∈ J)
  · obtain ⟨s, nd, -, hs⟩ := exists_list_nodup_mem_iff (H := H) (affineLineGrading Λ 1 0)
    obtain ⟨a, ⟨a0, rfl⟩, -⟩ := hLeftData.change_support_weight_bound (lattice_add_mem2 Λ) nd hs ((mem_upper_iff_homogeneous hLeftData).1 u1)
    refine ordered_product_mem fun i c => hMemJ i _ (ne_zero_of_mem_level ((hs i).1 c)) ((hs i).1 c).1 (coeff_mem_of_product_mem hTower (mem_ring E γ).d.toTaggedIndex nd hs
      (a := fun i => E.ι (a i) * (E.v ^ (H.wt i ⬝ᵥ -ν)).1) (fun i c => by rw [a0 i c, map_zero, zero_mul]) ?_ i)
    have := SecondAuxIndex.G_entries_mem (mem_ring E γ).d.two (SecondAuxIndex.upper_le_G hTowFst)
    simpa only [FiniteGrowthAlgebra.F, map_list_prod, List.map_map, Function.comp_def, shifted_conj_root_elt E γ] using this
  · rw [← one_mul s, ← mul_eq_one_comm.1 hkSpec, mul_assoc]
    exact mul_mem hkMem (G_mono_lattice (mem_levi_of_block_diagonal γ.x γ.d (ν := ν) (mul_mem (G_mono_lattice k1_2 fun i a => ((L _).1 a).1) s1) fun a b f =>
      hwFst.mul s2 a b fun z => f (by rw [z, AddEquiv.trans_apply, hwSnd, hOmegaSnd, hμ])) fun i a =>
        (L _).2 ⟨a.1, (mem_kernel_lattice_iff.1 a).2 ▸ dvd_zero _⟩)
end PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal
