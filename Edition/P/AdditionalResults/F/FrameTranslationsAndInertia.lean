/- Reading edition
Establishes identities for normalized frame invariants, proves translation matrices are
unique up to sign under separation, and derives a sixth-power constraint from torsion
congruences.
-/

module
public import P.AdditionalResults.T.TraceZeroMatrixNormalizerCovers
public import P.Consequences.L.LatticeInvariantsAsEisensteinPart2
public import P.Consequences.L.LatticeScalingAndFrickeInvariance
public import P.Consequences.M.ModularStabilizerCardinalityByJPart2

@[expose] public section

open ArithmeticResults UpperHalfPlane Matrix Module
open scoped MatrixGroups Classical

namespace LargeGaloisImages.H
variable {P Q R : SixthRootPoint} {σ ρ : ℂ ≃+* ℂ} {N : ℕ} {M M' : ModMatrix N} {O : ValuationSubring ℂ}

theorem u_ne_zero2 (P : SixthRootPoint) : P.u ≠ 0 := fun z => latticeDisc_ne_zero P.τ (by rw [← P.additional_joint_input_proof, z]; simp)
theorem modularJ_eq (P : SixthRootPoint) : modularJ P.τ = P.c₄ ^ 3 := by
  rw [SixthRootPoint.c₄, div_pow, ← pow_mul, P.additional_joint_input_proof, latticeC4_eq_E4, latticeDisc_eq_discriminant, mul_pow, ← pow_mul,
    mul_div_mul_left _ _ (by simp), modularJ]
theorem j_sub_1728_eq_c6_sq2 (P : SixthRootPoint) : modularJ P.τ - 1728 = P.c₆ ^ 2 := by
  have := latticeDisc_ne_zero P.τ
  rw [modularJ_eq, SixthRootPoint.c₄, SixthRootPoint.c₆, div_pow, div_pow, ← pow_mul, ← pow_mul, P.additional_joint_input_proof, div_sub' this]
  congr 1; rw [latticeDiscriminant]; ring
theorem exists_frame_tau_eq (τ : ℍ) : ∃ P : SixthRootPoint, P.τ = τ :=
  (IsAlgClosed.exists_pow_nat_eq (latticeDiscriminant τ) (n := 6) (by norm_num)).elim fun u h => ⟨⟨τ, u, h⟩, rfl⟩

theorem exists_frame_smul_translationBound (g : SL(2, ℤ)) (P : SixthRootPoint) : ∃ Q : SixthRootPoint, Q.τ = g • P.τ ∧ ∀ N, 1 < N → GaloisTorsionMatrix (.refl ℂ) P Q N (reduceMod N g.1) := by
  have d : (g.1 1 0 : ℂ) * P.τ + g.1 1 1 ≠ 0 := by simpa [denom] using denom_ne_zero g P.τ
  have a : latticeC4 (g • P.τ) = ((g.1 1 0 : ℂ) * P.τ + g.1 1 1) ^ 4 * latticeC4 P.τ := by
    have : ModularForm.E₄ (g • P.τ) = _ := SlashInvariantForm.slash_action_eqn'' ModularForm.E₄ (MonoidHom.mem_range.2 ⟨g, rfl⟩) P.τ
    rw [latticeC4_eq_E4, latticeC4_eq_E4, this, mul_left_comm]; simp [denom, zpow_ofNat]
  have b : latticeC6 (g • P.τ) = ((g.1 1 0 : ℂ) * P.τ + g.1 1 1) ^ 6 * latticeC6 P.τ := by
    have : ModularForm.E₆ (g • P.τ) = _ := SlashInvariantForm.slash_action_eqn'' ModularForm.E₆ (MonoidHom.mem_range.2 ⟨g, rfl⟩) P.τ
    rw [latticeC6_eq_E6, latticeC6_eq_E6, this, mul_left_comm]; simp [denom, zpow_ofNat]
  refine ⟨⟨g • P.τ, ((g.1 1 0 : ℂ) * P.τ + g.1 1 1) ^ 2 * P.u, by
    rw [mul_pow, P.additional_joint_input_proof, latticeDiscriminant, latticeDiscriminant, a, b]; ring⟩, rfl, fun N h => ⟨?_, ?_, by simp [det_reduce], fun v _ => ?_⟩⟩
  · simp only [SixthRootPoint.c₄, a, mul_pow, ← pow_mul, RingEquiv.refl_apply]; rw [mul_div_mul_left _ _ (pow_ne_zero _ d)]
  · simp only [SixthRootPoint.c₆, b, mul_pow, ← pow_mul, RingEquiv.refl_apply]; rw [mul_div_mul_left _ _ (pow_ne_zero _ d)]
  · have := Fact.mk h
    simp only [SixthRootPoint.x, recursiveStep.weierstrass_p_transform N g, RingEquiv.refl_apply]; rw [mul_div_mul_left _ _ (pow_ne_zero _ d)]

theorem c4_ne_zero_and_c6_ne_zero (h : WithoutComplexMultiplication2 P.τ) : P.c₄ ≠ 0 ∧ P.c₆ ≠ 0 := by
  have a : Nat.card {g : SL(2, ℤ) // g • P.τ = P.τ} ≤ 2 := (Set.ncard_le_ncard (s := {g | g • P.τ = P.τ})
    (t := {1, -1}) fun g k => by
      obtain ⟨n, e⟩ := h g.1 (by have := affineCompatible_sl2_smul g P.τ; rwa [k] at this)
      have := g.2
      rw [e, det_smul, det_one, mul_one, Fintype.card_fin, sq_eq_one_iff] at this
      rcases this with rfl | rfl
      exacts [.inl (Subtype.ext (by simpa using e)), .inr (Subtype.ext (by simpa using e))]).trans
    ((Set.ncard_insert_le _ _).trans (by simp))
  rw [stabilizer_card_by_j] at a
  exact ⟨fun z => by simp [modularJ_eq, z] at a, fun z => by
    have := j_sub_1728_eq_c6_sq2 P
    rw [z, zero_pow two_ne_zero, sub_eq_zero] at this
    simp [this] at a⟩

theorem eq_of_tau_c4_c6_eq (h : WithoutComplexMultiplication2 P.τ) (e : Q.τ = P.τ) (a : Q.c₄ = P.c₄) (b : Q.c₆ = P.c₆) : Q = P := by
  obtain ⟨c, d⟩ := c4_ne_zero_and_c6_ne_zero h
  have := u_ne_zero2 P
  obtain ⟨τ, v, _⟩ := Q
  obtain rfl : τ = _ := e
  simp only [SixthRootPoint.c₄, SixthRootPoint.c₆, div_eq_mul_inv] at a b c d
  rw [mul_right_inj' (left_ne_zero_of_mul c), _root_.inv_inj] at a
  rw [mul_right_inj' (left_ne_zero_of_mul d), _root_.inv_inj, pow_succ, a, pow_succ _ 2,
    mul_right_inj' (pow_ne_zero _ this)] at b
  subst b; rfl

theorem mulVec_ne_zero_of_isUnit_det (h : IsUnit M.det) {a} (ha : a ≠ 0) : M *ᵥ a ≠ 0 := fun z => ha (by
  rw [← one_mulVec a, ← nonsing_inv_mul _ h, ← mulVec_mulVec, z, mulVec_zero])

theorem translation_trans (h : GaloisTorsionMatrix σ P Q N M) (k : GaloisTorsionMatrix ρ Q R N M') : GaloisTorsionMatrix (σ.trans ρ) P R N (M' * M) :=
  ⟨(congrArg ρ h.1).trans k.1, (congrArg ρ h.2.1).trans k.2.1, det_mul M' M ▸ k.2.2.1.mul h.2.2.1, fun a ha =>
    (congrArg ρ (h.2.2.2 a ha)).trans ((k.2.2.2 _ (mulVec_ne_zero_of_isUnit_det h.2.2.1 ha)).trans (by rw [mulVec_mulVec]))⟩

theorem translation_symm (h : GaloisTorsionMatrix σ P Q N M) : GaloisTorsionMatrix σ.symm Q P N M⁻¹ :=
  have u := isUnit_nonsing_inv_det _ h.2.2.1
  ⟨σ.symm_apply_eq.2 h.1.symm, σ.symm_apply_eq.2 h.2.1.symm, u, fun a ha => σ.symm_apply_eq.2 (by
    rw [h.2.2.2 _ (mulVec_ne_zero_of_isUnit_det u ha), mulVec_mulVec, mul_nonsing_inv _ h.2.2.1, one_mulVec])⟩

theorem conjugate_j_of_translation (h : GaloisTorsionMatrix σ P Q N M) : σ (modularJ P.τ) = modularJ Q.τ := by rw [modularJ_eq, modularJ_eq, map_pow, h.1]

theorem frame_x_neg (h : 1 < N) (P : SixthRootPoint) (a) : P.x N (-a) = P.x N a := by
  have := Fact.mk h
  have := recursiveStep.weierstrass_p_transform N (-1) a P.τ
  rw [ModularGroup.SL_neg_smul, one_smul] at this
  simp [Matrix.map_neg, neg_mulVec] at this
  rw [SixthRootPoint.x, SixthRootPoint.x, this]

theorem pm (h : ∀ a, a ≠ 0 → M *ᵥ a = M' *ᵥ a ∨ M *ᵥ a = -(M' *ᵥ a)) : M = M' ∨ M = -M' := by
  have k : ∀ a, M *ᵥ a = M' *ᵥ a ∨ M *ᵥ a = -(M' *ᵥ a) := fun a => by
    by_cases z : a = 0
    exacts [.inl (by simp [z]), h a z]
  by_contra! n
  obtain ⟨a, ha⟩ := not_forall.1 (mt ext_iff_mulVec.2 n.1)
  obtain ⟨b, hb⟩ := not_forall.1 (mt ext_iff_mulVec.2 n.2)
  rw [neg_mulVec] at hb
  rcases k (a + b) with e | e <;> rw [mulVec_add, mulVec_add] at e
  · exact ha (by rwa [(k b).resolve_right hb, add_left_inj] at e)
  · exact hb (by rwa [(k a).resolve_left ha, neg_add, add_right_inj] at e)

theorem translation_matrix_eq_or_neg (S : TorsionIntegralDistinct) (n : 1 < N) (h : GaloisTorsionMatrix σ P Q N M) (k : GaloisTorsionMatrix σ P Q N M') : M = M' ∨ M = -M' :=
  pm fun a ha => (S ⊤ N Q n trivial trivial _ (mulVec_ne_zero_of_isUnit_det h.2.2.1 ha)).2 _ (mulVec_ne_zero_of_isUnit_det k.2.2.1 ha) (by
    rw [← h.2.2.2 a ha, ← k.2.2.2 a ha, sub_self]; exact zero_mem _)

theorem plane_norm_of_fixed_cell {p : ℕ} [Fact p.Prime] {φ A : ModMatrix p} (S : TorsionIntegralDistinct) (cm : WithoutComplexMultiplication2 P.τ) (h : GaloisNormalizes σ P.τ φ)
    (k : GaloisTorsionMatrix σ P P p A) : CommutesUpToScalar φ A := by
  obtain ⟨P₁, P₂, B, c, e1, e2, r, e⟩ := h
  have := u_ne_zero2 P
  have := u_ne_zero2 P₁
  have : GaloisTorsionMatrix σ P ⟨P₂.τ, P₂.u * σ (P.u / P₁.u), by
      rw [mul_pow, ← map_pow, div_pow, P.additional_joint_input_proof, P₁.additional_joint_input_proof, e1, div_self (latticeDisc_ne_zero _), map_one, mul_one,
        P₂.additional_joint_input_proof]⟩ p B := by
    simp only [GaloisTorsionMatrix, SixthRootPoint.c₄, SixthRootPoint.c₆, SixthRootPoint.x, mul_pow, ← div_div, e1] at r ⊢
    refine ⟨?_, ?_, r.2.2.1, fun a ha => ?_⟩
    · rw [← r.1, ← map_pow, ← map_div₀]; congr 1; field_simp
    · rw [← r.2.1, ← map_pow, ← map_div₀]; congr 1; field_simp
    · rw [← r.2.2.2 a ha, ← map_div₀]; congr 1; field_simp
  rw [eq_of_tau_c4_c6_eq cm (by exact e2) (this.1.symm.trans k.1) (this.2.1.symm.trans k.2.1)] at this
  rcases translation_matrix_eq_or_neg S (Fact.out : p.Prime).one_lt k this with rfl | rfl
  exacts [⟨c, e⟩, ⟨c, by simp [e]⟩]

theorem translation_reduce_mod_factor {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {M : ModMatrix (p * q)} (h : GaloisTorsionMatrix σ P Q _ M) :
    GaloisTorsionMatrix σ P Q p (M.map (ZMod.castHom (dvd_mul_right p q) (ZMod p))) := by
  have : NeZero p := ⟨hp.ne'⟩
  have : NeZero (p * q) := ⟨(mul_pos hp hq).ne'⟩
  have v : ∀ z : ZMod (p * q), (z * q).val = (ZMod.castHom (dvd_mul_right p q) (ZMod p) z).val * q := fun z => by
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective z
    rw [map_natCast, ← Nat.cast_mul, ZMod.val_natCast, ZMod.val_natCast, Nat.mul_mod_mul_right]
  have x : ∀ (P : SixthRootPoint) (a : Fin 2 → ZMod (p * q)),
      P.x p (ZMod.castHom (dvd_mul_right p q) (ZMod p) ∘ a) = P.x _ ((q : ZMod (p * q)) • a) := fun P a => by
    have : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
    simp only [SixthRootPoint.x, torsionWeierstrassP, torsionPoint, Pi.smul_apply, smul_eq_mul, mul_comm (q : ZMod (p * q)), v,
      Function.comp_apply]
    congr 2; push_cast; field_simp
  refine ⟨h.1, h.2.1, by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact h.2.2.1.map _, fun a ha => ?_⟩
  obtain ⟨a, rfl⟩ := (ZMod.castHom_surjective (dvd_mul_right p q)).comp_left a
  rw [show ∀ f : ZMod (p * q) →+* ZMod p, M.map f *ᵥ (f ∘ a) = f ∘ (M *ᵥ a) from fun f =>
    funext fun i => (RingHom.map_mulVec f M a i).symm, x, x, h.2.2.2 _ fun z => ha (funext fun i => ?_), mulVec_smul]
  have := v (a i)
  rw [mul_comm (a i), show q * a i = 0 from congrFun z i] at this
  simpa [hq.ne'] using this

theorem mul_mem_nonunits3 {a b : ℂ} (ha : a ∈ O) (hb : b ∈ O.nonunits) : a * b ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hb ⊢
  rw [map_mul]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff a).2 ha)).trans_lt hb

theorem nonunit_or_of_mul_nonunit {a b : ℂ} (h : a * b ∈ O.nonunits) : a ∈ O.nonunits ∨ b ∈ O.nonunits := by
  simp only [ValuationSubring.mem_nonunits_iff, map_mul] at h ⊢
  by_contra! n
  exact h.not_ge (one_le_mul n.1 n.2)

theorem root_of_unity_eq_one_of_congruent {z : ℂ} {n : ℕ} (hn : (n : ℂ)⁻¹ ∈ O) (n0 : n ≠ 0) (h : z ^ n = 1) (k : z - 1 ∈ O.nonunits) : z = 1 := by
  by_contra e
  have localLift : z ∈ O := by simpa using add_mem (O.nonunits_subset k) O.one_mem
  have s := (mul_eq_zero.1 ((geom_sum_mul z n).trans (sub_eq_zero.2 h))).resolve_right (sub_ne_zero.2 e)
  have := mul_mem_nonunits3 hn (sum_mem (S := O.nonunits) (t := Finset.range n) (f := fun i => z ^ i - 1) fun i _ =>
    geom_sum_mul z i ▸ mul_mem_nonunits3 (sum_mem fun _ _ => pow_mem localLift _) k)
  simp [s, n0, ValuationSubring.mem_nonunits_iff] at this

def FixesTorsionXModuloNonunits (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) (P : SixthRootPoint) (N : ℕ) : Prop :=
  ∀ a, a ≠ 0 → σ (P.x N a) - P.x N a ∈ O.nonunits

theorem target_matches (S : TorsionIntegralDistinct) (n : 1 < N) (o : (6 * N : ℂ)⁻¹ ∈ O) (c : P.c₄ ∈ O) (e : Q.τ = P.τ) (h : GaloisTorsionMatrix σ P Q N M)
    (i : FixesTorsionXModuloNonunits O σ P N) : (M ^ 6 = 1 ∨ M ^ 6 = -1) ∧ (Q = P ↔ M = 1 ∨ M = -1) := by
  have := Fact.mk n
  have u := u_ne_zero2 P
  have z : (Q.u / P.u) ^ 6 = 1 := by rw [div_pow, Q.additional_joint_input_proof, P.additional_joint_input_proof, e, div_self (latticeDisc_ne_zero _)]
  have localLift : Q.u / P.u ∈ O := (O.valuation_le_one_iff _).1 ((pow_eq_one_iff_of_nonneg zero_le (n := 6) (by norm_num)).1
    (by rw [← map_pow, z, map_one])).le
  have k : ∀ a, a ≠ 0 → P.x N (M *ᵥ a) - Q.u / P.u * P.x N a ∈ O.nonunits := fun a ha => by
    have := u_ne_zero2 Q
    convert mul_mem_nonunits3 localLift (i a ha) using 1
    rw [h.2.2.2 a ha]; simp only [SixthRootPoint.x, e]; field_simp
  have d : ∀ m, IsUnit (M ^ m).det := fun m => det_pow M m ▸ h.2.2.1.pow m
  have w : ∀ m a, a ≠ 0 → P.x N ((M ^ m) *ᵥ a) - (Q.u / P.u) ^ m * P.x N a ∈ O.nonunits := fun m a ha => by
    induction m with
    | zero => simp
    | succ m ih =>
      convert add_mem (k _ (mulVec_ne_zero_of_isUnit_det (d m) ha)) (mul_mem_nonunits3 localLift ih) using 1
      rw [mulVec_mulVec, pow_succ']; ring
  have f : ∀ m, (Q.u / P.u) ^ m = 1 → M ^ m = 1 ∨ M ^ m = -1 := fun m r => pm fun a ha => by
    simpa using (S O N P n o c _ (mulVec_ne_zero_of_isUnit_det (d m) ha)).2 a ha (by simpa [r] using w m a ha)
  refine ⟨f 6 z, fun r => by simpa using f 1 (by simp [r, u]), fun r => ?_⟩
  have t : ∀ a, P.x N (M *ᵥ a) = P.x N a := fun a => by rcases r with r | r <;> simp [r, neg_mulVec, frame_x_neg n]
  have a0 : (![1, 0] : Fin 2 → ZMod N) ≠ 0 := by simp
  have a1 : (![0, 1] : Fin 2 → ZMod N) ≠ 0 := by simp
  have : Q.u / P.u = 1 := root_of_unity_eq_one_of_congruent (n := 6) (by
    convert mul_mem o (natCast_mem O N) using 1
    have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp; simp) (by norm_num) z ((nonunit_or_of_mul_nonunit (b := P.x N ![1, 0] - P.x N ![0, 1]) (by
      convert sub_mem (k _ a1) (k _ a0) using 1
      rw [t, t]; ring)).resolve_right fun m => by simpa using (S O N P n o c _ a0).2 _ a1 m)
  obtain ⟨τ, v, _⟩ := Q
  obtain rfl : τ = _ := e
  obtain rfl : v = P.u := (div_eq_one_iff_eq u).1 this
  rfl

end LargeGaloisImages.H
