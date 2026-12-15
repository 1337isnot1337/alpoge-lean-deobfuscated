/- Reading edition
Establishes uniqueness up to sign for compatible matrices of equal determinant at non-CM
points and develops prime reduction and conjugation results for these matrices.
-/

module
public import P.AdditionalResults.C.CompatibleMatricesAndGaussianBounds
public import P.Consequences.J.JInvariantCorePropertiesBundlePart2
public import P.Consequences.L.LatticeInvariantsAsEisensteinPart2

@[expose] public section

open ArithmeticResults UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace LargeGaloisImages.D
open H
variable {X Y B : EntrywiseBound} {s t s' t' : ℍ} {σ : ℂ ≃+* ℂ}

theorem exists_frame_tau (t : ℍ) : ∃ P : SixthRootPoint, P.τ = t :=
  let ⟨u, h⟩ := IsAlgClosed.exists_pow_nat_eq (latticeDiscriminant t) (n := 6) (by norm_num); ⟨⟨t, u, h⟩, rfl⟩

theorem c4_cube_eq_j (P : SixthRootPoint) : P.c₄ ^ 3 = modularJ P.τ := by
  rw [← lattice_j_eq_modular_j, latticeJ, ← P.additional_joint_input_proof, SixthRootPoint.c₄]; ring

theorem c6_sq_eq_j_sub_1728 (P : SixthRootPoint) : P.c₆ ^ 2 = modularJ P.τ - 1728 := by
  have := latticeDisc_ne_zero P.τ
  rw [← lattice_j_eq_modular_j, latticeJ, SixthRootPoint.c₆, div_pow, ← pow_mul, P.additional_joint_input_proof, div_sub' this]
  rw [latticeDiscriminant]; ring

theorem exists_root_of_unity_div_of_pow_eq {a b : ℂ} {n : ℕ} (h : a ^ (n + 1) = b ^ (n + 1)) : ∃ w, w ^ (n + 1) = 1 ∧ a = b / w := by
  rcases eq_or_ne a 0 with rfl | z
  · exact ⟨1, by simp, by simp [pow_eq_zero_iff n.succ_ne_zero |>.1 (h.symm.trans (by simp))]⟩
  have z' := pow_ne_zero (n + 1) z
  have : b ≠ 0 := fun e => z' (by simp [h, e])
  exact ⟨b / a, by rw [div_pow, ← h, div_self z'], by field_simp⟩

theorem exists_frame_conj_of_j_conj (P : SixthRootPoint) (h : σ (modularJ P.τ) = modularJ t) : ∃ Q : SixthRootPoint, Q.τ = t ∧ σ P.c₄ = Q.c₄ ∧ σ P.c₆ = Q.c₆ := by
  obtain ⟨Q, rfl⟩ := exists_frame_tau t
  obtain ⟨w, hWidthBound, two_mul_dist_le_of_geodesics⟩ := exists_root_of_unity_div_of_pow_eq (n := 2) (a := σ P.c₄) (b := Q.c₄) (by rw [← map_pow, c4_cube_eq_j, c4_cube_eq_j, h])
  obtain ⟨e, e1, e2⟩ := exists_root_of_unity_div_of_pow_eq (n := 1) (a := σ P.c₆) (b := Q.c₆) (by
    rw [← map_pow, c6_sq_eq_j_sub_1728, c6_sq_eq_j_sub_1728, map_sub, h, map_ofNat])
  refine ⟨⟨Q.τ, Q.u * (e * w ^ 2), ?_⟩, rfl, two_mul_dist_le_of_geodesics.trans ?_, e2.trans ?_⟩
  · rw [← Q.additional_joint_input_proof]; grind
  · rw [SixthRootPoint.c₄, SixthRootPoint.c₄, div_div]; grind
  · rw [SixthRootPoint.c₆, SixthRootPoint.c₆, div_div]; grind

theorem exists_compatible_of_det_pos (s : ℍ) (h : 0 < X.det) : ∃ t, IsMobiusTransform X s t := by
  have z : (X 1 0 : ℂ) * s + X 1 1 ≠ 0 := fun z => by
    have a : X 1 0 = 0 := by simpa [s.im_ne_zero] using congrArg Complex.im z
    have b : X 1 1 = 0 := by simpa [a] using z
    simp [det_fin_two, a, b] at h
  refine ⟨⟨(X 0 0 * s + X 0 1) / (X 1 0 * s + X 1 1), ?_⟩, h, (mul_div_cancel₀ _ z).symm⟩
  rw [Complex.div_im, ← sub_div]
  refine div_pos ((mul_pos (Int.cast_pos.2 h : (0 : ℝ) < _) s.im_pos).trans_eq ?_) (Complex.normSq_pos.2 z)
  simp [det_fin_two]; ring

theorem modularJ_eq (h : IsMobiusTransform X s t) (e : X.det = 1) : modularJ s = modularJ t :=
  (j_surjective_and_orbits.2 _ _).2 ⟨⟨X, e⟩, affineCompatible_target_unique (ModularAction.affine_compatible_smul ⟨X, e⟩ s) h⟩

theorem _root_.ArithmeticResults.IsMobiusTransform.mul_comp2 (h : IsMobiusTransform X t t') (h' : IsMobiusTransform Y s t) : IsMobiusTransform (X * Y) s t' :=
  ModularAction.IsMobiusTransform.mul h h'

theorem det_smul_two (k : ℤ) (X : EntrywiseBound) : (k • X).det = k ^ 2 * X.det := by rw [det_smul, Fintype.card_fin]

theorem affine_compatible_one3 (s : ℍ) : IsMobiusTransform 1 s s := ⟨by simp, by simp⟩

theorem non_cm_of_affine_compatible (c : WithoutComplexMultiplication2 s) (h : IsMobiusTransform X s t) : WithoutComplexMultiplication2 t := fun Y y => by
  obtain ⟨k, e⟩ := c _ ((affineCompatible_adjugate2 h).mul_comp2 (y.mul_comp2 h))
  have e2 : X.det ^ 2 • Y = (X.det * k) • (1 : EntrywiseBound) := by
    have := congrArg (fun Z => X * Z * X.adjugate) e
    simp only [← Matrix.mul_assoc, mul_adjugate, Matrix.mul_assoc _ X, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, smul_smul] at this
    rw [sq, this, mul_comm]
  have d := pow_ne_zero 2 h.1.ne'
  have a := congrFun (congrFun e2 0) 0
  exact ⟨Y 0 0, smul_right_injective _ d (by
    simp only [Matrix.smul_apply, smul_eq_mul, one_apply_eq, mul_one] at a
    simp only [e2, smul_smul, a])⟩

theorem exists_smul_of_primitive_compatible (c : WithoutComplexMultiplication2 s) (pr : IsPrimitiveMatrix X) (h : IsMobiusTransform X s t) (h' : IsMobiusTransform Y s t) :
    ∃ k : ℤ, Y = k • X ∧ Y.det = k ^ 2 * X.det :=
  let ⟨k, _, e⟩ := exists_smul_of_compatible_primitive c pr h h'; ⟨k, e, e ▸ det_smul_two _ _⟩

theorem primitive_det_dvd (c : WithoutComplexMultiplication2 s) (pr : IsPrimitiveMatrix X) (h : IsMobiusTransform X s t) (h' : IsMobiusTransform Y s t) : X.det ∣ Y.det :=
  let ⟨_, _, e⟩ := exists_smul_of_primitive_compatible c pr h h'; e ▸ dvd_mul_left _ _

theorem eq_or_eq_neg_of_primitive_det_eq (c : WithoutComplexMultiplication2 s) (pr : IsPrimitiveMatrix X) (h : IsMobiusTransform X s t) (h' : IsMobiusTransform Y s t) (d : Y.det = X.det) :
    Y = X ∨ Y = -X := by
  obtain ⟨k, e, f⟩ := exists_smul_of_primitive_compatible c pr h h'
  rw [d, eq_comm, mul_eq_right₀ h.1.ne', sq_eq_one_iff] at f
  exact f.imp (by simp [e, ·]) (by simp [e, ·])

theorem exists_primitive_compatible2 (h : IsMobiusTransform X s t) : ∃ Y, IsPrimitiveMatrix Y ∧ IsMobiusTransform Y s t := by
  obtain ⟨k, Y, a, b, rfl⟩ := exists_primitive_smul h.1.ne'
  exact ⟨Y, b, (affineCompatible_smul_iff a).1 h⟩

theorem adjugate_adjugate_two {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) : A.adjugate.adjugate = A := by
  simp [adjugate_adjugate']

theorem det_adjugate_two : X.adjugate.det = X.det := by simp [det_adjugate]

theorem primitive_adjugate (h : IsPrimitiveMatrix X) : IsPrimitiveMatrix X.adjugate := fun k Y e =>
  h k Y.adjugate (by rw [← adjugate_adjugate_two X, e, adjugate_smul]; simp)

theorem primitive_of_squarefree_det (h : Squarefree X.det) : IsPrimitiveMatrix X := fun k Y e => h k ⟨Y.det, by rw [e, det_smul_two, sq]⟩

theorem non_cm_of_conjugate_j (hC : GaloisConjugateTorsion) (c : WithoutComplexMultiplication2 s) (h : σ (modularJ s) = modularJ t) : WithoutComplexMultiplication2 t := by
  obtain ⟨P, rfl⟩ := exists_frame_tau s
  obtain ⟨Q, rfl, a, b⟩ := exists_frame_conj_of_j_conj P h
  exact ((hC σ P).2 Q c a b).1

theorem move (hI : GaloisTransportOfMatrices) (c : WithoutComplexMultiplication2 s) (h : IsMobiusTransform X s t) (a : σ (modularJ s) = modularJ s') (b : σ (modularJ t) = modularJ t') :
    ∃ Y, IsMobiusTransform Y s' t' ∧ Y.det = X.det ∧ (IsPrimitiveMatrix X → IsPrimitiveMatrix Y) := by
  obtain ⟨P, rfl⟩ := exists_frame_tau s
  obtain ⟨Q, rfl⟩ := exists_frame_tau t
  obtain ⟨P', rfl⟩ := exists_frame_tau s'
  obtain ⟨Q', rfl⟩ := exists_frame_tau t'
  exact (hI σ P Q P' Q' X c h a b).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

theorem conjugate_j_of_translation {P P' : SixthRootPoint} {N : ℕ} {M : ModMatrix N} (h : GaloisTorsionMatrix σ P P' N M) : σ (modularJ P.τ) = modularJ P'.τ := by
  rw [← c4_cube_eq_j, map_pow, h.1, c4_cube_eq_j]

variable {l : ℕ} [Fact l.Prime]

theorem target_matches {A U V : ModMatrix l} (a : A ≠ 0) (u : U * A = 0) (v : V * A = 0) : U * V.adjugate = 0 := by
  obtain ⟨i, j, n⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! z
    exact a (ext z)
  have u0 := congrFun (congrFun u 0) j
  have u1 := congrFun (congrFun u 1) j
  have v0 := congrFun (congrFun v 0) j
  have v1 := congrFun (congrFun v 1) j
  simp only [mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at u0 u1 v0 v1
  ext x y
  refine (mul_eq_zero_iff_left n).1 ?_
  fin_cases i <;> fin_cases x <;> fin_cases y <;> simp [adjugate_fin_two, mul_apply, -mul_eq_zero] <;> grind

theorem reduction_eq_zero_iff_exists_smul : reduceMod l X = 0 ↔ ∃ W, X = (l : ℤ) • W :=
  ⟨fun h => ⟨fun i j => X i j / l, ext fun i j => (Int.mul_ediv_cancel'
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 (congrFun (congrFun h i) j))).symm⟩,
    by rintro ⟨W, rfl⟩; rw [reduce_smul3]; simp⟩

theorem int_prime_of_fact_prime (l : ℕ) [h : Fact l.Prime] : Prime (l : ℤ) := Nat.prime_iff_prime_int.1 h.out

theorem periods_ne_zero (h : IsPrimitiveMatrix X) : reduceMod l X ≠ 0 := fun z => let ⟨W, e⟩ := reduction_eq_zero_iff_exists_smul.1 z; (int_prime_of_fact_prime l).not_isUnit (h _ W e)

theorem exists_compatible_div_of_reduction_zero (h : IsMobiusTransform X s t) (z : reduceMod l X = 0) :
    ∃ W, IsMobiusTransform W s t ∧ X = (l : ℤ) • W ∧ X.det = l ^ 2 * W.det := by
  obtain ⟨W, rfl⟩ := reduction_eq_zero_iff_exists_smul.1 z
  exact ⟨W, (affineCompatible_smul_iff (int_prime_of_fact_prime l).ne_zero).1 h, rfl, det_smul_two _ _⟩

theorem reduce_mul_adjugate_eq_zero (h : (l : ℤ) ∣ X.det) : reduceMod l X * (reduceMod l X).adjugate = 0 := by
  rw [mul_adjugate, det_reduce, (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 h, zero_smul]

theorem exists_kernel_matrix_of_det_eq_zero {A : ModMatrix l} (h : A.det = 0) : ∃ B : EntrywiseBound, B.det = l ∧ reduceMod l B 0 = 0 ∧ reduceMod l B * A = 0 := by
  obtain ⟨w, n, e⟩ := exists_vecMul_eq_zero_iff.2 h
  have e := congrFun e
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at e
  by_cases z : w 1 = 0
  · have : w 0 ≠ 0 := fun y => n (by ext i; fin_cases i <;> assumption)
    refine ⟨!![0, -l; 1, 0], by simp, by ext i; fin_cases i <;> simp, ext fun i j => ?_⟩
    have := e j
    fin_cases i <;> simp_all [mul_apply]
  · refine ⟨!![l, 0; (w 0 / w 1).val, 1], by simp, by ext i; fin_cases i <;> simp, ext fun i j => ?_⟩
    have := e j
    fin_cases i <;> simp [mul_apply]
    grind

theorem exists_conjugate_translationBound (hC : GaloisConjugateTorsion) (hI : GaloisTransportOfMatrices) {P P' : SixthRootPoint} {M : ModMatrix l} (c : WithoutComplexMultiplication2 P.τ) (h : IsMobiusTransform X P.τ t)
    (r : GaloisTorsionMatrix σ P P' l M) (e : σ (modularJ t) = modularJ t') : ∃ (Q Q' : SixthRootPoint) (M' : ModMatrix l) (Y : EntrywiseBound) (k : ZMod l), Q.τ = t ∧
      Q'.τ = t' ∧ GaloisTorsionMatrix σ Q Q' l M' ∧ IsMobiusTransform Y P'.τ t' ∧ Y.det = X.det ∧ k ≠ 0 ∧ M' * reduceMod l X = k • (reduceMod l Y * M) := by
  obtain ⟨Q, rfl⟩ := exists_frame_tau t
  obtain ⟨Q', rfl, a, b⟩ := exists_frame_conj_of_j_conj Q e
  obtain ⟨M', r', -⟩ := ((hC σ Q).2 Q' (non_cm_of_affine_compatible c h) a b).2 l Fact.out
  obtain ⟨Y, y, d, -, f⟩ := hI σ P Q P' Q' X c h (conjugate_j_of_translation r) e
  rcases f l M M' Fact.out r r' with f | f
  · exact ⟨Q, Q', M', Y, 1, rfl, rfl, r', y, d, by simp, by simp [f]⟩
  · exact ⟨Q, Q', M', Y, -1, rfl, rfl, r', y, d, by simp, by simp [f]⟩

theorem exists_intertwiner_of_fixed_j (hC : GaloisConjugateTorsion) (hI : GaloisTransportOfMatrices) {P P' : SixthRootPoint} {M : ModMatrix l} (c : WithoutComplexMultiplication2 P.τ) (h : IsMobiusTransform X P.τ t)
    (pr : IsPrimitiveMatrix X) (u : P'.τ = P.τ) (r : GaloisTorsionMatrix σ P P' l M) (e : σ (modularJ t) = modularJ t) :
    ∃ (Q Q' : SixthRootPoint) (M' : ModMatrix l) (k : ZMod l), Q.τ = t ∧ Q'.τ = t ∧ GaloisTorsionMatrix σ Q Q' l M' ∧
      M' * reduceMod l X = k • (reduceMod l X * M) := by
  obtain ⟨Q, Q', M', Y, k, a, b, r', y, -, -, f⟩ := exists_conjugate_translationBound hC hI c h r e
  obtain ⟨n, -, rfl⟩ := exists_smul_of_compatible_primitive c pr h (u ▸ y)
  exact ⟨Q, Q', M', k * n, a, b, r', by rw [f, reduce_smul3, Matrix.smul_mul, smul_smul]⟩

end LargeGaloisImages.D
