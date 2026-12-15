/- Reading edition
Proves linear-algebra facts used for Lie automorphisms, namely nilpotency from bracket
relations, highest-weight vanishing, semisimplicity via separable minimal polynomials,
Jordan decompositions of ad-elements and a Jacobson–Morozov style factorization.
-/

import P.PureShimura.K.KillingFormJacobsonMorozovTriples
import P.PureShimura.S.SemisimplicityAndGeneralPositionStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix PureShimura2.L PureShimura2.FiniteGrowthAlgebra.evalSup Polynomial
open IsNilpotent (exp)
variable {K : Type} [Field K] [CharZero K]
theorem isNilpotent_of_lowering_relation {A : Type} [Ring A] [Algebra K A] [FiniteDimensional K A] {H F : A} (h : H * F = F * H - (2 : K) • F) :
    IsNilpotent F := by
  have k : ∀ m : ℕ, H * F ^ m - F ^ m * H = (-2 * m : K) • F ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← mul_assoc, eq_add_of_sub_eq ih, add_mul, mul_assoc _ H, h, mul_sub, mul_smul_comm, smul_mul_assoc, ← mul_assoc]
      push_cast
      module
  by_contra a
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (-2 * m : K)) (fun i j e => by simpa using e) (fun m => ?_)
    (Module.End.finite_hasEigenvalue (LinearMap.mulLeft K H - LinearMap.mulRight K H))
  exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (k m), fun e => a ⟨m, e⟩⟩
theorem eq_zero_of_raising_kernel {V : Type} [AddCommGroup V] [Module K V] {E F H : Module.End K V} (h1 : ∀ v, E (F v) = F (E v) + H v)
    (h2 : ∀ v, E (H v) = H (E v) - (2 : K) • E v) (h3 : ∀ v, H (F v) = F (H v) - (2 : K) • F v) (n : IsNilpotent F) {W : Set V}
    (w : ∀ v ∈ W, ∀ i : ℕ, H v - (i : K) • v ∈ W ∧ (H v = (i : K) • v → v = 0)) : ∀ v ∈ W, E v = 0 → v = 0 := by
  have a : ∀ (i : ℕ) v, H ((F ^ i) v) = (F ^ i) (H v) - (2 * i : K) • (F ^ i) v := fun i v => by
    induction i with
    | zero => simp
    | succ i ih =>
      simp only [pow_succ', Module.End.mul_apply, h3, ih, map_sub, map_smul]
      push_cast
      module
  have b : ∀ (i : ℕ) v, E v = 0 → E ((F ^ (i + 1)) v) = (i + 1 : K) • (F ^ i) (H v - (i : K) • v) := fun i v e => by
    induction i with
    | zero => simp [h1, e]
    | succ i ih =>
      rw [pow_succ', Module.End.mul_apply, h1, ih, a]
      simp only [pow_succ', Module.End.mul_apply, map_sub, map_smul]
      push_cast
      module
  have c : ∀ m : ℕ, ∀ v ∈ W, E v = 0 → (F ^ m) v = 0 → v = 0 := fun m => by
    induction m with
    | zero => exact fun _ _ _ e => e
    | succ m ih =>
      refine fun v s e f => (w v s m).2 (sub_eq_zero.1 (ih _ (w v s m).1 (by simp [h2, e]) ?_))
      have := b m v e
      rw [f, map_zero] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (Nat.cast_add_one_ne_zero m)
  obtain ⟨m, hm⟩ := n
  exact fun v s e => c m v s e (by rw [hm]; rfl)
variable {n : ℕ} {L : LieLattice2 n}
omit [CharZero K] in
theorem minpoly_toLinAlgEquiv (g : SquareMatrix n K) : minpoly K (toLinAlgEquiv' g) = minpoly K g := minpoly.algEquiv_eq toLinAlgEquiv' g
theorem separable_minpoly_iff_isSemisimple {g : SquareMatrix n K} : tripleNormLimit g ↔ Module.End.IsSemisimple (toLinAlgEquiv' g) :=
  ⟨fun h => Module.End.isSemisimple_of_squarefree_aeval_eq_zero h.squarefree (minpoly_toLinAlgEquiv g ▸ minpoly.aeval _ _),
    fun h => PerfectField.separable_iff_squarefree.2 (minpoly_toLinAlgEquiv g ▸ h.minpoly_squarefree)⟩
theorem tripleNormLimit.mulVec_eq_smul_of_sub_eq_nilpotent {g : SquareMatrix n K} (h : tripleNormLimit g) (c : K) {N : SquareMatrix n K} (hNilpotent4 : IsNilpotent N) (k : Commute g N) {v : Vec2 n K}
    (e : g *ᵥ v - c • v = N *ᵥ v) : g *ᵥ v = c • v :=
  sub_eq_zero.1 (eq_zero_of_semisimple_eq_nilpotent (D := toLinAlgEquiv' g - algebraMap K _ c) (M := toLinAlgEquiv' N)
    (Module.End.isSemisimple_sub_algebraMap_iff.2 (separable_minpoly_iff_isSemisimple.1 h)) (hNilpotent4.map toLinAlgEquiv')
    ((k.map toLinAlgEquiv').sub_left (Algebra.commutes c _)) (β := v) (by simpa using e) :)
theorem tripleNormLimit.eq_zero_of_zsmul_eq_zero {g : SquareMatrix n K} (h : tripleNormLimit g) (c : K) {v : Vec2 n K} (e : g *ᵥ (g *ᵥ v - c • v) = c • (g *ᵥ v - c • v)) :
    g *ᵥ v = c • v := by
  obtain ⟨q, a, b, d⟩ := exists_invariant_complement_of_kernel (separable_minpoly_iff_isSemisimple.1 h) (toLinAlgEquiv' g - algebraMap K (Module.End K (Vec2 n K)) c :) fun v e => by
    simpa [mulVec_sub, mulVec_smul] using congrArg (g *ᵥ ·) e
  obtain ⟨w, m, k⟩ := d v
  refine sub_eq_zero.1 (b (g *ᵥ v - c • v) ?_ (by simpa [sub_eq_zero, -map_sub] using e))
  exact (show _ = g *ᵥ v - c • v from k) ▸ q.sub_mem (a w m) (q.smul_mem c m)
theorem exists_jordan_decomposition_ad (u : (killingMatrix2 L K).det ≠ 0) (h : Vec2 n K) : ∃ (s : Vec2 n K) (N : SquareMatrix n K), tripleNormLimit (ad L K s) ∧ IsNilpotent N ∧
    ad L K h = ad L K s + N ∧ ∀ x, Commute x (ad L K h) → Commute x N := by
  obtain ⟨m, m1, s, -, hNilpotent, s2, e⟩ := Module.End.exists_isNilpotent_isSemisimple (f := toLinAlgEquiv' (ad L K h))
  obtain ⟨N, rfl⟩ := toLinAlgEquiv'.surjective m
  obtain ⟨S, rfl⟩ := toLinAlgEquiv'.surjective s
  have c : ∀ x, Commute x (ad L K h) → Commute x N := fun x a => toLinAlgEquiv'.injective (by
    rw [map_mul, map_mul]
    exact Algebra.commute_of_mem_adjoin_singleton_of_commute m1 (a.map toLinAlgEquiv'))
  rw [← map_add, EmbeddingLike.apply_eq_iff_eq, add_comm] at e
  have n : IsNilpotent N := (IsNilpotent.map_iff toLinAlgEquiv'.injective).1 hNilpotent
  have k : Commute S N := by
    rw [eq_sub_of_add_eq e.symm]
    exact (c _ (Commute.refl _)).sub_left (Commute.refl N)
  have q := (separable_minpoly_iff_isSemisimple.2 s2).squarefree
  have z := minpoly.aeval K S
  obtain ⟨s, rfl⟩ := tripleUltrafilter u (δ := S) fun x => by
    have := eq_zero_of_semisimple_eq_nilpotent (D := hP5 S + rightMulAction2 S - mulLeftLin S) (M := mulLeftLin N - (hP5 N + rightMulAction2 N)) (β := adLinear L K)
      (Module.End.IsSemisimple.sub_of_commute ((commute_leftMul_precomp S S).add_right (commute_leftMul_rightMul S S)).symm
        (Module.End.IsSemisimple.add_of_commute (hCompatSymm S S) (isAction_left.hSignSq q z) (lin_spec.hSignSq q z)) (isAction_right.hSignSq q z))
      (((commute_leftMul_precomp N N).add_right (commute_leftMul_rightMul N N)).isNilpotent_sub (isAction_right.empty2 n) ((hCompatSymm N N).isNilpotent_add (isAction_left.empty2 n) (lin_spec.empty2 n)))
      ((((commute_leftMul_precomp N S).symm.sub_right ((isAction_left.mul_eq_smul_one_of_reverse k).add_right (hCompatSymm S N))).add_left
        ((commute_leftMul_rightMul N S).symm.sub_right ((hCompatSymm N S).symm.add_right (lin_spec.mul_eq_smul_one_of_reverse k)))).sub_left
        ((isAction_right.mul_eq_smul_one_of_reverse k).sub_right ((commute_leftMul_precomp S N).add_right (commute_leftMul_rightMul S N)))) (LinearMap.ext fun x => by
        have := ad_bracket_eq_commutator (L := L) h x
        rw [e, add_mulVec, ad_add] at this
        simp only [LinearMap.sub_apply, LinearMap.add_apply, leftMulOp_apply, precompOp_apply, rightMulOp_apply, ← ad_eq_ad_linear]
        rw [eq_sub_of_add_eq this]
        noncomm_ring)
    have := LinearMap.congr_fun this x
    simp only [LinearMap.sub_apply, LinearMap.add_apply, leftMulOp_apply, precompOp_apply, rightMulOp_apply, ← ad_eq_ad_linear, LinearMap.zero_apply] at this
    exact eq_sub_of_add_eq (sub_eq_zero.1 this)
  exact ⟨s, N, separable_minpoly_iff_isSemisimple.2 s2, n, e, c⟩
theorem commute_of_commute_exp {A : Type} [Ring A] [Algebra ℚ A] {x y : A} (a : IsNilpotent x) (k : Commute y (exp x)) : Commute y x := by
  obtain ⟨m, hm⟩ := a.isNilpotent_exp_sub_one
  obtain ⟨N, n1, hNSpec, hNAux⟩ := exists_nilpotent_log_of_one_add m (exp x - 1) (by rw [pow_succ, hm, zero_mul])
  have c := hNAux x ((commute_exp (Commute.refl x)).sub_right (Commute.one_right x))
  have z := c.neg_left.isNilpotent_add a.neg n1
  obtain ⟨d, d1, d2⟩ := exp_mulVec_of_sq_nilpotent z
  rw [IsNilpotent.exp_add_of_commute c.neg_left a.neg n1, hNSpec, add_sub_cancel, IsNilpotent.exp_neg_mul_exp_self a, add_assoc,
    left_eq_add, mul_assoc, ← mul_one_add, ((d2 _ (Commute.refl _)).isNilpotent_mul_right z).isUnit_one_add.mul_left_eq_zero,
    neg_add_eq_zero] at d1
  exact d1 ▸ hNAux y (k.sub_right (Commute.one_right y))
theorem congruence_invariant_ideal_of_inputs {S : SquareMatrix n K} (h : ∀ v, (∀ i : ℤ, ∃ w, v = S *ᵥ w - (i : K) • w) → v = 0) :
    ∃ s : Finset ℤ, aeval S (∏ i ∈ s, (X - C i : ℤ[X])) = 0 := by
  classical
  have f := (Module.End.finite_hasEigenvalue (toLinAlgEquiv' S)).preimage (f := Int.cast) Int.cast_injective.injOn
  refine ⟨f.toFinset, mulVec_injective (funext fun v => (h _ fun i => ?_).trans (zero_mulVec v).symm)⟩
  by_cases m : i ∈ f.toFinset
  · refine ⟨aeval S (∏ j ∈ f.toFinset.erase i, (X - C j : ℤ[X])) *ᵥ v, ?_⟩
    rw [← Finset.mul_prod_erase _ _ m, map_mul, ← mulVec_mulVec, map_sub, aeval_X, aeval_C, sub_mulVec,
      Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, Int.cast_smul_eq_zsmul]
  · obtain ⟨w, e⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero
      (toLinAlgEquiv' S - algebraMap K (Module.End K (Vec2 n K)) i :)).2 fun w e => by_contra fun z => m (f.mem_toFinset.2
        (Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 (sub_eq_zero.1 e), z⟩))) _
    exact ⟨w, e.symm⟩
theorem det_killingMatrix_ne_zero_of_rat (u : (killingMatrix2 L ℚ).det ≠ 0) : (killingMatrix2 L K).det ≠ 0 := by
  rw [show killingMatrix2 L K = (Rat.castHom K).mapMatrix (killingMatrix2 L ℚ) from Matrix.ext fun i j => by simp [killingMatrix2], ← RingHom.map_det]
  exact (_root_.map_ne_zero _).2 u
theorem exists_jacobson_morozov_decomposition (u : (killingMatrix2 L ℚ).det ≠ 0) {g : SquareMatrix n K} (a : Lie.isAutomorphismMatrix L g) : ∃ (s : SquareMatrix n K) (e h : Vec2 n K),
    (∃ t : Finset ℤ, aeval (ad L K h) (∏ i ∈ t, (X - C i : ℤ[X])) = 0) ∧ ad L K h *ᵥ e = (2 : K) • e ∧ IsNilpotent (ad L K e) ∧
    g = s * exp (ad L K e) ∧ Commute s (ad L K h) ∧ Commute s (ad L K e) ∧ (e = 0 → tripleNormLimit g) ∧
    (∀ x, Commute x g → Commute x (ad L K e)) ∧
    ∀ x (k : ℤ), k < 0 → Commute x (ad L K e) → ad L K h * x - x * ad L K h = (k : K) • x → x = 0 := by
  obtain ⟨s, e, h, f, s1, s2, hSAux, hNilpotent4, e1, e2, hDualBound, hScaledLe, hTagCapacity, hFirstCardLe⟩ := FiniteGrowthAlgebra.evalSup.jordan_sl2_decomposition _ L K u g a
  obtain ⟨h', N, t1, t2, hHPrimeSpec, hNRest⟩ := exists_jordan_decomposition_ad (det_killingMatrix_ne_zero_of_rat u) h
  simp only [Lie.monoElt] at hScaledLe hTagCapacity hFirstCardLe
  have cN : Commute (ad L K h') N := by
    rw [eq_sub_of_add_eq hHPrimeSpec.symm]
    exact (hNRest _ (Commute.refl _)).sub_left (Commute.refl N)
  have sq : ∀ (c : K) v, ad L K h *ᵥ v = c • v → ad L K h' *ᵥ v = c • v := fun c v e => t1.mulVec_eq_smul_of_sub_eq_nilpotent c t2.neg cN.neg_right (by
    rw [← e, hHPrimeSpec, add_mulVec, neg_mulVec, sub_add_cancel_left])
  have r1 : ad L K e * ad L K f = ad L K f * ad L K e + ad L K h := by rw [← hScaledLe, ad_bracket_eq_commutator, add_sub_cancel]
  have r2 : ∀ {h}, ad L K h *ᵥ e = (2 : K) • e → ad L K e * ad L K h = ad L K h * ad L K e - (2 : K) • ad L K e := fun b => by
    rw [← ad_smul, ← b, ad_bracket_eq_commutator, sub_sub_cancel]
  have hAdComm : ad L K h * ad L K f = ad L K f * ad L K h - (2 : K) • ad L K f := by
    rw [← ad_smul, sub_eq_add_neg, ← ad_neg, ← hFirstCardLe, ad_bracket_eq_commutator, add_sub_cancel]
  have cs : ∀ {x}, s *ᵥ x = x → Commute s (ad L K x) := fun {x} b => (s1.2 x).trans (by rw [b])
  have ch : Commute s (ad L K h) := cs (by rw [← hScaledLe, harm.monoElt s1.2, e2, hDualBound])
  have cH : Commute (ad L K h') (ad L K h) := hHPrimeSpec ▸ (Commute.refl _).add_right cN
  refine ⟨s, e, h', congruence_invariant_ideal_of_inputs fun v w => ?_, sq _ _ hTagCapacity, hNilpotent4, e1, ?_, cs e2, fun z => ?_, fun x c => commute_of_commute_exp hNilpotent4 ?_, fun x k hk c d => ?_⟩
  · let W := {v | ∀ i : ℤ, ∃ w, v = ad L K h' *ᵥ w - (i : K) • w}
    have p := eq_zero_of_raising_kernel (W := W) (E := toLin' (ad L K e)) (F := toLin' (ad L K f)) (H := toLin' (ad L K h))
      (fun v => by simp only [toLin'_apply, mulVec_mulVec, r1, add_mulVec])
      (fun v => by simp only [toLin'_apply, mulVec_mulVec, r2 hTagCapacity, sub_mulVec, smul_mulVec])
      (fun v => by simp only [toLin'_apply, mulVec_mulVec, hAdComm, sub_mulVec, smul_mulVec]) ((isNilpotent_of_lowering_relation hAdComm).map toLinAlgEquiv')
      fun v m i => ⟨fun j => (m j).elim fun w b => ⟨ad L K h *ᵥ w - (i : K) • w, by
        simp only [b, toLin'_apply, mulVec_sub, mulVec_smul, mulVec_mulVec, cH.eq]
        module⟩, fun b => by
        obtain ⟨w, rfl⟩ := m i
        exact sub_eq_zero.2 (t1.eq_zero_of_zsmul_eq_zero _ (by simpa using sq _ _ b))⟩
    obtain ⟨m, hm⟩ := hNilpotent4
    suffices ∀ m : ℕ, ∀ v ∈ W, ad L K e ^ m *ᵥ v = 0 → v = 0 from this m v w (by rw [hm, zero_mulVec])
    intro m
    induction m with
    | zero => exact fun v _ b => by simpa using b
    | succ m ih =>
      refine fun v w b => p v w (ih _ (fun i => (w (i - 2)).elim fun w b => ⟨ad L K e *ᵥ w, ?_⟩)
        (by rwa [toLin'_apply, mulVec_mulVec, ← pow_succ]))
      simp only [b, toLin'_apply, mulVec_sub, mulVec_smul, mulVec_mulVec, r2 (sq _ _ hTagCapacity), sub_mulVec, smul_mulVec]
      push_cast
      module
  · rw [eq_sub_of_add_eq hHPrimeSpec.symm]
    exact ch.sub_right (hNRest s ch)
  · rw [e1, z, ad_zero, IsNilpotent.exp_zero, mul_one]
    exact separable_minpoly_iff_isSemisimple.2 s2
  · obtain ⟨s, rfl⟩ := s1.1
    rw [← Units.inv_mul_eq_iff_eq_mul] at e1
    exact e1 ▸ (Algebra.commute_of_mem_adjoin_singleton_of_commute hSAux c).units_inv_right.mul_right c
  · let A : SquareMatrix n K → Module.End K (SquareMatrix n K) := fun y => LinearMap.mulLeft K y - LinearMap.mulRight K y
    have A1 : ∀ y z, A y z = y * z - z * y := fun _ _ => rfl
    have EntrywiseAnalyticAt : ∀ {y}, IsNilpotent y → IsNilpotent (A y) := fun {y} b => (LinearMap.commute_mulLeft_right y y).isNilpotent_sub
      ((LinearMap.isNilpotent_mulLeft_iff K y).2 b) ((LinearMap.isNilpotent_mulRight_iff K y).2 b)
    have A2 : ∀ {a b c : SquareMatrix n K}, a * b = b * a + c → ∀ v, A a (A b v) = A b (A a v) + A c v := fun {a b c} r v => by
      simp only [A1, eq_sub_of_add_eq' r.symm]
      noncomm_ring
    have hCommTransfer : ∀ {a b c : SquareMatrix n K}, a * b = b * a - (2 : K) • c → ∀ v, A a (A b v) = A b (A a v) - (2 : K) • A c v :=
      fun {a b c} r v => by
        rw [A2 (r.trans (sub_eq_add_neg _ _)), A1 (-_), A1 c, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, smul_sub]
        abel
    refine eq_zero_of_raising_kernel (W := {x | A (ad L K h') x = (k : K) • x}) (A2 r1) (hCommTransfer (r2 hTagCapacity)) (hCommTransfer hAdComm) (EntrywiseAnalyticAt (isNilpotent_of_lowering_relation hAdComm))
      (fun v (m : _ = _) i => ⟨?_, fun b => ?_⟩) x d (sub_eq_zero.2 c.eq.symm)
    · show _ = _
      rw [map_sub, A2 (c := 0) (cH.eq.trans (add_zero _).symm), m, map_smul, map_smul, m, A1 0]
      simp only [zero_mul, mul_zero, sub_zero, add_zero]
      module
    · have := eq_zero_of_semisimple_eq_nilpotent (D := algebraMap K _ ((i : K) - k)) (M := A N) (β := v) (Module.End.IsSemisimple_smul _ Module.End.isSemisimple_id) (EntrywiseAnalyticAt t2)
        (Algebra.commutes _ _) (by
          rw [Module.algebraMap_end_apply, sub_smul, ← b, ← m, hHPrimeSpec, A1, A1, A1]
          noncomm_ring)
      exact (smul_eq_zero.1 (show ((i : K) - k) • v = 0 from this)).resolve_left (sub_ne_zero.2 fun z => by
        have : (i : ℤ) = k := by exact_mod_cast z
        omega)

end PureShimura2.LatticeModel
