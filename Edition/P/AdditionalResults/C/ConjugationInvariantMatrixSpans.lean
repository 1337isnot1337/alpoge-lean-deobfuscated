/- Reading edition
Studies matrix subspaces fixed by a stacking operator and conjugation by invertible
matrices, proving trace vanishing, nilpotency of reductions with vanishing eigenvalues,
and divisibility of powers of integer matrices.
-/

import P.AdditionalResults.I.IntegralLieAlgebraTraceDivisibility

set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace GrowthBounds.HasBoundedEqualityExpansion
open Matrix Module Finset ThetaMatrixArithmetic.N
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : Type} [Fintype n] [DecidableEq n]

def matrixLinearCombination {A : Type} [CommRing A] (e : n × n → Matrix n n A) (w : Matrix n n A) : Matrix n n A :=
  ∑ q : n × n, w q.1 q.2 • e q

theorem map_matrix_linear_combination {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (e : n × n → Matrix n n A) (w : Matrix n n A) :
    φ.mapMatrix (matrixLinearCombination e w) = matrixLinearCombination (fun p => φ.mapMatrix (e p)) (φ.mapMatrix w) := by
  ext i j
  simp [matrixLinearCombination, Matrix.sum_apply]

section
variable {F : Type} [Field F]

def Invariant2 (e : n × n → Matrix n n F) : Submodule F (Matrix n n F) where
  carrier := {w | w = matrixLinearCombination e w}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq, matrixLinearCombination] at *
    simp only [Matrix.add_apply, add_smul, sum_add_distrib, ← ha, ← hb]
  zero_mem' := by simp [matrixLinearCombination]
  smul_mem' := fun c a ha => by
    simp only [Set.mem_setOf_eq, matrixLinearCombination] at *
    simp only [Matrix.smul_apply, smul_assoc, ← smul_sum, ← ha]

theorem mem_span_of_mem_fixed {e : n × n → Matrix n n F} {w} (h : w ∈ Invariant2 e) : w ∈ Submodule.span F (Set.range e) := by
  rw [show w = matrixLinearCombination e w from h]
  exact sum_mem fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)

theorem exists_conj_of_mem_span (u : Matrix n n F) {S : Set (Matrix n n F)} {W : Submodule F (Matrix n n F)}
    (h : ∀ a ∈ S, ∃ b ∈ W, u * a = b * u) {a} (ha : a ∈ Submodule.span F S) : ∃ b ∈ W, u * a = b * u :=
  ((Submodule.span_le (p := (W.map (LinearMap.mulRight F u)).comap (LinearMap.mulLeft F u))).2
    (fun a ha => (h a ha).imp fun _ hb => ⟨hb.1, hb.2.symm⟩) ha).imp fun _ hb => ⟨hb.1, hb.2.symm⟩

theorem jet_block_map_eq_top {N : Submodule F (Matrix n n F)} {u : Matrix n n F} (u0 : IsUnit u.det)
    (u1 : ∀ a ∈ N, ∃ b ∈ N, u * a = b * u) {w} (hw : w ∈ N) : ∃ a ∈ N, u * a = w * u := by
  obtain ⟨⟨a, ha⟩, e'⟩ := (LinearMap.injective_iff_surjective (f := (LinearMap.mulRight F u⁻¹ ∘ₗ
    LinearMap.mulLeft F u).restrict (p := N) (q := N) fun a ha => by
        obtain ⟨b, hb, e⟩ := u1 a ha
        change u * a * u⁻¹ ∈ _
        rwa [e, mul_nonsing_inv_cancel_right _ _ u0])).1 (fun a b e => Subtype.ext (by
      have := congrArg (fun x => u⁻¹ * (x.1 * u)) e
      simpa [nonsing_inv_mul_cancel_right _ _ u0, nonsing_inv_mul_cancel_left _ _ u0] using this)) ⟨w, hw⟩
  exact ⟨a, ha, by rw [← show u * a * u⁻¹ = w from congrArg Subtype.val e', nonsing_inv_mul_cancel_right _ _ u0]⟩

theorem eq_conj_of_mul_eq {u x y : Matrix n n F} (u0 : IsUnit u.det) (h : u * y = x * u) : x = u * y * u⁻¹ := by
  rw [h, mul_nonsing_inv_cancel_right _ _ u0]

theorem analytic_inputs [IsAlgClosed F] [CharZero F] {N : Submodule F (Matrix n n F)} (hN : ∀ a ∈ N, ∀ b ∈ N, a * b - b * a ∈ N)
    {u : Matrix n n F} (u0 : IsUnit u.det) (u1 : ∀ a ∈ N, ∃ b ∈ N, u * a = b * u) {a r} (ha : a ∈ N) (hr : r ∈ N)
    (h : ∀ w ∈ N, (w * r).trace = 0) : (u * (a * r - r * a)).trace = 0 := by
  let R := {r | r ∈ N ∧ ∀ w ∈ N, (w * r).trace = 0}
  let S := {w | ∃ a ∈ N, ∃ r ∈ R, w = a * r - r * a}
  have hSMemR : ∀ w ∈ S, w ∈ R := by
    rintro _ ⟨a, ha, r, hr, rfl⟩
    exact ⟨hN a ha r hr.1, fun w hw => by rw [trace_mul_comm, trace_commutator_mul_swap, hr.2 _ (hN w hw a ha)]⟩
  have hSpanLeN : Submodule.span F S ≤ N := Submodule.span_le.2 fun w hw => (hSMemR w hw).1
  refine trace_mul_eq_zero_of_nilpotent_ideal (Submodule.span F S)
    (fun a ha b hb => commutator_mem_of_span (fun a ha b hb => Submodule.subset_span
      (by exact ⟨a, (hSMemR a ha).1, b, hSMemR b hb, rfl⟩)) ha hb)
    (fun z hz => isNilpotent_map_of_roots_in_kernel (RingHom.id F) Function.injective_id (RingHom.id F) z fun μ hμ =>
      ⟨μ, rfl, norm_charpoly_root_le ⊥ N R hz (hN z (hSpanLeN hz)) (fun _ _ a ha _ r hr => hr.2 a ha) hμ⟩)
    (fun a ha => exists_conj_of_mem_span u ?_ ha) (Submodule.subset_span (by exact ⟨a, ha, r, ⟨hr, h⟩, rfl⟩))
  rintro _ ⟨a, ha, r, hr, rfl⟩
  obtain ⟨a', ha', e⟩ := u1 a ha
  obtain ⟨r', hr', e'⟩ := u1 r hr.1
  refine ⟨_, Submodule.subset_span ⟨a', ha', r', ⟨hr', fun w hw => ?_⟩, rfl⟩, by
    rw [mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, e, e', mul_assoc, mul_assoc, e, e', mul_assoc, mul_assoc]⟩
  obtain ⟨c, hc, e2⟩ := jet_block_map_eq_top u0 u1 hw
  rw [eq_conj_of_mul_eq (x := w * r') (y := c * r) u0 (by rw [← mul_assoc, e2, mul_assoc, e', mul_assoc]), trace_mul_comm,
    nonsing_inv_mul_cancel_left _ _ u0, hr.2 c hc]

theorem trace_mul_eq_zero_of_central_nilpotent {N : Submodule F (Matrix n n F)} {u : Matrix n n F} (u0 : IsUnit u.det)
    (u1 : ∀ a ∈ N, ∃ b ∈ N, u * a = b * u) {x} (hx : x ∈ N) (h : ∀ w ∈ N, w * x = x * w) (hn : IsNilpotent x) :
    (u * x).trace = 0 := by
  let I : Submodule F (Matrix n n F) :=
    { carrier := {x | x ∈ N ∧ (∀ w ∈ N, w * x = x * w) ∧ IsNilpotent x}
      add_mem' := fun {a b} ha hb => ⟨N.add_mem ha.1 hb.1,
        fun w hw => by rw [mul_add, add_mul, ha.2.1 w hw, hb.2.1 w hw],
        Commute.isNilpotent_add (hb.2.1 a ha.1) ha.2.2 hb.2.2⟩
      zero_mem' := ⟨N.zero_mem, by simp, .zero⟩
      smul_mem' := fun c a ha => ⟨N.smul_mem c ha.1,
        fun w hw => by rw [mul_smul_comm, smul_mul_assoc, ha.2.1 w hw], ha.2.2.smul c⟩ }
  refine trace_mul_eq_zero_of_nilpotent_ideal I (fun a ha b hb => by rw [hb.2.1 a ha.1, sub_self]; exact I.zero_mem) (fun a ha => ha.2.2)
    (fun a ha => ?_) ⟨hx, h, hn⟩
  obtain ⟨b, hb, e⟩ := u1 a ha.1
  refine ⟨b, ⟨hb, fun w hw => ?_, ?_⟩, e⟩
  · obtain ⟨c, hc, e2⟩ := jet_block_map_eq_top u0 u1 hw
    rw [eq_conj_of_mul_eq (x := w * b) (y := c * a) u0 (by rw [← mul_assoc, e2, mul_assoc, e, mul_assoc]),
      eq_conj_of_mul_eq (x := b * w) (y := a * c) u0 (by rw [← mul_assoc, e, mul_assoc, e2, mul_assoc]), ha.2.1 c hc]
  · obtain ⟨k, hk⟩ := ha.2.2
    exact ⟨k, by rw [eq_conj_of_mul_eq u0 (SemiconjBy.pow_right (show SemiconjBy u a b from e) k).eq, hk, mul_zero, zero_mul]⟩

theorem weightLevelSet [IsAlgClosed F] [CharZero F] (S : AddSubgroup F) {z : Matrix n n F} (B : Submodule F (Matrix n n F))
    (hz : z ∈ Submodule.span F {w | ∃ a ∈ B, ∃ r, w = a * r - r * a})
    (hB : ∀ a ∈ B, z * a - a * z ∈ B) (h : ∀ ν ∉ S, ∀ a ∈ B, z * a - a * z - ν • a = 0 → a = 0)
    {μ : F} (hμ : z.charpoly.IsRoot μ) : ∃ m : ℕ, 0 < m ∧ m ≤ Fintype.card n ∧ m * μ ∈ S := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : F → F, ∀ ν, f ν = if ν - μ ∈ S then 1 else 0 := ⟨_, fun _ => rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : End F (n → F), X = toLin' z := ⟨_, rfl⟩
  have hX' : LieModule.toEnd F _ (n → F) z = X := hX ▸ LinearMap.ext fun _ => rfl
  have top := X.iSup_maxGenEigenspace_eq_top
  have hds := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top X.independent_maxGenEigenspace top
  obtain ⟨y, hy⟩ : ∃ y : Matrix n n F, ∀ ν, ∀ v ∈ X.maxGenEigenspace ν, y *ᵥ v = f ν • v := by
    refine ⟨LinearMap.toMatrix' (DirectSum.toModule F F _ (fun ν => f ν •
      (X.maxGenEigenspace ν).subtype) ∘ₗ (LinearEquiv.ofBijective
        (DirectSum.coeLinearMap X.maxGenEigenspace) hds).symm.toLinearMap), fun ν v hWitness => ?_⟩
    rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_coe,
      (LinearEquiv.symm_apply_eq _).2 (DirectSum.coeLinearMap_lof X.maxGenEigenspace ν ⟨v, hWitness⟩).symm,
      DirectSum.toModule_lof]
    rfl
  have h0 : ∀ ν ∉ S, ∀ a ∈ B, a ∈ (LieModule.toEnd F _ (Matrix n n F) z).maxGenEigenspace ν → a = 0 := by
    intro ν hν a ha h'
    obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).1 h'
    clear h'
    induction k generalizing a with
    | zero => exact hk
    | succ k ih => exact h ν hν a ha (ih _ (sub_mem (hB a ha) (Submodule.smul_mem _ ν ha)) hk)
  have h1 : ∀ a ∈ B, y * a - a * y = 0 := fun a ha => by
    rw [Submodule.eq_iSup_inf_genEigenspace (f := LieModule.toEnd F _ (Matrix n n F) z) ⊤ hB
      (End.iSup_maxGenEigenspace_eq_top _)] at ha
    refine Submodule.iSup_induction _ (motive := fun a => y * a - a * y = 0) ha
      (fun ν a ha => ?_) (by simp) fun a b ha hb => by
        rw [mul_add, add_mul a, add_sub_add_comm, ha, hb, add_zero]
    by_cases hν : ν ∈ S
    · refine toLin'.injective (LinearMap.ext fun v => ?_)
      refine Submodule.iSup_induction _ (motive := fun v => toLin' _ v = toLin' _ v)
        (top ▸ Submodule.mem_top (x := v)) (fun ν' v hWitness => ?_) (by simp) fun v w hWitness hw => by
          rw [map_add, map_add, hWitness, hw]
      have h2 : a *ᵥ v ∈ X.maxGenEigenspace (ν + ν') :=
        hX' ▸ LieModule.lie_mem_maxGenEigenspace_toEnd ha.2 (hX' ▸ hWitness)
      have h3 : f (ν + ν') = f ν' := by
        rw [hf, hf, add_sub_assoc]; exact if_congr (S.add_mem_cancel_left hν) rfl rfl
      simp only [toLin'_apply, sub_mulVec, ← mulVec_mulVec, hy _ _ h2, hy _ _ hWitness, mulVec_smul, h3, sub_self,
        zero_mulVec]
    · simp [h0 ν hν a ha.1 ha.2]
  have h2 : (z * y).trace = 0 := trace_mul_eq_zero_of_mem_span (by
    rintro _ ⟨a, ha, r, rfl⟩; rw [trace_commutator_mul_swap, h1 a ha, zero_mul, trace_zero]) hz
  have hm := fun ν => X.mapsTo_maxGenEigenspace_of_comm (Commute.refl _) ν
  have hWitness : ∀ ν, ∀ v ∈ X.maxGenEigenspace ν, toLin' (z * y) v = f ν • X v := fun ν v hWitness => by
    rw [toLin'_apply, ← mulVec_mulVec, hy ν v hWitness, mulVec_smul, hX, toLin'_apply]
  have fin := WellFoundedGT.finite_ne_bot_of_iSupIndep X.independent_maxGenEigenspace
  have hPreservesGenEigenspaces : ∀ ν, Set.MapsTo (toLin' (z * y)) (X.maxGenEigenspace ν) (X.maxGenEigenspace ν) :=
    fun ν v h => hWitness ν v h ▸ Submodule.smul_mem _ _ (hm ν h)
  rw [← trace_toLin'_eq, LinearMap.trace_eq_sum_trace_restrict' hds fin hPreservesGenEigenspaces, sum_congr rfl (g := fun ν =>
      if ν - μ ∈ S then (finrank F (X.maxGenEigenspace ν) : F) * ν else 0) fun ν _ => by
      rw [show (toLin' (z * y)).restrict (hPreservesGenEigenspaces ν) = f ν • (LinearMap.id ∘ₗ X.restrict (hm ν)) from
        LinearMap.ext fun v => Subtype.ext (hWitness ν v v.2), map_smul,
        LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent (f := LinearMap.id) ν (Commute.one_left _)
          (X.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap ν), LinearMap.trace_id, smul_eq_mul, hf]
      split_ifs <;> ring, ← sum_filter] at h2
  have h3 : ((Fintype.card n : ℕ) : F) = ∑ ν ∈ fin.toFinset, (finrank F (X.maxGenEigenspace ν) : F) := by
    rw [← finrank_fintype_fun_eq_card F, ← LinearMap.trace_id,
      LinearMap.trace_eq_sum_trace_restrict' hds fin (f := LinearMap.id) fun ν v h => h]
    exact sum_congr rfl fun ν _ => LinearMap.trace_id F _
  rw [← Nat.cast_sum, Nat.cast_inj] at h3
  have h4 : X.maxGenEigenspace μ ≠ ⊥ := ne_bot_of_le_ne_bot ((End.hasEigenvalue_iff_isRoot_charpoly
    X μ).2 (by rwa [hX, charpoly_toLin'])) ((X.genEigenspace μ).monotone le_top)
  refine ⟨∑ ν ∈ fin.toFinset with ν - μ ∈ S, finrank F (X.maxGenEigenspace ν),
    sum_pos' (fun _ _ => Nat.zero_le _) ⟨μ, mem_filter.2 ⟨fin.mem_toFinset.2 h4, by simp⟩,
      Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.1 h4)⟩,
    h3 ▸ sum_le_sum_of_subset (filter_subset _ _), ?_⟩
  have := S.neg_mem (S.sum_mem (t := fin.toFinset.filter fun ν => ν - μ ∈ S) fun ν hν =>
    S.nsmul_mem (mem_filter.1 hν).2 (finrank F (X.maxGenEigenspace ν)))
  simp only [nsmul_eq_mul, mul_sub, sum_sub_distrib, h2, zero_sub, neg_neg, ← sum_mul] at this
  rwa [Nat.cast_sum]

theorem map_pow_card_eq_zero_of_roots_vanish [IsAlgClosed F] {O K : Type} [CommRing O] [CommRing K] (ι : O →+* F)
    (hι : Function.Injective ι) (φ : O →+* K) (z : Matrix n n O)
    (h : ∀ μ, (z.map ι).charpoly.IsRoot μ → ∃ r, ι r = μ ∧ φ r = 0) : z.map φ ^ Fintype.card n = 0 := by
  choose! r h1 h2 using h
  have hp := (z.map ι).charpoly_monic
  have e : z.charpoly = ((z.map ι).charpoly.roots.map fun μ =>
      Polynomial.X - Polynomial.C (r μ)).prod := Polynomial.map_injective ι hι (by
    rw [← charpoly_map, Polynomial.map_multiset_prod, Multiset.map_map]
    refine ((IsAlgClosed.splits _).eq_prod_roots_of_monic hp).trans (congrArg _
      (Multiset.map_congr rfl fun μ hμ => ?_))
    simp [h1 μ (Polynomial.isRoot_of_mem_roots hμ)])
  have := (z.map φ).aeval_self_charpoly
  rw [charpoly_map, e, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_congr rfl
    (g := fun _ => Polynomial.X) fun μ hμ => by simp [h2 μ (Polynomial.isRoot_of_mem_roots hμ)]]
    at this
  rw [← charpoly_natDegree_eq_dim (z.map ι), ← IsAlgClosed.card_roots_eq_natDegree]
  simpa using this

end

theorem isIntegral_of_charpoly_root {m : Type} [Fintype m] [DecidableEq m] (T : Matrix m m ℤ) {μ : ℂ}
    (h : (T.map (Int.castRingHom ℂ)).charpoly.IsRoot μ) : IsIntegral ℤ μ :=
  ⟨T.charpoly, T.charpoly_monic, by rw [charpoly_map] at h; rwa [Polynomial.eval₂_eq_eval_map]⟩

theorem dvd_factorial_mul_pow_apply {e : n × n → Matrix n n ℤ} (he : ∀ p, e p = matrixLinearCombination e (e p)) {z : Matrix n n ℤ} {q : ℤ} (q0 : q ≠ 0)
    (h1 : ∀ p, z * e p - e p * z = matrixLinearCombination e (z * e p - e p * z)) (h2 : ∀ p i j, q ∣ (e p * z - z * e p) i j)
    {m : ℤ} (m0 : m ≠ 0) {c : (n × n) × n × n → ℤ} (hc : m • z = ∑ p, c p • (e p.1 * e p.2 - e p.2 * e p.1)) (i j) :
    q ∣ (Fintype.card n).factorial * (z ^ Fintype.card n) i j := by
  choose t ht using h2
  let φ := Int.castRingHom ℂ
  let O := integralClosure ℤ ℂ
  have hQComplexNe : (q : ℂ) ≠ 0 := by exact_mod_cast q0
  let S : AddSubgroup ℂ := O.toSubring.toAddSubgroup.comap (AddMonoidHom.mulRight (q : ℂ)⁻¹)
  have hS : ∀ x, x ∈ S ↔ IsIntegral ℤ (x * (q : ℂ)⁻¹) := fun x => Iff.rfl
  let I : Ideal O :=
    { carrier := {a | IsIntegral ℤ ((Fintype.card n).factorial * (a : ℂ) * (q : ℂ)⁻¹)}
      add_mem' := fun {a b} ha hb => by
        have := IsIntegral.add ha hb
        simpa only [Set.mem_setOf_eq, Subalgebra.coe_add, mul_add, add_mul] using this
      zero_mem' := by simpa using isIntegral_zero
      smul_mem' := fun c a ha => by
        have := IsIntegral.mul c.2 ha
        simp only [Set.mem_setOf_eq, smul_eq_mul, Subalgebra.coe_mul]
        convert this using 1; ring }
  have fx : ∀ w, w = matrixLinearCombination e w → φ.mapMatrix w ∈ Invariant2 fun p => φ.mapMatrix (e p) := fun w hw =>
    (congrArg φ.mapMatrix hw).trans (map_matrix_linear_combination φ e w)
  have key := map_pow_card_eq_zero_of_roots_vanish O.val.toRingHom Subtype.val_injective (Ideal.Quotient.mk I) (z.map (Int.castRingHom O))
    fun μ hμ => by
      rw [show (z.map (Int.castRingHom O)).map O.val.toRingHom = φ.mapMatrix z from
        Matrix.ext fun i j => by simp [φ]] at hμ
      obtain ⟨k, hKSpec, hKAux, hk⟩ := weightLevelSet S (Invariant2 fun p => φ.mapMatrix (e p))
        ((Submodule.smul_mem_iff _ (show (m : ℂ) ≠ 0 by exact_mod_cast m0)).1 (by
          rw [Int.cast_smul_eq_zsmul, ← map_zsmul, hc, map_sum]
          refine sum_mem fun p _ => ?_
          rw [map_zsmul, map_sub, map_mul, map_mul]
          exact zsmul_mem (Submodule.subset_span (by exact ⟨_, fx _ (he p.1), _, rfl⟩)) _))
        (fun a ha => commutator_mem_of_span (S := {φ.mapMatrix z}) (by
          rintro _ rfl _ ⟨p, rfl⟩
          simpa only [map_sub, map_mul] using fx _ (h1 p)) (Submodule.mem_span_singleton_self _) (mem_span_of_mem_fixed ha))
        (fun ν hν a ha h => by
          by_contra a0
          refine hν ((hS ν).2 (isIntegral_of_charpoly_root (of fun p p' : n × n => -t p' p.1 p.2) ?_))
          rw [← charpoly_toLin', ← End.hasEigenvalue_iff_isRoot_charpoly]
          refine End.hasEigenvalue_of_hasEigenvector (x := fun p => a p.1 p.2) ⟨End.mem_eigenspace_iff.2 ?_,
            fun h' => a0 (Matrix.ext fun i j => congrFun h' (i, j))⟩
          have hNegSmulEqSum : -(ν • a) = ∑ p : n × n, a p.1 p.2 • φ.mapMatrix (e p * z - z * e p) := by
            have ha' : a = ∑ p : n × n, a p.1 p.2 • φ.mapMatrix (e p) := ha
            simp only [map_sub, map_mul, smul_sub, sum_sub_distrib]
            simp only [← smul_mul_assoc _ (φ.mapMatrix (e _)), ← mul_smul_comm _ (φ.mapMatrix z), ← sum_mul,
              ← mul_sum, ← ha', ← sub_eq_zero.1 h, neg_sub]
          funext p
          have h7 : -(ν * a p.1 p.2) = q * ∑ p' : n × n, a p'.1 p'.2 * (t p' p.1 p.2 : ℂ) := by
            refine (congrFun (congrFun hNegSmulEqSum p.1) p.2).trans ?_
            rw [Matrix.sum_apply, mul_sum]
            refine sum_congr rfl fun p' _ => ?_
            show a p'.1 p'.2 * (((e p' * z - z * e p') p.1 p.2 : ℤ) : ℂ) = _
            rw [ht]; push_cast; ring
          show ∑ p' : n × n, ((-t p' p.1 p.2 : ℤ) : ℂ) * a p'.1 p'.2 = ν * (q : ℂ)⁻¹ * a p.1 p.2
          rw [sum_congr rfl (g := fun p' : n × n => -(a p'.1 p'.2 * (t p' p.1 p.2 : ℂ)))
            fun p' _ => by push_cast; ring, sum_neg_distrib]
          generalize ∑ p' : n × n, a p'.1 p'.2 * (t p' p.1 p.2 : ℂ) = T at h7 ⊢
          refine mul_left_cancel₀ hQComplexNe ?_
          rw [mul_neg, ← h7, neg_neg, ← mul_assoc, mul_left_comm, mul_inv_cancel₀ hQComplexNe, mul_one]) hμ
      refine ⟨⟨μ, isIntegral_of_charpoly_root z hμ⟩, rfl, Ideal.Quotient.eq_zero_iff_mem.2 ?_⟩
      obtain ⟨l, hl⟩ := Nat.dvd_factorial hKSpec hKAux
      have := IsIntegral.mul (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (l : ℤ))) ((hS _).1 hk)
      change IsIntegral ℤ (_ * μ * _)
      convert this using 1
      rw [hl]; simp; ring
  have hPowEntryModZero : (Ideal.Quotient.mk I) ((z ^ Fintype.card n) i j : ℤ) = 0 := by
    have := congrFun (congrFun key i) j
    rw [Matrix.map_map, ← RingHom.coe_comp, ← RingHom.mapMatrix_apply, ← map_pow] at this
    simpa using this
  have hScaledEntryIntegral : IsIntegral ℤ (algebraMap ℚ ℂ ((Fintype.card n).factorial * ((z ^ Fintype.card n) i j : ℤ) * (q : ℚ)⁻¹)) := by
    have : IsIntegral ℤ _ := Ideal.Quotient.eq_zero_iff_mem.1 hPowEntryModZero
    simpa using this
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_algebraMap_iff.1 hScaledEntryIntegral)
  have hQRatNe : (q : ℚ) ≠ 0 := by exact_mod_cast q0
  refine ⟨y, ?_⟩
  rw [eq_intCast, eq_mul_inv_iff_mul_eq₀ hQRatNe] at hy
  rw [mul_comm q]
  exact_mod_cast hy.symm

end GrowthBounds.HasBoundedEqualityExpansion
