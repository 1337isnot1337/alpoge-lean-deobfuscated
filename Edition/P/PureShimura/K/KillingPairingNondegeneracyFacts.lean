/- Reading edition
Records nondegeneracy and symmetry of the integral Killing pairing on structure vectors
and deduces that certain nilpotent subspaces vanish when suitable complements can be
found.
-/

import P.PureShimura.K.KillingReductionModValuation

set_option autoImplicit false
noncomputable section
namespace PureShimura2.BinaryPolynomial2.W
open Matrix Module PureShimura2.L
open Lie (Sub)
variable {n : ℕ} {L : LieLattice2 n} {K F : Type} [Field K] [Field F] [CharZero K] {O : ValuationSubring K} {J : Vec2 n ℝ}

variable (L) in
abbrev killingOrthogonal (v : Vec2 n K) : Condition n K := LinearMap.ker ((dotProductBilin K K).flip (killingMatrix2 L K *ᵥ v))
theorem eq_zero_of_orthogonal_top (hIndexJ : J ∈ periodPoints2 L) {v : Vec2 n K} (h : ⊤ ≤ killingOrthogonal L v) : v = 0 :=
  eq_zero_of_mulVec_eq_zero (killing_det_ne_zero hIndexJ) (funext fun i => (single_one_dotProduct i _).symm.trans (h trivial))
omit [CharZero K] in
theorem killing_symm (x y : Vec2 n K) : x ⬝ᵥ killingMatrix2 L K *ᵥ y = y ⬝ᵥ killingMatrix2 L K *ᵥ x := by rw [killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, trace_mul_comm]

theorem nilpotent_subalgebra_eq_bot (hIndexJ : J ∈ periodPoints2 L) {U : Condition n K} (s : Sub L U) (u : ∀ x ∈ U, IsNilpotent (ad L K x)) {A : Set (Vec2 n K)}
    (hA : ∀ z ∈ A, ∀ x ∈ U, ad L K z *ᵥ x ∈ U) (f : ∀ h (N : Condition n K), (∀ z ∈ A, ∀ w ∈ (K ∙ h) ⊔ N, ad L K z *ᵥ w ∈ N) →
      ∃ h', h - h' ∈ N ∧ ∀ x ∈ U, ad L K h' *ᵥ x = 0) : U ≤ ⊥ := by
  obtain ⟨N, ⟨n1, hSubN, hCond, hPeriod⟩, withFullCompatibleGroup⟩ := (wellFounded_gt (α := Condition n K)).has_min {N | U ≤ N ∧ Sub L N ∧
    (∀ x ∈ N, IsNilpotent (ad L K x)) ∧ ∀ z ∈ A, ∀ x ∈ N, ad L K z *ᵥ x ∈ N} ⟨U, le_rfl, s, u, hA⟩
  obtain ⟨m, e⟩ := bracketSpan_iterate_eq_bot hSubN hCond
  obtain ⟨o, weight_one, hoSpec⟩ := exists_killing_orthogonal_involutive (K := K) hIndexJ
  obtain ⟨Q, hQDef, hQMem⟩ := exists_normalizer_subalgebra L N
  have l1 : N ≤ Q := fun x a => (hQMem x).2 (hSubN x a)
  have hNLeO : N ≤ o Q := fun x a => (weight_one _ x).2 fun z b => (killing_eq_trace_ad_mul _ _).trans (trace_eq_zero_of_filtration_shift (fun k => (bracketSpan L N)^[k] ⊤) rfl (e ⊤)
    fun k v c => by
      rw [← mulVec_mulVec]; exact iterate_bracket_stable ((hQMem z).1 b) (fun _ _ => Submodule.mem_top) _ _ (upperBound3 k x a v c))
  have hOStable : ∀ z ∈ Q, ∀ x ∈ o Q, ad L K z *ᵥ x ∈ o Q := fun z a x b => (weight_one _ _).2 fun w c =>
    neg_eq_zero.1 ((killing_ad_mulVec_left z w x).symm.trans ((weight_one _ x).1 b _ (hQDef z a w c)))
  have hInfEq : Q ⊓ o Q = N := ((le_inf l1 hNLeO).eq_of_not_lt (withFullCompatibleGroup _ ⟨n1.trans (le_inf l1 hNLeO), fun x a z b =>
    ⟨hQDef x a.1 z b.1, hOStable x a.1 z b.2⟩, fun x a => isNilpotent_ad_of_killing_orth hIndexJ ((hQMem x).1 a.1) fun w c => (weight_one _ x).1 a.2 w ((hQMem w).2 c),
    fun z a x b => ⟨hQDef z ((hQMem z).2 (hPeriod z a)) x b.1, hOStable z ((hQMem z).2 (hPeriod z a)) x b.2⟩⟩)).symm
  have hIterLe : ∀ k, (bracketSpan L N)^[k] (o Q) ≤ N → o Q ≤ N := fun k => by
    induction k with
    | zero => exact id
    | succ k ih =>
      exact fun c => ih fun v a => hInfEq.le ⟨(hQMem v).2 fun x b => ad_mul_vec_antisymm v x ▸ neg_mem (c (upperBound3 k x b v a)),
        antitone_iterate_bracket (fun x b => hOStable x (l1 b)) k.zero_le a⟩
  obtain ⟨h, h1, h2⟩ := exists_grading_element4 hIndexJ (e N) (fun x a z b => (weight_one _ z).1 (hNLeO b) x (l1 a)) fun z c =>
    (hQMem z).1 ((hoSpec Q).le ((weight_one _ z).2 fun x a => c x (hIterLe m ((e _).trans_le bot_le) a)))
  have hEigenLe : ∀ {i j : K} {y}, i + j ≠ 0 → ad L K h *ᵥ y = j • y → End.eigenspace (ad L K h).mulVecLin i ≤ killingOrthogonal L y :=
    fun {i j y} d b x a => by
      have := killing_ad_mulVec_left (L := L) h x y
      rw [b, show ad L K h *ᵥ x = _ from End.mem_eigenspace_iff.1 a, mulVec_smul, dotProduct_smul, smul_dotProduct,
        eq_neg_iff_add_eq_zero, ← add_smul, smul_eq_zero_iff_right d] at this
      exact this
  have up : ∀ k > (0 : ℤ), End.eigenspace (ad L K h).mulVecLin k ≤ N := fun k p => h2 ▸ le_iSup₂_of_le k p le_rfl
  have hN : N ≤ N.comap (ad L K h).mulVecLin := h2.trans_le (iSup₂_le fun k p x a =>
    (congrArg (· ∈ N) (End.mem_eigenspace_iff.1 a)).mpr (N.smul_mem _ (up k p a)))
  have hQ : Q ≤ N.comap (ad L K h).mulVecLin := (Q.eq_iSup_inf_genEigenspace (f := (ad L K h).mulVecLin) 1
    (hQDef h ((hQMem h).2 hN)) (top_le_iff.1 (h1.ge.trans (iSup_le fun k => le_iSup_of_le (k : K) le_rfl)))).trans_le
      (iSup_le fun μ x a => by
        have b := End.mem_eigenspace_iff.1 a.2
        refine (congrArg (· ∈ N) b).mpr (by_contra fun d => d (eq_zero_of_orthogonal_top hIndexJ (v := x) (h1.ge.trans (iSup_le fun k => ?_)) ▸ by simp))
        obtain p | p := lt_or_ge 0 k
        · exact fun y c => (killing_symm y x).trans ((weight_one _ y).1 (hNLeO (up k p c)) x a.1)
        refine hEigenLe (fun z => d ?_) b
        obtain rfl := neg_eq_of_add_eq_zero_right z
        exact p.eq_or_lt.elim (by simp [·]) fun p => N.smul_mem _ (up (-k) (neg_pos.2 p) (Int.cast_neg (R := K) k ▸ a.2)))
  have inj : ∀ x ∈ N, ad L K h *ᵥ x = 0 → x = 0 := fun x a b => eq_zero_of_orthogonal_top hIndexJ (h1.ge.trans (iSup_le fun k =>
    (eq_or_ne k 0).elim (fun z y c => (killing_symm y x).trans (h2.trans_le (iSup₂_le fun j p => hEigenLe (by simpa [z] using p.ne')
      (End.mem_eigenspace_iff.1 c)) a)) fun z => hEigenLe (j := 0) (by simpa using z) (b.trans (zero_smul K x).symm)))
  obtain ⟨h', a, b⟩ := f h N fun z a => show _ ≤ N.comap (ad L K z).mulVecLin from sup_le
    ((Submodule.span_singleton_le_iff_mem _ _).2 ((congrArg (· ∈ N) (ad_mul_vec_antisymm z h)).mpr (neg_mem (hQ ((hQMem z).2 (hPeriod z a))))))
      (hPeriod z a)
  refine fun x p => e N ▸ m.rec (n1 p) fun k ih => ?_
  have le := antitone_iterate_bracket hSubN (k + 1).zero_le
  obtain ⟨y, t⟩ := LinearMap.surjective_of_injective (f := (ad L K h).mulVecLin.restrict (iterate_bracket_stable hN hN (k + 1)))
    ((injective_iff_map_eq_zero _).2 fun y t => Subtype.ext (inj _ (le y.2) (congrArg Subtype.val t))) ⟨_, upperBound3 k _ a x ih⟩
  refine sub_eq_zero.1 (inj _ (sub_mem (le y.2) (n1 p)) ?_) ▸ y.2
  rw [mulVec_sub, show ad L K h *ᵥ y.1 = _ from congrArg Subtype.val t]
  simp [ad_sub, sub_mulVec, b x p]

variable [CharZero F] {φ : O →+* F} {hs : Function.Surjective φ} (hQ : ∀ q : ℚ, (q : K) ∈ O) {Z S U : Condition n K}
  (s : Sub L S) (h : IsNondegenerateSubalgebra L (reduce2 φ hs S)) (it : Z ≤ Submodule.span K {z ∈ Z | Support2 O z ∧ ∃ c, residualTerm2 c (ad L K z)})
include hQ s h it
theorem aeval_mul_of_eigen (matrixCentralizer : ∀ a ∈ Z, Intertwining2 L a (Z ⊔ S)) {P Q : Condition n F} (l : Q ≤ P)
    (p : ∀ x ∈ (reduce2 φ hs Z ∪ reduce2 φ hs S : Set _), ∀ w ∈ P, ad L F x *ᵥ w ∈ Q) {m} (a : m ∈ P) :
    ∃ c : Vec2 n O, m - φ ∘ c ∈ Q ∧ Intertwining2 L (O.subtype ∘ c) (Z ⊔ S) := by
  obtain ⟨T, ⟨t1, t2, c, g⟩, withFullCompatibleGroup⟩ := (wellFounded_gt (α := Condition n K)).has_min {T | S ≤ T ∧ T ≤ Z ⊔ S ∧ ∃ c : Vec2 n O,
      m - φ ∘ c ∈ Q ∧ ∀ x ∈ T, ad L K x *ᵥ (O.subtype ∘ c) = 0} ⟨S, le_rfl, le_sup_right, by
    obtain ⟨z, hOneLeZ2, dvd_of_hat_eq_zero⟩ := h.exists_ad_invariant_lift l (fun x a => p x (.inr a)) a
    obtain ⟨c, rfl, e⟩ := lift s h hOneLeZ2
    exact ⟨c, dvd_of_hat_eq_zero, e⟩⟩
  refine ⟨c, g.1, fun b q => (ad_mul_vec_antisymm _ b).trans (neg_eq_zero.2 (g.2 b (sup_le (it.trans (Submodule.span_le.2
    fun z ⟨hOneLeZ2, dvd_of_hat_eq_zero, k, hk⟩ => ?_)) t1 q)))⟩
  obtain ⟨b, rfl⟩ : ∃ b : Vec2 n O, z = O.subtype ∘ b := ⟨fun i => ⟨_, dvd_of_hat_eq_zero i⟩, rfl⟩
  have key : ∀ t : Finset ℤ, 0 ∉ t → ∃ d : Vec2 n O, (m - φ ∘ d ∈ Q ∧ ∀ x ∈ T, ad L K x *ᵥ (O.subtype ∘ d) = 0) ∧ ∃ u : K,
      O.subtype ∘ d = u • Polynomial.aeval (ad L K (O.subtype ∘ b)) (∏ i ∈ t, (Polynomial.X - Polynomial.C i)) *ᵥ
        (O.subtype ∘ c) := Finset.induction (fun _ => ⟨c, g, 1, by simp⟩) fun i t hNotMem ih i0 => by
    obtain ⟨d, ⟨d1, d2⟩, u, e⟩ := ih (mt Finset.mem_insert_of_mem i0)
    have r : O.subtype ∘ (d - (⟨_, hQ (i : ℚ)⁻¹⟩ : O) • ad L O b *ᵥ d) =
        O.subtype ∘ d - (i : K)⁻¹ • ad L K (O.subtype ∘ b) *ᵥ (O.subtype ∘ d) := by
      rw [← map_ad_mulVec]; ext; simp
    refine ⟨_, ⟨?_, fun x a => ?_⟩, -(i : K)⁻¹ * u, r.trans ?_⟩
    · convert add_mem d1 (Q.smul_mem (φ ⟨_, hQ (i : ℚ)⁻¹⟩) (p _ (.inl ⟨b, hOneLeZ2, rfl⟩) (φ ∘ d) (by simpa using sub_mem a (l d1))))
        using 1
      rw [← map_ad_mulVec]; ext; simp [sub_add]
    · rw [r, mulVec_sub, mulVec_smul, base_scale_input, d2 x a, ad_mul_vec_antisymm x, show ad L K _ *ᵥ x = 0 from matrixCentralizer _ hOneLeZ2 x (t2 a)]
      simp [ad_zero]
    · rw [Finset.prod_insert hNotMem, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, ← mulVec_mulVec, mul_smul,
        ← mulVec_smul _ u, ← e, sub_mulVec, eq_intCast, intCast_mulVec, neg_smul, smul_sub, neg_sub,
        inv_smul_smul₀ (Int.cast_ne_zero.2 fun z => i0 (z ▸ Finset.mem_insert_self i t))]
  obtain ⟨d, g', u, e⟩ := key _ ((Finset.Icc (-k : ℤ) k).notMem_erase 0)
  refine (le_sup_left.eq_of_not_lt (withFullCompatibleGroup (T ⊔ K ∙ _) ⟨le_sup_of_le_left t1, sup_le t2 ((Submodule.span_singleton_le_iff_mem
    _ _).2 (Submodule.mem_sup_left hOneLeZ2)), d, g'.1, show _ ≤ LinearMap.ker ((mulVecBilin K K).flip _ ∘ₗ adLinear L K) from sup_le
      g'.2 ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)⟩)).ge (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  rw [residualTerm2, ← Finset.mul_prod_erase _ _ (a := 0) (by simp), map_mul, map_zero, sub_zero, Polynomial.aeval_X] at hk
  change ad L K _ *ᵥ _ = 0
  rw [e, mulVec_smul, mulVec_mulVec, hk, zero_mulVec, smul_zero]

theorem curve_point_gives_solution (hIndexJ : J ∈ periodPoints2 L) (hU : IsNondegenerateSubalgebra L U) (l : S ≤ U) (matrixCentralizer : ∀ a ∈ Z, Intertwining2 L a (Z ⊔ U))
    (fx : ∀ a, Intertwining2 L a (Z ⊔ S) → Intertwining2 L a U) : DualityCondition L O 1 U := unimodular_of_reduced_nondegenerate (φ := φ) (hs := hs) fun x m a => by
  obtain ⟨o, weight_one, -⟩ := exists_killing_orthogonal_involutive (K := F) hIndexJ
  have u := reduce_bracket_mem (φ := φ) (hs := hs) hU.1
  have le : reduce2 φ hs S ≤ reduce2 φ hs U := fun _ a => a.imp fun _ b => ⟨l b.1, b.2⟩
  have z : ∀ a ∈ reduce2 φ hs Z, ∀ b ∈ reduce2 φ hs U, ad L F a *ᵥ b = 0 := by
    rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    exact ad_mulVec_eq_zero_map (matrixCentralizer _ p _ (Submodule.mem_sup_right q))
  have v := @aeval_mul_of_eigen _ _ _ _ _ _ _ _ _ _ _ hQ _ _ s h it fun a p b q => matrixCentralizer a p b (sup_le_sup_left l Z q)
  have r : ∀ a ∈ reduce2 φ hs U, ∀ b ∈ reduce2 φ hs U ⊓ o (reduce2 φ hs U), ad L F a *ᵥ b ∈ reduce2 φ hs U ⊓ o (reduce2 φ hs U) :=
    fun a p b q => ⟨u a p b q.1, (weight_one _ _).2 fun w c =>
      neg_eq_zero.1 ((killing_ad_mulVec_left a w b).symm.trans ((weight_one _ b).1 q.2 _ (u a p w c)))⟩
  have r1 := fun a p => (bracketSpan_le_iff.2 r (x := a) p).1
  have r2 := fun a p => iterate_bracket_stable (u a p) (r a p) 1
  have c := bracketSpan_le_iff.1 (nilpotent_subalgebra_eq_bot hIndexJ (fun a p => r2 a (r1 a p)) (fun a p => isNilpotent_ad_of_killing_orth hIndexJ (u a (r1 a p)) fun w t =>
    (killing_symm _ _).trans ((bracketSpan_le_iff (V := reduce2 φ hs U ⊓ o (reduce2 φ hs U)) (Q := killingOrthogonal L w)).2 (fun a p b q => (killing_ad_mulVec_left a b w).trans (neg_eq_zero.2 ((killing_symm _ _).trans
      ((weight_one _ b).1 q.2 _ (ad_mul_vec_antisymm a w ▸ neg_mem (t a p)))))) p)) (A := reduce2 φ hs Z ∪ reduce2 φ hs S)
    (fun a p b q => p.elim (fun p => z a p b (r1 b q) ▸ zero_mem _) fun p => r2 a (le p) b q) fun g N p => by
      obtain ⟨c, c1, c2⟩ := v le_sup_right p (Submodule.mem_sup_left (Submodule.mem_span_singleton_self g))
      exact ⟨_, c1, fun y q => (r1 y q).elim fun b t => t.2 ▸ ad_mulVec_eq_zero_map (fx _ c2 _ t.1)⟩)
  refine eq_zero_of_orthogonal_top hIndexJ fun y _ => ?_
  obtain ⟨d, d1, d2⟩ := v (Q := killingOrthogonal L x) le_top (fun b p w _ => (killing_ad_mulVec_left b w x).trans (by
    rw [p.elim (z b · x m) fun p => c b (le p) x ⟨m, (weight_one _ x).2 fun w t => (killing_symm _ _).trans (a w t)⟩, mulVec_zero,
      dotProduct_zero, neg_zero])) (m := y) trivial
  obtain ⟨x, m, rfl⟩ := m
  have k : x ⬝ᵥ killingMatrix2 L O *ᵥ d = 0 := Subtype.ext ((map_dotProduct_killingMatrix O.subtype x d).trans (hU.bracket_span_eq_top (Q := killingOrthogonal L (O.subtype ∘ d))
    (fun a p b _ => (killing_ad_mulVec_left a b _).trans (by
      rw [ad_mul_vec_antisymm a, show ad L K _ *ᵥ a = 0 from fx _ d2 a p, neg_zero, mulVec_zero, dotProduct_zero, neg_zero])) m :))
  exact (Submodule.sub_mem_iff_left _ (show φ ∘ d ∈ killingOrthogonal L (φ ∘ x) from (killing_symm _ _).trans
    ((map_dotProduct_killingMatrix φ x d).symm.trans (k ▸ map_zero φ)))).1 d1

end PureShimura2.BinaryPolynomial2.W
