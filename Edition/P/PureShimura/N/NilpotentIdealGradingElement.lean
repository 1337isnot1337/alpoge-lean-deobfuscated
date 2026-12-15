/- Reading edition
Iterates bracket spans of a Lie subspace to prove nilpotency via Killing form
orthogonality and constructs a grading element whose positive eigenspaces recover a
nilpotent ideal, finishing a product bound.
-/

import P.PureShimura.K.KillingFormFiltrationCriteria

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.L
open Matrix Module
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] {N V Q : Submodule K (Vec2 n K)} {z : Vec2 n K}

theorem bracketSpan_le_iff : bracketSpan L N V ≤ Q ↔ ∀ x ∈ N, ∀ v ∈ V, ad L K x *ᵥ v ∈ Q :=
  Submodule.span_le.trans ⟨fun h x a v b => h ⟨x, a, v, b, rfl⟩, fun h _ ⟨x, a, v, b, e⟩ => e ▸ h x a v b⟩
theorem upperBound3 (k : ℕ) : ∀ x ∈ N, ∀ v ∈ (bracketSpan L N)^[k] V, ad L K x *ᵥ v ∈ (bracketSpan L N)^[k + 1] V :=
  bracketSpan_le_iff.1 (Function.iterate_succ_apply' _ k V).ge
theorem iterate_bracket_stable (h : ∀ x ∈ N, ad L K z *ᵥ x ∈ N) (h' : ∀ v ∈ V, ad L K z *ᵥ v ∈ V) (k : ℕ) :
    ∀ v ∈ (bracketSpan L N)^[k] V, ad L K z *ᵥ v ∈ (bracketSpan L N)^[k] V := by
  induction k with
  | zero => exact h'
  | succ k ih =>
    exact fun v c => (bracketSpan_le_iff (Q := Submodule.comap (ad L K z).mulVecLin _)).2 (fun x a w b => (congrArg (· ∈ _)
      (base_scale_input z x w)).mpr (add_mem (upperBound3 k _ (h x a) w b) (upperBound3 k x a _ (ih w b))))
      ((Function.iterate_succ_apply' _ k V).le c)
theorem antitone_iterate_bracket (h : ∀ x ∈ N, ∀ v ∈ V, ad L K x *ᵥ v ∈ V) : Antitone fun k => (bracketSpan L N)^[k] V :=
  Monotone.antitone_iterate_of_map_le (fun _ _ l => bracketSpan_le_iff.2 fun x a v b => bracketSpan_le_iff.1 le_rfl x a v (l b)) (bracketSpan_le_iff.2 h)

section
variable {R : Type} [Field R] [Algebra K R]
theorem linearMap_comp_mulVec_map (φ : R →ₗ[K] K) (A : SquareMatrix n K) (w : Vec2 n R) : φ ∘ (A.map (algebraMap K R) *ᵥ w) = A *ᵥ (φ ∘ w) :=
  funext fun i => by simp [mulVec, dotProduct, ← Algebra.smul_def]
theorem ad_algebraMap_comp (x : Vec2 n K) : ad L R (algebraMap K R ∘ x) = (ad L K x).map (algebraMap K R) :=
  Matrix.ext fun i j => by
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, map_intCast, Function.comp_apply]
theorem functional_comp_mem_of_mem_span {y : Vec2 n R} (h : y ∈ Submodule.span R ((algebraMap K R ∘ ·) '' (N : Set (Vec2 n K)))) :
    ∀ φ : R →ₗ[K] K, φ ∘ y ∈ N := by
  induction h using Submodule.span_induction with
  | mem y h =>
    obtain ⟨x, h, rfl⟩ := h
    exact fun φ => (congrArg (· ∈ N) (funext fun i => ((mul_comm _ _).trans (φ.map_smul (x i) 1).symm).trans
      (congrArg φ (Algebra.algebraMap_eq_smul_one _).symm))).mp (N.smul_mem (φ 1) h)
  | zero => exact fun φ => (congrArg (· ∈ N) (funext fun i => φ.map_zero)).mpr N.zero_mem
  | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ N) (funext fun i => φ.map_add _ _)).mpr (N.add_mem (hy φ) (hz φ))
  | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft K c)
end

variable [CharZero K] {J : Vec2 n ℝ} (hIndexJ : J ∈ periodPoints2 L)
include hIndexJ
theorem isNilpotent_ad_of_killing_orth (h : ∀ x ∈ N, ad L K z *ᵥ x ∈ N) (h' : ∀ w, (∀ x ∈ N, ad L K w *ᵥ x ∈ N) → w ⬝ᵥ killingMatrix2 L K *ᵥ z = 0) :
    IsNilpotent (ad L K z) := by
  obtain ⟨R, _, _, _, _⟩ : ∃ (R : Type) (_ : Field R) (_ : Algebra K R), IsAlgClosed R ∧ CharZero R :=
    ⟨AlgebraicClosure K, _, inferInstance, inferInstance, inferInstance⟩
  refine (IsNilpotent.map_iff (f := (algebraMap K R).mapMatrix) (map_injective (algebraMap K R).injective)).1
    ((congrArg IsNilpotent (ad_algebraMap_comp z)).mp (isNilpotent_matrix_of_trace_criterion _ ((Submodule.span R ((algebraMap K R ∘ ·) ''
      (N : Set (Vec2 n K)))).map (adLinear L R)) ?_ fun y k => ?_))
  · rintro _ ⟨x, a, rfl⟩
    refine ⟨_, ?_, ad_bracket_eq_commutator _ x⟩
    rw [SetLike.mem_coe, ← mulVecLin_apply, ← Submodule.mem_comap]
    refine Submodule.span_le.2 ?_ a
    rintro _ ⟨x', a', rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply, ad_algebraMap_comp]
    exact Submodule.subset_span ⟨_, h x' a', funext fun i => (algebraMap K R).map_mulVec _ x' i⟩
  obtain ⟨w, hwEq, hwSpec⟩ := exists_killing_dual_of_derivation hIndexJ y
  rw [← hwEq]
  refine (forall_dual_apply_eq_zero_iff K _).1 fun φ => Eq.trans ?_ ((killing_symm _ _).trans (h' (φ ∘ w) fun x a => ?_))
  · rw [← linearMap_comp_mulVec_map, show killingMatrix2 L R = (killingMatrix2 L K).map (algebraMap K R) from Matrix.ext fun i j => by simp [killingMatrix2]]
    simp [dotProduct, ← Algebra.smul_def]
  · obtain ⟨v, v1, v2⟩ := k _ ⟨_, Submodule.subset_span ⟨x, a, rfl⟩, rfl⟩
    rw [ad_mul_vec_antisymm, neg_mem_iff, ← linearMap_comp_mulVec_map, ← ad_algebraMap_comp, ad_mul_vec_antisymm, mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2
      (killing_det_ne_zero (R := R) hIndexJ).isUnit) (dotProduct_eq _ _ fun u => (dotProduct_comm _ _).trans ((hwSpec _ u).trans
        ((congrArg (fun A => (A * ad L R u).trace) v2.symm).trans (((killing_symm u v).trans (killing_eq_trace_ad_mul v u)).symm.trans
          (dotProduct_comm _ _)))))]
    exact functional_comp_mem_of_mem_span (neg_mem v1) φ

theorem exists_grading_element4 {m : ℕ} (e : (bracketSpan L N)^[m] N = ⊥) (h : ∀ x ∈ N, ∀ z ∈ N, x ⬝ᵥ killingMatrix2 L K *ᵥ z = 0)
    (h' : ∀ z, (∀ x ∈ N, x ⬝ᵥ killingMatrix2 L K *ᵥ z = 0) → ∀ x ∈ N, ad L K z *ᵥ x ∈ N) : ∃ h : Vec2 n K,
    ⨆ k : ℤ, End.eigenspace (ad L K h).mulVecLin k = ⊤ ∧ N = ⨆ k > (0 : ℤ), End.eigenspace (ad L K h).mulVecLin k := by
  obtain ⟨o, weight_one, one_le_two_pow2⟩ := exists_killing_orthogonal_involutive (K := K) hIndexJ
  obtain ⟨G, g1, g2⟩ : ∃ G : ℤ → Submodule K (Vec2 n K), (∀ k : ℕ, G (k + 1) = (bracketSpan L N)^[k] N) ∧
      ∀ k : ℕ, G (-k) = o ((bracketSpan L N)^[k] N) :=
    ⟨fun j => if 0 < j then (bracketSpan L N)^[(j - 1).toNat] N else o ((bracketSpan L N)^[(-j).toNat] N), fun k => by
      simp [show (0 : ℤ) < k + 1 by omega], fun k => by simp⟩
  have cs : ∀ j : ℤ, (∃ k : ℕ, j = k + 1) ∨ j = -(0 : ℕ) ∨ ∃ k : ℕ, j = -(k + 1 : ℕ) := fun j => by
    rcases lt_trichotomy j 0 with c | c | c
    exacts [.inr (.inr ⟨(-j - 1).toNat, by omega⟩), .inr (.inl c), .inl ⟨(j - 1).toNat, by omega⟩]
  have hGNeg : ∀ k : ℕ, G (-(k + 1 : ℕ) + 1) = o ((bracketSpan L N)^[k] N) := fun k => (congrArg G (by omega)).trans (g2 k)
  have hGPos : ∀ k : ℕ, G (k + 1 + 1) = (bracketSpan L N)^[k + 1] N := fun k => g1 (k + 1)
  have hGZero : G (-(0 : ℕ) + 1) = N := g1 0
  have d : ∀ i, G (i + 1) = o (G (-i)) := fun i => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs i
    exacts [(hGPos k).trans ((congrArg o (g2 (k + 1))).trans (one_le_two_pow2 _)).symm, hGZero.trans ((congrArg o (g2 0)).trans (one_le_two_pow2 _)).symm,
      (hGNeg k).trans (congrArg o ((congrArg G (by omega)).trans (g1 k)).symm)]
  have hFixed := antitone_iterate_bracket fun z a => h' z fun x b => h x b z a
  have a : Antitone G := antitone_int_of_succ_le fun j => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs j
    · rw [hGPos, g1]
      exact hFixed k.le_succ
    · rw [hGZero, g2]
      exact fun z a => (weight_one _ z).2 fun x b => h x b z a
    · rw [hGNeg, g2]
      exact fun z a => (weight_one _ z).2 fun x b => (weight_one _ z).1 a x (hFixed k.le_succ b)
  have s : ∀ x ∈ N, ∀ j, ∀ z ∈ G j, ad L K x *ᵥ z ∈ G (j + 1) := fun x a j => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs j
    · rw [hGPos, g1]
      exact upperBound3 k x a
    · rw [hGZero, g2]
      exact fun z b => ad_mul_vec_antisymm x z ▸ neg_mem (h' z ((weight_one _ z).1 b) x a)
    · rw [hGNeg, g2]
      exact fun z b => (weight_one _ _).2 fun v c => neg_eq_zero.1 ((killing_ad_mulVec_left x v z).symm.trans ((weight_one _ z).1 b _ (upperBound3 k x a v c)))
  have p : ∀ k : ℕ, ∀ x ∈ (bracketSpan L N)^[k] N, ∀ j, ∀ z ∈ G j, ad L K x *ᵥ z ∈ G (j + (k + 1)) := fun k => by
    induction k with
    | zero => exact s
    | succ k ih =>
      intro x c j z t
      rw [ad_mul_vec_antisymm, neg_mem_iff]
      refine (bracketSpan_le_iff (Q := Submodule.comap (ad L K z).mulVecLin _)).2 (fun x a v b => ?_)
        ((Function.iterate_succ_apply' _ k N).le c)
      rw [Submodule.mem_comap, mulVecLin_apply, ad_mul_vec_antisymm, neg_mem_iff, eq_sub_of_add_eq (base_scale_input x v z).symm]
      exact sub_mem ((congrArg G (by omega)).le (s x a _ _ (ih v b j z t)))
        ((congrArg G (by omega)).le (ih v b _ _ (s x a j z t)))
  replace p : ∀ i, 0 < i → ∀ x ∈ G i, ∀ j, ∀ z ∈ G j, ad L K x *ᵥ z ∈ G (j + i) := fun i c => by
    obtain ⟨k, rfl⟩ | rfl | ⟨k, rfl⟩ := cs i
    exacts [g1 k ▸ p k, by omega, by omega]
  have t : G (-m) = ⊤ := (g2 m).trans (eq_top_iff.2 fun z _ => (weight_one _ z).2 fun x a =>
    (congrArg (· ⬝ᵥ _) (e.le a)).trans (zero_dotProduct _))
  obtain ⟨y, hy⟩ := exists_grading_of_filtration hIndexJ G m a t ((g1 m).trans e) (fun i j x b z c => by
    rcases lt_or_ge 0 i with k | k
    · exact add_comm j i ▸ p i k x b j z c
    rcases lt_or_ge 0 j with k' | k'
    · exact ad_mul_vec_antisymm x z ▸ neg_mem (p j k' z c i x b)
    rw [← sub_add_cancel (i + j) 1, d, weight_one]
    intro u v
    rw [← neg_eq_zero, ← killing_ad_mulVec_left, ad_mul_vec_antisymm, neg_dotProduct, neg_eq_zero]
    exact (weight_one _ z).1 ((d (j - 1)).le ((congrArg G (by omega)).le c)) _ ((congrArg G (by omega)).le
      (p _ (by omega) u v i x b))) fun i z c => (d i).ge ((weight_one _ z).2 c)
  exact ⟨y, eq_top_iff.2 (((t.symm.trans (congrArg G (by omega))).trans (hy (-m - 1))).trans_le
    (iSup₂_le_iSup _ _)), (g1 0).symm.trans (hy 0)⟩

omit hIndexJ
theorem productEquationBound_holds : Lie.ProductEquationBound := by
  rintro n L K _ _ ⟨J, hIndexJ⟩ U s - u
  obtain ⟨N, ⟨n1, hContains, hLieSub, hInvariant⟩, hMinimal⟩ := (wellFounded_gt (α := Submodule K (Vec2 n K))).has_min {N | U ≤ N ∧ Lie.Sub L N ∧
    (∀ x ∈ N, IsNilpotent (ad L K x)) ∧ ∀ g, Lie.isAutomorphismMatrix L g → U.map (mulVecLin g) = U → N.map (mulVecLin g) = N}
    ⟨U, le_rfl, s, u, fun _ _ => id⟩
  obtain ⟨m, e⟩ := bracketSpan_iterate_eq_bot hContains hLieSub
  obtain ⟨o, weight_one, one_le_two_pow2⟩ := exists_killing_orthogonal_involutive (K := K) hIndexJ
  obtain ⟨Q, hQDef, hQMem⟩ := exists_normalizer_subalgebra L N
  have l1 : N ≤ Q := fun x a => (hQMem x).2 (hContains x a)
  have hNLeO : N ≤ o Q := fun x a => (weight_one _ x).2 fun z b => (killing_eq_trace_ad_mul _ _).trans (trace_eq_zero_of_filtration_shift (fun k => (bracketSpan L N)^[k] ⊤) rfl (e ⊤)
    fun k v c => by
      rw [← mulVec_mulVec]; exact iterate_bracket_stable ((hQMem z).1 b) (fun _ _ => Submodule.mem_top) _ _ (upperBound3 k x a v c))
  have hOStable : ∀ z ∈ Q, ∀ x ∈ o Q, ad L K z *ᵥ x ∈ o Q := fun z a x b => (weight_one _ _).2 fun w c =>
    neg_eq_zero.1 ((killing_ad_mulVec_left z w x).symm.trans ((weight_one _ x).1 b _ (hQDef z a w c)))
  have hInfEq : Q ⊓ o Q = N := ((le_inf l1 hNLeO).eq_of_not_lt (hMinimal _ ⟨n1.trans (le_inf l1 hNLeO), fun x a z b =>
    ⟨hQDef x a.1 z b.1, hOStable x a.1 z b.2⟩, fun x a => isNilpotent_ad_of_killing_orth hIndexJ ((hQMem x).1 a.1) fun w c => (weight_one _ x).1 a.2 w ((hQMem w).2 c),
    fun g a b => by
      obtain ⟨g', e'⟩ := a.1.exists_right_inv
      have i : Function.Injective (mulVecLin g) := mulVec_injective_iff_isUnit.2 a.1
      have k : ∀ V : Submodule K (Vec2 n K), (∀ x ∈ V, g *ᵥ x ∈ V) → V.map (mulVecLin g) = V := fun V c =>
        Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 c)
          (Submodule.equivMapOfInjective _ i V).finrank_eq.symm
      have hInclusion := k Q fun z c => (hQMem _).2 fun x t => by
        obtain ⟨x', t', rfl⟩ := (hInvariant g a b).ge t
        exact (hInvariant g a b).le ⟨_, (hQMem z).1 c x' t', harm.monoElt a.2 z x'⟩
      rw [Submodule.map_inf _ i, hInclusion, k _ fun x c => (weight_one _ _).2 fun z t => ?_]
      obtain ⟨z', t', rfl⟩ := hInclusion.ge t
      rw [mulVecLin_apply, ← vecMul_transpose g z', ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, harm.killingMatrix2 a.2 e']
      exact (weight_one _ x).1 c z' t'⟩)).symm
  have hIterLe : ∀ k, (bracketSpan L N)^[k] (o Q) ≤ N → o Q ≤ N := fun k => by
    induction k with
    | zero => exact id
    | succ k ih =>
      exact fun c => ih fun v a => hInfEq.le ⟨(hQMem v).2 fun x b => ad_mul_vec_antisymm v x ▸ neg_mem (c (upperBound3 k x b v a)),
        antitone_iterate_bracket (fun x b => hOStable x (l1 b)) k.zero_le a⟩
  obtain ⟨h, h1, h2⟩ := exists_grading_element4 hIndexJ (e N) (fun x a z b => (weight_one _ z).1 (hNLeO b) x (l1 a)) fun z c =>
    (hQMem z).1 ((one_le_two_pow2 Q).le ((weight_one _ z).2 fun x a => c x (hIterLe m ((e _).trans_le bot_le) a)))
  exact ⟨h, h1, n1.trans_eq h2, fun g a b => h2 ▸ hInvariant g a b⟩

end PureShimura2.L
