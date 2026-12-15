/- Reading edition
Proves that strictly positively graded matrices are nilpotent, that reduced rings admit no
nonzero weight zero nilpotent adjoint elements, and conjugates suitable automorphisms by
unipotent elements into weight permuting monomial matrices.
-/

import P.PureShimura.C.ChevalleyGroupBruhatDecomposition
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R]
open SecondAuxIndex (WittMultiIndex IntLatticeAut AdmissibleRing IsRegularCoweight)
variable {ν ρ : Fin l → ℤ} {Λ Λ' : AuxVar2 l} {S : Set (Fin l → ℤ)} {g g' M : SquareMatrix n R} {y d : Vec2 n R} {w w' : IntLatticeAut l}

theorem Std.mem_transporter_of_generators (σ : Std H) (Λ ρ ν) : ∃ ω ∈ weylSubmonoid H Λ, ∀ v, SlotIndex H ρ Λ v → 0 ≤ ω v ⬝ᵥ ν := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun p : Fin n × Fin n => H.wt p.1 ⬝ᵥ ρ * H.wt p.2 ⬝ᵥ ν
  obtain ⟨_, ⟨ω, h, rfl⟩, hWeightSumMax⟩ := Int.exists_greatest_of_bdd (P := fun z => ∃ ω ∈ weylSubmonoid H Λ, ∑ a, H.wt a ⬝ᵥ ρ * ω (H.wt a) ⬝ᵥ ν = z)
    ⟨∑ _a : Fin n, M, by
      rintro _ ⟨ω, h, rfl⟩
      exact Finset.sum_le_sum fun a _ => by obtain ⟨b, e⟩ := (σ.weyl_preserves_weights_and_lattice h).1 _ ⟨a, rfl⟩; exact e ▸ hM (a, b)⟩ ⟨_, 1, one_mem _, rfl⟩
  refine ⟨ω, h, fun v p => ?_⟩
  obtain ⟨i, rfl⟩ := p.1
  obtain ⟨j, m, μ, c⟩ := σ.exists_sl2_data p.discriminant_ne_zero_of_adjoint
  have := hWeightSumMax _ ⟨_, mul_mem h (reflection_mem_weylMonoid c p.2.1), rfl⟩
  simp only [Module.End.mul_apply, reflection_apply2, map_sub, map_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul, mul_comm (_ ⬝ᵥ ρ) (_ ⬝ᵥ μ), sub_le_self_iff] at this
  exact (mul_nonneg_iff_of_pos_left (by have := c.weight_sum2 ρ; have := mul_pos c.scaled_adjoint_product_nonneg p.2.2; omega)).1 this
theorem Std.weight_equiv_ext (σ : Std H) (h : ∀ b, w (H.wt b) = w' (H.wt b)) : w = w' := AddEquiv.ext fun v => by
  rw [pi_eq_sum_univ' v, map_sum, map_sum]
  exact Finset.sum_congr rfl fun k _ => by obtain ⟨b, e⟩ := σ.base.1 k; rw [map_zsmul, map_zsmul, ← e, h]
theorem Std.ad_weight_zero_eq_diagonal (σ : Std H) (hy : y ∈ supportedOn2 H R {0}) : ∃ t, ad H.L R y = degree4 H t := by
  choose s hs using σ.base.1
  refine ⟨fun k => ∑ i, y i * H.L.c i (s k) (s k), (ad_eq_diagonal_of_weight_zero hy).trans (congrArg _ (funext fun a => ?_))⟩
  simp only [dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => (em (H.wt i = 0)).elim (fun f => ?_) fun f => by simp [hy i f]
  obtain ⟨t, ht⟩ := σ.ratio_scalar_descends (y := Pi.single i 1) (single_mem_supportedOn (S := {0}) f)
  have e : ∀ a, (H.L.c i a a : ℝ) = ∑ k, H.wt a k * t k := fun a => by simpa [coeff_operator_eigen_eq, degree4, dotProduct] using congrFun₂ ht a a
  rw [show H.L.c i a a = ∑ k, H.wt a k * H.L.c i (s k) (s k) from Int.cast_injective (α := ℝ) (by simp [e, hs, Pi.single_apply])]
  simp [Finset.mul_sum, mul_left_comm]
theorem conj_mem_group_of_weight_permutation (δ : AdmissibleRing H R) (hm : harm H.L g) (e : g * g' = 1) (h : WittMultiIndex H w g) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b))
    (hΛ : ∀ b, H.wt b ∈ Λ → w (H.wt b) ∈ Λ') {k} (hk : k ∈ G H Λ ⊤) : g * k * g' ∈ G H Λ' ⊤ :=
  have e' := mul_eq_one_comm.1 e
  have q : ∀ a b, g * a * g' * (g * b * g') = g * (a * b) * g' := fun a b => by simp only [mul_assoc, ← mul_assoc g' g, e', one_mul]
  SecondAuxIndex.G_induction (P := fun k => g * k * g' ∈ G H Λ' ⊤) (fun u _ => T_le_G (δ.tor ((hm.mul (SecondAuxIndex.torusElement_isHomogeneous u)).mul (hm.inv2 e))
      ((q _ _).trans (by rw [SecondAuxIndex.torusElement_mul_inv, mul_one, e])) (fun a b f => (h.mul (SecondAuxIndex.torus_weight_preserving (SecondAuxIndex.torusElement_mem_torus u))).mul (h.inv2 e) a b
        (by simpa [sub_eq_zero] using f)) fun _ => trivial))
    (fun i a b c _ => by
      obtain ⟨j, f⟩ := hw i
      rw [h.conj hm a f, mul_assoc, e, mul_one]
      exact rootElt_mem_G (f ▸ (map_ne_zero_iff w w.injective).2 a) (f ▸ hΛ i b) trivial) (fun a b c d => q a b ▸ mul_mem c d) hk
theorem pow_sub_diagonal_pow_mem_positive (h : M - diagonal d ∈ TaggedSlotIndex H R (positiveHalfspace ρ)) (k : ℕ) : M ^ k - diagonal d ^ k ∈ TaggedSlotIndex H R (positiveHalfspace ρ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show M ^ (k + 1) - diagonal d ^ (k + 1) = (M ^ k - diagonal d ^ k) * (M - diagonal d) + (M ^ k - diagonal d ^ k) * diagonal d +
      diagonal d ^ k * (M - diagonal d) by rw [pow_succ, pow_succ]; noncomm_ring]
    exact add_mem (add_mem (mul_mem_graded_of_add_mem ih h fun v a w b => (add_pos a b).trans_eq (add_dotProduct v w ρ).symm)
      (mul_mem_graded_of_add_mem ih (diagonal_mem_graded (S := {0}) rfl d) (by rintro v a _ rfl; rwa [add_zero])))
      (mul_mem_graded_of_add_mem (diagonal_pow d k ▸ diagonal_mem_graded (S := {0}) rfl _) h (by rintro _ rfl v a; rwa [zero_add]))
theorem isNilpotent_of_mem_positive (h : M ∈ TaggedSlotIndex H R (positiveHalfspace ρ)) : IsNilpotent M := by
  have h0 : M ∈ TaggedSlotIndex H R (affineLineGrading Set.univ ρ 0) := mem_of_subset2 h fun _ a => ⟨trivial, a⟩
  have : ∀ k, M ^ (k + 1) ∈ TaggedSlotIndex H R (affineLineGrading Set.univ ρ k) := fun k => by
    induction k with
    | zero => rwa [zero_add, pow_one]
    | succ k ih => rw [pow_succ]; exact mul_mem_affineLineGrading (S := Set.univ) (j := k) (k := 0) (fun _ _ _ _ => trivial) ih h0
  obtain ⟨k, hk⟩ := Finite.exists_le fun p : Fin n × Fin n => ((H.wt p.1 - H.wt p.2) ⬝ᵥ ρ).toNat
  exact ⟨k + 1, Matrix.ext fun a b => this k a b fun c => c.2.not_ge (Int.toNat_le.1 (hk (a, b)))⟩
theorem exists_weight_zero_part (r : IsRegularCoweight H ⊤ ρ) (hy : y ∈ supportedOn2 H R (natSmulCancels ρ)) : ∃ h ∈ supportedOn2 H R {0}, y - h ∈ supportedOn2 H R (positiveHalfspace ρ) := by
  obtain ⟨v, a, b, c⟩ := exists_projection_supportedOn (H := H) {0} y
  refine ⟨v, a, neg_sub v y ▸ neg_mem fun i f => (em (H.wt i = 0)).elim (fun e => b i (not_not.2 e)) fun e => ?_⟩
  exact sub_mem (c _ hy) hy i fun t => f (lt_of_le_of_ne t (r i e trivial).symm : 0 < H.wt i ⬝ᵥ ρ)
theorem TaggedIndex.mem_positive_of_nilpotent_ad [IsReduced R] (γ : TaggedIndex H R) (r : IsRegularCoweight H ⊤ ρ) (hy : y ∈ supportedOn2 H R (natSmulCancels ρ)) (h : IsNilpotent (ad H.L R y)) : y ∈ supportedOn2 H R (positiveHalfspace ρ) := by
  obtain ⟨v, a, b⟩ := exists_weight_zero_part r hy
  obtain ⟨k, hk⟩ := h
  have := ad_mem_graded_of_support b
  rw [ad_sub, ad_eq_diagonal_of_weight_zero a] at this
  rwa [γ.inj ((ad_eq_diagonal_of_weight_zero a).trans (diagonal_eq_zero.2 (funext fun s => IsNilpotent.eq_zero ⟨k, by
    simpa [hk, diagonal_pow] using pow_sub_diagonal_pow_mem_positive this k s s (by simp [positiveHalfspace])⟩))), sub_zero] at b
theorem TaggedIndex.eq_zero_of_weight_zero_nilpotent [IsReduced R] (γ : TaggedIndex H R) (hy : y ∈ supportedOn2 H R {0}) (h : IsNilpotent (ad H.L R y)) : y = 0 :=
  γ.inj ((ad_eq_diagonal_of_weight_zero hy).trans (diagonal_eq_zero.2 (funext fun s => IsNilpotent.eq_zero (h.imp fun k hk => by
    simpa [ad_eq_diagonal_of_weight_zero hy, diagonal_pow] using congrFun₂ hk s s))))
theorem TaggedIndex.mem_weightSupport_of_killing_vanish (γ : TaggedIndex H R) (h : ∀ a, -H.wt a ∉ S → (PureShimura2.killingMatrix2 H.L R *ᵥ y) a = 0) : y ∈ supportedOn2 H R S := by
  obtain ⟨v, v1, v2, -⟩ := exists_projection_supportedOn (H := H) S y
  rwa [← sub_eq_zero.1 (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.killingMatrix2) (a₂ := 0) (funext fun a => ?_) : v - y = 0)]
  rw [mulVec_zero, Pi.zero_apply]
  exact (em _).elim (fun f => killingMatrix_mulVec_apply_eq_zero v2 (not_not.2 f)) fun f => by rw [mulVec_sub, Pi.sub_apply, killingMatrix_mulVec_apply_eq_zero v1 f, h a f, sub_zero]
theorem killing_invariant_of_homogeneous (hm : harm H.L g) (e : g * g' = 1) (v y : Vec2 n R) : (g *ᵥ v) ⬝ᵥ killingMatrix2 H.L R *ᵥ y = v ⬝ᵥ killingMatrix2 H.L R *ᵥ g' *ᵥ y := by
  conv_rhs => rw [← hm.killingMatrix2 e, mulVec_mulVec, mul_assoc, e, mul_one, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem isNilpotent_ad_mulVec (hm : harm H.L g) (e : g * g' = 1) (h : IsNilpotent (ad H.L R y)) : IsNilpotent (ad H.L R (g *ᵥ y)) :=
  h.imp fun k hk => by rw [← mul_one (_ ^ k), ← e, ← mul_assoc, ← (SemiconjBy.pow_right (hm y) k).eq, hk, mul_zero, zero_mul]
variable (H R) in
def ControlAssignment : Prop := ∀ (f : Fin l → Fin n) a b k, (H.wt a - H.wt b ᵥ* of fun j => H.wt (f j)) k ≠ 0 →
  IsUnit (((H.wt a - H.wt b ᵥ* of fun j => H.wt (f j)) k : ℤ) : R)
theorem exists_controlAssignment_of_factorial_unit : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → ControlAssignment H R :=
  (Finite.exists_le fun p : (Fin l → Fin n) × Fin n × Fin n × Fin l =>
    ((H.wt p.2.1 - H.wt p.2.2.1 ᵥ* of fun j => H.wt (p.1 j)) p.2.2.2).natAbs).imp fun _ h _ e _ _ u f a b k z =>
      det_unit_and_eq_inv_mul_vec u z ((h (f, a, b, k)).trans e)

variable {k : Type} [Field k] {g g' : SquareMatrix n k}
theorem TaggedIndex.mem_of_killing_perp_perp (γ : TaggedIndex H k) {W : Submodule k (Vec2 n k)} {y} (h : ∀ v, (∀ w ∈ W, w ⬝ᵥ PureShimura2.killingMatrix2 H.L k *ᵥ v = 0) → y ⬝ᵥ PureShimura2.killingMatrix2 H.L k *ᵥ v = 0) :
    y ∈ W := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W y).1 fun f hf => by
  obtain ⟨v, hWitness⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 γ.killingMatrix2) fun i => f (Pi.single i 1)
  have : ∀ w, w ⬝ᵥ PureShimura2.killingMatrix2 H.L k *ᵥ v = f w := fun w => by
    conv_rhs => rw [pi_eq_sum_univ' w, map_sum]
    simp only [hWitness, dotProduct, map_smul, smul_eq_mul]
  exact this y ▸ h v fun w a => (this w).trans ((Submodule.mem_dualAnnihilator f).1 hf w a)
theorem IsGoodRing.exists_weight_matrix_of_stabilizer (γ : IsGoodRing H k) (μ : ControlAssignment H k) (hm : harm H.L g) (e : g * g' = 1) (p : g' ∈ PrimeFieldClosure2 H k {0}) :
    ∃ V : Matrix (Fin l) (Fin l) ℤ, ∀ a b, g a b ≠ 0 → H.wt a = H.wt b ᵥ* V := by
  choose s hs using γ.standard_statement.base.1
  choose f hf using fun j => SecondAuxIndex.exists_ne_zero_of_mul_eq_one e (s j)
  refine ⟨of fun j => H.wt (f j), fun a b h => sub_eq_zero.1 (funext fun i => by_contra fun z => (μ f a b i z).ne_zero ?_)⟩
  obtain ⟨y, hy⟩ := γ.tripleUltrafilter (ad_degree_commutator (Pi.single i 1))
  obtain ⟨t, ht⟩ := γ.standard_statement.ad_weight_zero_eq_diagonal (p y fun _ => γ.apply_eq_zero_of_ad_mem (hy ▸ degree_mem_weightZero _))
  have q : ∀ a b, g a b ≠ 0 → (H.wt a i : k) = ∑ j, H.wt b j * t j := fun a b h => mul_left_cancel₀ h (by
    have := congrFun₂ (hm (g' *ᵥ y)) a b
    rw [mulVec_mulVec, e, one_mulVec, ← hy, ht, degree4, degree4, mul_diagonal, diagonal_mul, dotProduct_single_one] at this
    exact (mul_comm _ _).trans this.symm)
  simp [vecMul, dotProduct, q a b h, q _ _ (hf _), hs, Pi.single_apply]
theorem IsGoodRing.degree_le_of_bounded_shear (γ : IsGoodRing H k) (μ : ControlAssignment H k) (hm : harm H.L g) (e : g * g' = 1) (p : g ∈ PrimeFieldClosure2 H k {0}) (p' : g' ∈ PrimeFieldClosure2 H k {0}) : ∃ w, WittMultiIndex H w g := by
  obtain ⟨V, h⟩ := γ.exists_weight_matrix_of_stabilizer μ hm e p'
  obtain ⟨V', h'⟩ := γ.exists_weight_matrix_of_stabilizer μ (hm.inv2 e) (mul_eq_one_comm.1 e) p
  have v : V' * V = 1 := Matrix.ext fun i j => by
    obtain ⟨a, ha⟩ := γ.standard_statement.base.1 i
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Matrix.mul_apply.symm.trans (congrFun₂ e a a)).trans_ne (by simp))
    have := h a b (left_ne_zero_of_mul hb)
    rw [h' b a (right_ne_zero_of_mul hb), vecMul_vecMul, ha, single_one_vecMul] at this
    exact (congrFun this j).symm.trans (by simp [Pi.single_apply, one_apply, eq_comm])
  exact ⟨⟨⟨(· ᵥ* V), (· ᵥ* V'), fun a => by simp [mul_eq_one_comm.1 v], fun a => by simp [v]⟩, fun a b => add_vecMul V a b⟩,
    fun a b f => by_contra fun z => f (h a b z)⟩
theorem TaggedIndex.exists_lift_in_orthogonal (γ : TaggedIndex H k) (r : IsRegularCoweight H ⊤ ρ) {Q P : Submodule k (Vec2 n k)} (hNilpotent3 : ∀ z ∈ Q, IsNilpotent (ad H.L k z))
    (o' : ∀ v, (∀ w ∈ Q, w ⬝ᵥ PureShimura2.killingMatrix2 H.L k *ᵥ v = 0) → v ∈ P) {h} (h0 : h ∈ supportedOn2 H k {0}) : ∃ y, y - h ∈ supportedOn2 H k (positiveHalfspace ρ) ∧ y ∈ P := by
  have o : ∀ v, (∀ w ∈ supportedOn2 H k (positiveHalfspace ρ), w ⬝ᵥ PureShimura2.killingMatrix2 H.L k *ᵥ v = 0) → v ∈ supportedOn2 H k (natSmulCancels ρ) := fun v a => γ.mem_weightSupport_of_killing_vanish fun b c => by
    simpa using a _ (single_mem_supportedOn (b := b) (by simpa [natSmulCancels, positiveHalfspace] using c))
  obtain ⟨z, a, y, b, c⟩ := Submodule.mem_sup.1 (γ.mem_of_killing_perp_perp (y := h) (W := supportedOn2 H k (positiveHalfspace ρ) ⊔ supportedOn2 H k (natSmulCancels ρ) ⊓ P) fun v hWitness => by
      obtain ⟨p, p1, q, hqMem, rfl⟩ := Submodule.mem_sup.1 (γ.mem_of_killing_perp_perp (y := v) (W := supportedOn2 H k (positiveHalfspace ρ) ⊔ Q)
        fun t ht => (killing_symm _ _).trans (hWitness t (Submodule.mem_sup_right ⟨o t fun w a => ht w (Submodule.mem_sup_left a),
          o' _ fun w a => ht _ (Submodule.mem_sup_right a)⟩)))
      have p2 : p ∈ supportedOn2 H k (natSmulCancels ρ) := fun i a => p1 i fun b => a (le_of_lt b : 0 ≤ H.wt i ⬝ᵥ ρ)
      have := add_mem p1 (γ.mem_positive_of_nilpotent_ad r ((add_mem_cancel_left p2).1
        (o _ fun w a => hWitness w (Submodule.mem_sup_left a))) (hNilpotent3 q hqMem))
      exact Finset.sum_eq_zero fun a _ => (em (H.wt a = 0)).elim (fun c => mul_eq_zero_of_right _ (killingMatrix_mulVec_apply_eq_zero this (by simp [c, positiveHalfspace])))
        fun c => mul_eq_zero_of_left (h0 a c) _)
  exact ⟨y, by rw [← c, sub_add_cancel_right]; exact neg_mem a, b.2⟩
theorem TaggedIndex.exists_rounded_average (γ : TaggedIndex H k) (r : IsRegularCoweight H ⊤ ρ) (hm : harm H.L g) (e : g * g' = 1) {h} (h0 : h ∈ supportedOn2 H k {0}) :
    ∃ y, y - h ∈ supportedOn2 H k (positiveHalfspace ρ) ∧ g' *ᵥ y ∈ supportedOn2 H k (natSmulCancels ρ) :=
  γ.exists_lift_in_orthogonal r (Q := (supportedOn2 H k (positiveHalfspace ρ)).map g.mulVecLin) (P := (supportedOn2 H k (natSmulCancels ρ)).comap g'.mulVecLin)
    (by rintro _ ⟨q, a, rfl⟩; exact isNilpotent_ad_mulVec hm e (isNilpotent_of_mem_positive (ad_mem_graded_of_support a))) (fun v a => γ.mem_weightSupport_of_killing_vanish fun b c => by
      rw [← single_one_dotProduct b (_ *ᵥ _)]
      exact (killing_invariant_of_homogeneous hm e _ v).symm.trans (a _ ⟨_, single_mem_supportedOn (b := b) (by simpa [natSmulCancels, positiveHalfspace] using c), rfl⟩)) h0
theorem IsGoodRing.exists_upper_conj_weight_monomial (γ : IsGoodRing H k) (μ : ControlAssignment H k) (r : IsRegularCoweight H ⊤ ρ) (hm : harm H.L g) (e : g * g' = 1) (p : g' ∈ PrimeFieldClosure2 H k Λ)
    (p' : g' ∈ PrimeFieldClosure2 H k (Λ : Set _)ᶜ) : ∃ u ∈ Upper H Λ ⊤ ρ, ∃ u' ∈ Upper H Λ ⊤ ρ, ∃ w, WittMultiIndex H w (u * g * u') := by
  obtain ⟨h, d, hd, h0, d1, -⟩ := γ.reg2
  obtain ⟨xVec, x1, hxSpec⟩ := γ.exists_rounded_average r hm e h0
  obtain ⟨y, hyMem, hyAux, -⟩ := exists_projection_supportedOn (H := H) Λ xVec
  have z0 : ∀ {h : Vec2 n k}, h ∈ supportedOn2 H k {0} → h ∈ supportedOn2 H k Λ := fun a b c => a b fun f => c (f ▸ zero_mem Λ)
  have hyProperty := p y hyMem
  have y2 : g' *ᵥ y ∈ supportedOn2 H k (natSmulCancels ρ) := fun a f => (em (H.wt a ∈ Λ)).elim (fun t => by
    rw [← sub_add_cancel y xVec, mulVec_add, Pi.add_apply, hxSpec a f, p' _ hyAux a (not_not.2 t), add_zero]) (hyProperty a)
  obtain ⟨u, u1, huSpec⟩ := γ.exists_integral_conjugate (Λ := Λ) (ν := ρ) (y := y) hd h0 (fun a f => d1 a (ne_zero_of_mem_level f)) fun a f => (em (H.wt a ∈ Λ)).elim (fun t => by
    rw [← sub_add_sub_cancel y xVec, Pi.add_apply, x1 a fun b => f ⟨t, b⟩, hyAux a (not_not.2 t), add_zero]) (sub_mem hyMem (z0 h0) a)
  obtain ⟨u', huPrimeMem, u4, huPrimeSpec⟩ := γ.exists_inv_mem u1
  have m1 := (γ.mem_upper_iff.1 u1).1.mul hm
  have e1 := SecondAuxIndex.mul_inv_pair u4 e
  have hMulVecEqH : (u * g) *ᵥ g' *ᵥ y = h := by rw [mulVec_mulVec, mul_assoc, e, mul_one, huSpec]
  generalize g' *ᵥ y = y at y2 hMulVecEqH hyProperty
  obtain ⟨h', a1, a2⟩ := exists_weight_zero_part r y2
  obtain ⟨t, ht⟩ := γ.standard_statement.ad_weight_zero_eq_diagonal a1
  have d2 : ∀ a, 0 < H.wt a ⬝ᵥ ρ → IsUnit ((fun j => (H.wt a j : k)) ⬝ᵥ t) := fun a f => by
    have st : ∀ v ∈ supportedOn2 H k {v | H.wt a ⬝ᵥ ρ ≤ v ⬝ᵥ ρ}, (ad H.L k y).mulVecLin v ∈ supportedOn2 H k {v | H.wt a ⬝ᵥ ρ ≤ v ⬝ᵥ ρ} := fun v b =>
      mulVec_mem_supportedOn_of_graded (ad_mem_graded_of_support y2) b fun p c q f => (le_add_of_nonneg_of_le c f).trans_eq (add_dotProduct p q ρ).symm
    obtain ⟨⟨v, v1⟩, v2⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero ((ad H.L k y).mulVecLin.restrict st)).2
      fun v z => Subtype.ext (by
        have hAdMulVecEq := m1.monoElt y v
        rw [show ad H.L k y *ᵥ v.1 = 0 from congrArg Subtype.val z, mulVec_zero, hMulVecEqH, hd] at hAdMulVecEq
        have hMulVecMemZeroWeight : (u * g) *ᵥ v.1 ∈ supportedOn2 H k {0} := fun b c => (d1 b c).mul_right_eq_zero.1 ((mulVec_diagonal _ _ b).symm.trans (congrFun hAdMulVecEq b).symm)
        have hActionAux := γ.eq_zero_of_weight_zero_nilpotent hMulVecMemZeroWeight (isNilpotent_ad_mulVec m1 e1 (isNilpotent_of_mem_positive (ρ := ρ) (ad_mem_graded_of_support fun b c => v.2 b fun p => c (f.trans_le p))))
        rw [← one_mulVec v.1, ← mul_eq_one_comm.1 e1, ← mulVec_mulVec, hActionAux, mulVec_zero]; rfl)) ⟨_, single_mem_supportedOn (b := a) (le_refl (H.wt a ⬝ᵥ ρ))⟩
    have := mulVec_mem_supportedOn_of_graded (S'' := {v | H.wt a ⬝ᵥ ρ < v ⬝ᵥ ρ}) (ad_mem_graded_of_support a2) v1
      (fun p c q f => (lt_add_of_pos_of_le c f).trans_eq (add_dotProduct p q ρ).symm) a (lt_irrefl (H.wt a ⬝ᵥ ρ))
    rw [ad_sub, sub_mulVec, show ad H.L k y *ᵥ v = Pi.single a 1 from congrArg Subtype.val v2, ht, degree4, Pi.sub_apply, mulVec_diagonal,
      Pi.single_eq_same, sub_eq_zero] at this
    exact IsUnit.of_mul_eq_one _ this.symm
  obtain ⟨v, v1, v2⟩ := γ.exists_integral_conjugate (Λ := Λ) (ν := ρ) (y := y) ht a1 (fun a f => d2 a f.2) fun a f =>
    (em (H.wt a ∈ Λ)).elim (fun t => a2 a fun b => f ⟨t, b⟩) (sub_mem hyProperty (z0 a1) a)
  obtain ⟨v', v3, hvPrimeAux, hvPrimeSpec⟩ := γ.exists_inv_mem v1
  have hProductMem := m1.mul (γ.mem_upper_iff.1 v3).1
  have e2 := SecondAuxIndex.mul_inv_pair e1 hvPrimeSpec
  have q := hProductMem h'
  rw [← v2, mulVec_mulVec, mul_assoc _ v' v, hvPrimeSpec, mul_one, hMulVecEqH, v2, ht, hd, degree4] at q
  have q' := congrArg (fun M => v * (g' * u') * M * (v * (g' * u'))) q
  simp only [← mul_assoc (v * (g' * u')) (u * g * v'), mul_eq_one_comm.1 e2, one_mul] at q'
  rw [mul_assoc _ (diagonal d * _), mul_assoc (diagonal d), e2, mul_one] at q'
  have d0 : ∀ a, H.wt a = 0 → d a = 0 := fun a f => by
    obtain ⟨s, hs⟩ := γ.standard_statement.ad_weight_zero_eq_diagonal h0
    simp [congrFun (diagonal_injective (hd.symm.trans hs)) a, f, dotProduct]
  refine ⟨u, u1, v', v3, γ.degree_le_of_bounded_shear μ hProductMem e2 (mem_stabilizer_iff_entries_zero.2 fun a b p f => (d1 a p).mul_right_eq_zero.1 ?_) (mem_stabilizer_iff_entries_zero.2 fun a b p f => ?_)⟩
  · simpa [show H.wt b = 0 from f, dotProduct, -mul_eq_zero] using (congrFun₂ q a b).symm
  · have := congrFun₂ q' a b
    rw [mul_diagonal, diagonal_mul, d0 b f, mul_zero] at this
    refine (IsUnit.mul_right_eq_zero ?_).1 this
    obtain ⟨j, _, _, c⟩ := γ.standard_statement.exists_sl2_data p
    exact (r a p trivial).lt_or_gt.elim (fun z => by simpa [c.neg2, dotProduct] using d2 j (by simpa [c.neg2] using z)) (d2 a)
theorem IsGoodRing.weight_perm_mem_weyl (γ : IsGoodRing H k) (δ : AdmissibleRing H k) (hg : g ∈ G H Λ ⊤) (h : WittMultiIndex H w g) : toLinearEnd w ∈ weylSubmonoid H Λ := by
  obtain ⟨u, a, s, ⟨b, w', c, d⟩, u', f, e⟩ := γ.bruhat_decomposition (SecondAuxIndex.ones_coweight_regular γ.standard_statement) (SecondAuxIndex.ones_coweight_regular γ.standard_statement) hg
  obtain ⟨v, v1, -, v2⟩ := γ.exists_inv_mem a
  obtain rfl := δ.target_matches (γ.G_le_heightSubmodule hg).1 (by simpa only [map_zero] using h.isActiveSlot 0) b c v1 f (by rw [e, ← mul_assoc, ← mul_assoc, v2, one_mul])
  rwa [γ.standard_statement.weight_equiv_ext (w := w) (w' := w') fun b => ?_]
  obtain ⟨a, ha⟩ := SecondAuxIndex.exists_ne_zero_of_mul_eq_one (γ.G_le_units hg).choose_spec.2.1 b
  exact (not_not.1 (mt (h a b) ha)).symm.trans (not_not.1 (mt (c a b) ha))

end PureShimura2.FiniteGrowthAlgebra
