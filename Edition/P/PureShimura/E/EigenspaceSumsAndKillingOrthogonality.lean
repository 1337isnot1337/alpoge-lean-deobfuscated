/- Reading edition
Studies spans of integer eigenvectors of an adjoint operator, proving bracket
compatibility, Killing orthogonality when eigenvalue sums are nonzero, finitely many
relevant eigenvalues, and conjugacy of integral semisimple elements into the torus.
-/

import P.PureShimura.W.WeylTransportAndBruhatResidueSplitting
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R]
open SecondAuxIndex (WittMultiIndex IntLatticeAut AdmissibleRing IsRegularCoweight)
variable {K : Type} [Field K] {S S' S'' : Set ℤ} {h y v : Vec2 n K}

variable (H h) in
def consistentBlockSum (S : Set ℤ) : Submodule K (Vec2 n K) := .span K {v | ∃ j ∈ S, ad H.L K h *ᵥ v = (j : K) • v}
theorem mem_consistentBlockSum_of_eigenvector {j} (a : j ∈ S) (b : ad H.L K h *ᵥ v = (j : K) • v) : v ∈ consistentBlockSum H h S := Submodule.subset_span ⟨j, a, b⟩
theorem consistentBlockSum_le {W : Submodule K (Vec2 n K)} (e : ∀ j ∈ S, ∀ v, ad H.L K h *ᵥ v = (j : K) • v → v ∈ W) : consistentBlockSum H h S ≤ W :=
  Submodule.span_le.2 fun v ⟨j, a, b⟩ => e j a v b
theorem consistentBlockSum_mono (e : S ⊆ S') : consistentBlockSum H h S ≤ consistentBlockSum H h S' := Submodule.span_mono fun _ ⟨j, a, b⟩ => ⟨j, e a, b⟩
theorem bilinear_mem_of_mem_consistentBlockSum {M : Type} [AddCommGroup M] [Module K M] (f : Vec2 n K →ₗ[K] Vec2 n K →ₗ[K] M) {W : Submodule K M}
    (e : ∀ i ∈ S, ∀ j ∈ S', ∀ y v, ad H.L K h *ᵥ y = (i : K) • y → ad H.L K h *ᵥ v = (j : K) • v → f y v ∈ W)
    (hy : y ∈ consistentBlockSum H h S) (hWitness : v ∈ consistentBlockSum H h S') : f y v ∈ W :=
  consistentBlockSum_le (W := W.comap (f.flip v)) (fun i a y b => consistentBlockSum_le (W := W.comap (f y)) (fun j c v d => e i a j c y v b d) hWitness) hy
theorem ad_mulVec_mem_consistentBlockSum (e : ∀ i ∈ S, ∀ j ∈ S', i + j ∈ S'') (hy : y ∈ consistentBlockSum H h S) (hWitness : v ∈ consistentBlockSum H h S') : ad H.L K y *ᵥ v ∈ consistentBlockSum H h S'' :=
  bilinear_mem_of_mem_consistentBlockSum (mulVecBilin K K ∘ₗ adLinear H.L K) (fun i a j b y v c d => mem_consistentBlockSum_of_eigenvector (e i a j b) (by
    have := congrArg (· *ᵥ v) (ad_bracket_eq_commutator (L := H.L) h y)
    simp only [c, ad_smul, smul_mulVec, sub_mulVec, ← mulVec_mulVec, d, mulVec_smul] at this
    show ad H.L K h *ᵥ ad H.L K y *ᵥ v = _ • ad H.L K y *ᵥ v
    rw [Int.cast_add, add_smul, this, sub_add_cancel])) hy hWitness
variable [CharZero K]
theorem killing_eq_zero_of_sum_ne_zero (e : ∀ i ∈ S, ∀ j ∈ S', i + j ≠ 0) (hy : y ∈ consistentBlockSum H h S) (hWitness : v ∈ consistentBlockSum H h S') : y ⬝ᵥ killingMatrix2 H.L K *ᵥ v = 0 :=
  (toLinearMap₂'_apply' _ y v).symm.trans (bilinear_mem_of_mem_consistentBlockSum (toLinearMap₂' K (killingMatrix2 H.L K)) (W := ⊥) (fun i a j b y v c d => by
    have := killing_ad_mulVec_left (L := H.L) h y v
    rw [c, d, mulVec_smul, smul_dotProduct, dotProduct_smul, eq_neg_iff_add_eq_zero, ← add_smul, ← Int.cast_add] at this
    exact (toLinearMap₂'_apply' _ y v).trans ((smul_eq_zero.1 this).resolve_left (Int.cast_ne_zero.2 (e i a j b)))) hy hWitness)
theorem exists_bounded_eigenvalue_range : ∃ N : ℕ, ∀ S, consistentBlockSum H h S ≤ consistentBlockSum H h (S ∩ Set.Ioo (-N) N) := by
  obtain ⟨N, hN⟩ := (((Module.End.finite_hasEigenvalue (toLin' (ad H.L K h))).preimage (Int.cast_injective (α := K)).injOn).image Int.natAbs).bddAbove
  refine ⟨N + 1, fun S => consistentBlockSum_le fun j a v b => (em (v = 0)).elim (fun e => e ▸ zero_mem _) fun e => ?_⟩
  have := hN ⟨j, Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 b, e⟩, rfl⟩
  exact mem_consistentBlockSum_of_eigenvector ⟨a, by push_cast; omega, by push_cast; omega⟩ b
theorem IsGoodRing.empty2 (γ : IsGoodRing H K) (t : ∀ v, v ∈ consistentBlockSum H h Set.univ) :
    ∃ k ∈ G H ⊤ (⊤ : Subring K), ∃ ν, ad H.L K (k *ᵥ h) = diagonal fun i => ((H.wt i ⬝ᵥ ν : ℤ) : K) := by
  obtain ⟨N, hN⟩ := exists_bounded_eigenvalue_range (H := H) (h := h)
  have lo : ∀ v, v ∈ consistentBlockSum H h (Set.Ici (-N)) := fun v => consistentBlockSum_mono (fun _ a => a.2.1.le) (hN _ (t v))
  have hi : ∀ j : ℤ, N ≤ j → ∀ v ∈ consistentBlockSum H h (Set.Ici j), v = 0 := fun j a v b =>
    consistentBlockSum_le (W := ⊥) (fun _ c _ _ => (c.2.2.not_ge (a.trans c.1)).elim) (hN _ b)
  have up : ∀ {z j v}, z ∈ consistentBlockSum H h (Set.Ici 1) → v ∈ consistentBlockSum H h (Set.Ici j) → ad H.L K z *ᵥ v ∈ consistentBlockSum H h (Set.Ici (j + 1)) :=
    ad_mulVec_mem_consistentBlockSum fun i a e b => by rw [Set.mem_Ici] at *; omega
  have hAdNilpotent : ∀ z ∈ consistentBlockSum H h (Set.Ici 1), IsNilpotent (ad H.L K z) := fun z a => ⟨N + N, Matrix.ext_of_mulVec_single fun b => by
    have : ∀ m : ℕ, ad H.L K z ^ m *ᵥ Pi.single b 1 ∈ consistentBlockSum H h (Set.Ici (-N + m)) := fun m => by
      induction m with
      | zero => simpa using lo _
      | succ m ih => rw [pow_succ', ← mulVec_mulVec, Nat.cast_succ, ← add_assoc]; exact up a ih
    rw [zero_mulVec]; exact hi _ (by push_cast; omega) _ (this _)⟩
  have sp : ∀ (j : ℤ) v, ∃ p ∈ consistentBlockSum H h (Set.Ici j), ∃ q ∈ consistentBlockSum H h (Set.Iio j), p + q = v := fun j v => Submodule.mem_sup.1
    (consistentBlockSum_le (fun i _ v b => (le_or_gt j i).elim (fun c => Submodule.mem_sup_left (mem_consistentBlockSum_of_eigenvector (S := Set.Ici j) c b))
      fun c => Submodule.mem_sup_right (mem_consistentBlockSum_of_eigenvector (S := Set.Iio j) c b)) (t v))
  have st : ∀ (j : ℤ), ∀ v ∈ consistentBlockSum H h (Set.Ici j), ad H.L K h *ᵥ v - (j : K) • v ∈ consistentBlockSum H h (Set.Ici (j + 1)) := fun j v a => by
    have := consistentBlockSum_le (W := (consistentBlockSum H h (Set.Ici (j + 1))).comap (ad H.L K h - (j : K) • 1).mulVecLin) (fun i b v c => by
      rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, c, ← sub_smul]
      exact (eq_or_lt_of_le (Set.mem_Ici.1 b)).elim (fun e => by simp [e]) fun e =>
        Submodule.smul_mem _ _ (mem_consistentBlockSum_of_eigenvector (Set.mem_Ici.2 (Int.add_one_le_of_lt e)) c)) a
    rwa [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec] at this
  obtain ⟨h0, d, hd, c0, d1, -⟩ := γ.reg2
  have r := SecondAuxIndex.ones_coweight_regular (Λ := ⊤) γ.standard_statement
  obtain ⟨y, hYMem, y2⟩ := γ.exists_lift_in_orthogonal r hAdNilpotent (P := consistentBlockSum H h (Set.Ici 0)) (fun v a => by
    obtain ⟨p, p1, q, hQMem, rfl⟩ := sp 0 v
    rwa [mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.killingMatrix2) (a₁ := q) (a₂ := 0) (funext fun b => by
      obtain ⟨s, s1, z, hOneLeZ2, e⟩ := sp 1 (Pi.single b 1)
      have := a s s1
      rw [mulVec_add, dotProduct_add, killing_eq_zero_of_sum_ne_zero (fun i c j f => by have : 1 ≤ i := c; have : 0 ≤ j := f; omega) s1 p1, zero_add] at this
      rw [mulVec_zero, ← single_one_dotProduct b (_ *ᵥ _), ← e, add_dotProduct, this,
        killing_eq_zero_of_sum_ne_zero (fun i c j f => by have : i < 1 := c; have : j < 0 := f; omega) hOneLeZ2 hQMem, zero_add, Pi.zero_apply]), add_zero]) c0
  obtain ⟨u, u1, hConjugateSpec⟩ := γ.exists_integral_conjugate (Λ := ⊤) (ν := 1) hd c0 (fun a f => d1 a (ne_zero_of_mem_level f)) fun a f => hYMem a fun b => f ⟨trivial, b⟩
  obtain ⟨u', -, hInverseRelation, u4⟩ := γ.exists_inv_mem u1
  have m := (γ.mem_upper_iff.1 u1).1
  have hKernelImageMem : ∀ v, ad H.L K y *ᵥ v = 0 → u *ᵥ v ∈ supportedOn2 H K {0} := fun v a b c => (d1 b c).mul_right_eq_zero.1 (by
    rw [← mulVec_diagonal, ← hd, ← hConjugateSpec, ← m.monoElt, a, mulVec_zero, Pi.zero_apply])
  have s1 : ∀ v ∈ consistentBlockSum H h (Set.Ici 1), (ad H.L K y).mulVecLin v ∈ consistentBlockSum H h (Set.Ici 1) := fun v =>
    ad_mulVec_mem_consistentBlockSum (fun i a e b => by rw [Set.mem_Ici] at *; omega) y2
  obtain ⟨⟨z, hOneLeZ2⟩, hPreimageEq⟩ := LinearMap.injective_iff_surjective.1 ((injective_iff_map_eq_zero ((ad H.L K y).mulVecLin.restrict s1)).2
    fun v a => Subtype.ext (by
      rw [← one_mulVec v.1, ← u4, ← mulVec_mulVec, γ.eq_zero_of_weight_zero_nilpotent (hKernelImageMem v.1 (congrArg Subtype.val a)) (isNilpotent_ad_mulVec m hInverseRelation (hAdNilpotent _ v.2)), mulVec_zero]; rfl))
    ⟨ad H.L K y *ᵥ h, by rw [ad_mul_vec_antisymm]; simpa using st 0 y y2⟩
  have c1 := hKernelImageMem (h - z) (by rw [mulVec_sub, sub_eq_zero]; exact (congrArg Subtype.val hPreimageEq).symm)
  obtain ⟨s, hs⟩ := γ.standard_statement.ad_weight_zero_eq_diagonal c1
  have q : ∀ (i : ℕ) (j : ℤ), N ≤ j + i → ∀ v ∈ consistentBlockSum H h (Set.Ici j), ∀ a, (u *ᵥ v) a ≠ 0 → ∃ e : ℤ, j ≤ e ∧ (fun k => (H.wt a k : K)) ⬝ᵥ s = e := fun i => by
    induction i with
    | zero => exact fun j a v b c e => (e (by simp [hi j (by simpa using a) v b])).elim
    | succ i ih =>
      refine fun j a v b c e => (em _).elim (fun f => ⟨j, le_rfl, f⟩) fun f =>
        (ih (j + 1) (by push_cast at a; omega) _ (sub_mem (st j v b) (up hOneLeZ2 b)) c ?_).imp fun _ p => ⟨by omega, p.2⟩
      rw [sub_right_comm, ← sub_mulVec, ← ad_sub, mulVec_sub, m.monoElt, hs, degree4, mulVec_smul, Pi.sub_apply, mulVec_diagonal, Pi.smul_apply,
        smul_eq_mul, ← sub_mul]
      exact mul_ne_zero (sub_ne_zero.2 f) e
  choose b hb using γ.standard_statement.base.1
  choose ν _ hν using fun k => q (N + N) (-N) (by push_cast; omega) _ (lo (u' *ᵥ Pi.single (b k) 1)) (b k) (by simp [mulVec_mulVec, hInverseRelation, -mulVec_single])
  have e : ∀ a, (fun k => (H.wt a k : K)) ⬝ᵥ s = (H.wt a ⬝ᵥ ν : ℤ) := fun a => by simp [dotProduct, ← hν, hb, Pi.single_apply]
  simp only [degree4, e] at hs q
  obtain ⟨w, hWMem, hWConjugate⟩ := γ.exists_integral_conjugate (Λ := ⊤) (ν := ν) (y := u *ᵥ h) hs c1 (fun a f => (Int.cast_ne_zero.2 f.2.ne').isUnit) fun a f => by
    rw [← mulVec_sub, sub_sub_cancel]
    exact by_contra fun p => let ⟨_, p1, p2⟩ := q N 1 (by omega) z hOneLeZ2 a p; f ⟨trivial, p1.trans_eq (Int.cast_injective p2).symm⟩
  exact ⟨_, mul_mem (upper_le_G hWMem) (upper_le_G u1), ν, by rw [← mulVec_mulVec, hWConjugate, hs]⟩
theorem integral_semisimple_conjugacy : IntegralSemisimpleConjugacy := fun n l H σ => ⟨1, one_pos, fun _ K _ _ h t => by
  obtain ⟨c, -, -, hc⟩ := σ.exists_factorial_bound2
  have γ := hc c le_rfl K (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit
  rw [K_eq_G_top γ.two]
  exact γ.empty2 fun v => (iSup_le fun j v a => mem_consistentBlockSum_of_eigenvector (Set.mem_univ j) (Module.End.mem_eigenspace_iff.1 a) : _ ≤ consistentBlockSum H h _)
    (t.ge Submodule.mem_top)⟩

end PureShimura2.FiniteGrowthAlgebra
