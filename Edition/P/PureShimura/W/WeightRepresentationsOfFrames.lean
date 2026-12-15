/- Reading edition
Builds matrix representations indexed by bounded weight sets for frames with abelian
weights, shows representations agreeing on generators coincide, and realizes type A frames
on rational Lie lattices.
-/

import P.PureShimura.R.RepresentationFixedPartsAndTypeAFrames
import P.PureShimura.B.BlockReplicationAndWeightShifts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LT.M
open Matrix Complex PureShimura2.Lie PureShimura2.L PureShimura2.Top PureShimura2.Top.U
open scoped ComplexOrder
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n r : ℕ} {L : LieLattice2 n} {J : Vec2 n ℝ} {E : TriBits} {A : Matrix (Fin r) (Fin r) ℤ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {s : Finset (Fin r → ℤ)} {ϖ : Fin r → ℤ}

theorem card_le_three_pow (d : A.det ≠ 0) (rowSchedule : ∀ m ∈ s, ∀ i, |(ϖ - m ᵥ* A) i| ≤ 1) : s.card ≤ 3 ^ r :=
  (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.Icc (-1 : ℤ) 1) (fun m => ϖ - m ᵥ* A)
    (fun m a => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (rowSchedule m a i)))) fun a _ b _ e =>
      sub_eq_zero.1 (eq_zero_of_vecMul_eq_zero d (by rw [sub_vecMul, sub_right_injective e, sub_self]))).trans_eq (by simp)
theorem multiplicative_coords_iff (a : ∀ m, m ∈ s ↔ IsInvariantFamily A ϖ m) (rowSchedule : ∀ m ∈ s, ∀ i, |(ϖ - m ᵥ* A) i| ≤ 1) (o : 0 ∈ s) {c : Fin r → ℂ} (c0 : ∀ i, c i ≠ 0)
    (y : s → ℂ) : (y ⟨0, o⟩ = 1 ∧ ∀ (m m' : s) i, m'.1 = m.1 + Pi.single i 1 → y m' * c i = y m) ↔
      y = fun m => ∏ i, (c i)⁻¹ ^ m.1 i := by
  have k : ∀ (m : Fin r → ℤ) j, (∏ i, (c i)⁻¹ ^ (m + Pi.single j 1 : Fin r → ℤ) i) * c j = ∏ i, (c i)⁻¹ ^ m i := fun m j => by
    simp only [Pi.add_apply, zpow_add₀ (inv_ne_zero (c0 _)), Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single (f := fun i => (c i)⁻¹ ^ (Pi.single j 1 : Fin r → ℤ) i) j
      (fun i _ d => by rw [Pi.single_eq_of_ne d, zpow_zero]) (by simp), Pi.single_eq_same, zpow_one, inv_mul_cancel_right₀ (c0 j)]
  refine ⟨fun ⟨u, v⟩ => funext fun ⟨m, b⟩ => ?_, by rintro rfl; exact ⟨by simp, fun m m' i e => by simp only [e, k]⟩⟩
  have w := (a m).1 b
  induction w with
  | z => exact u.trans (by simp)
  | s m i w ih =>
    have q := (a m).2 w
    have t := abs_le.1 (rowSchedule m q i)
    generalize (ϖ - m ᵥ* A) i = x at b t
    obtain rfl | rfl | rfl : x = 1 ∨ x = 0 ∨ x = -1 := by omega
    · exact mul_right_cancel₀ (c0 i) ((v ⟨m, q⟩ ⟨_, b⟩ i rfl).trans ((ih q).trans (k m i).symm))
    · simpa only [Pi.single_zero, add_zero] using ih q
    · have e : m = m + Pi.single i (-1) + Pi.single i 1 := by rw [Pi.single_neg, neg_add_cancel_right]
      exact (v ⟨_, b⟩ ⟨m, q⟩ i e).symm.trans ((congrArg (· * c i) ((ih q).trans
        (congrArg (fun m : Fin r → ℤ => ∏ i, (c i)⁻¹ ^ m i) e))).trans (k _ i))
theorem exists_weight_representation (P : RationalSlTwoFrame L J E A ⊤) (hIndexJ : J ∈ periodPoints2 L) (cm : IsSpecialPoint E) (exists_fourth_roots : Ab A (Set.range P.μ)) :
    ∃ (s : Finset (Fin r → ℤ)) (o : 0 ∈ s), s.card ≤ 3 ^ r ∧ ∃ Q : DegreeCompatible L J E s,
      (∀ i, Q.ρ (P.e i) = IsRelated s i ∧ Q.ρ (P.f i) = (IsRelated s i)ᵀ) ∧
      (∀ x, (∀ i, ad L ℂ x *ᵥ P.e i = 0 ∧ ad L ℂ x *ᵥ P.f i = 0) → Q.ρ x = 0) ∧ ∀ y : s → ℂ,
        (y ⟨0, o⟩ = 1 ∧ ∀ (m m' : s) i, m'.1 = m.1 + Pi.single i 1 → y m' * -P.c i = y m) ↔ y = Q.h := by
  have : LieAlgebra.IsKilling ℂ (G L) := isKilling_of_period L ℂ hIndexJ
  obtain ⟨ϖ, ⟨hMem, w⟩, hSpec⟩ := exists_fourth_roots
  have d := det_ne_zero_of_cartan P.isActiveSlot.1
  have t := P.isActiveSlot.1.two
  obtain ⟨s, a, hSpec2, rowSchedule⟩ := exists_finite_invariant_family d w
  have r' := raising_satisfies_relations t P.isActiveSlot.1.neg hSpec2 rowSchedule
  have top := EndomorphismLevelData.top P hIndexJ cm
  obtain ⟨sf, progression2⟩ : _ ∧ IsTranslationBound (L := G L) A P.e P.f := EndomorphismLevelData.progression2 P cm (RingEquiv.refl ℂ)
  have ne := fun i => (P.mem i).1
  obtain ⟨ρ, lie, val, z⟩ := progression2.exists_matrix_rep d t ne r' raising_conjTranspose_eq_transpose top
  have o := (a 0).2 .z
  have ne' : ∀ i, IsRelated s i ≠ 0 := fun i => (P.isActiveSlot.1.con {i | IsRelated s i ≠ 0} ((Function.ne_iff.1 hMem).imp fun i b q => b (by
      simpa [q] using (congrFun₂ (raising_bracket_self_diagonal t hSpec2 rowSchedule i) ⟨0, o⟩ ⟨0, o⟩).symm)) fun i b j c q => b (by
      have := r'.he i j
      rw [q, zero_lie, zero_lie, ← Int.cast_smul_eq_zsmul ℂ] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (Int.cast_ne_zero.2 c))).ge trivial
  have hBasisEntriesMemE : ∀ i p q, IsRelated s i p q ∈ E := fun i p q => by rw [IsRelated, of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  refine ⟨s, o, card_le_three_pow d rowSchedule, ⟨ρ, _, lie, trace_eq_zero (L := G L) top lie val z, exists_rep_of_generator_data ρ lie (fun i => ⟨(P.mem i).2.1, fun p q =>
    Set.mem_of_eq_of_mem (congrFun₂ (val i).1 p q) (hBasisEntriesMemE i p q), fun p q =>
    Set.mem_of_eq_of_mem (congrFun₂ (val i).2 p q) (hBasisEntriesMemE i q p)⟩) z top, fun p => ⟨prod_mem fun i _ => zpow_mem
    (inv_mem (neg_mem (EndomorphismLevelData.hCompat7 P cm i))) _, ?_⟩, fiberPerm (starConj L) degree_closure_realization starConj_starConj (fun i => (P.mem i).2.2) top lie val z sf,
    fun x b => eq_zero_of_ad_eq_zero hIndexJ (ext_of_mulVec_single fun l => (EndomorphismLevelData.gen P (LinearMap.ker (ad L ℂ x).mulVecLin) (fun x u y v => ?_)
      (fun σ i => ?_) _).trans (zero_mulVec _).symm), fun σ => ?_⟩, val, z,
    multiplicative_coords_iff a rowSchedule o fun i => neg_ne_zero.2 (sf i).1⟩
  · simp only [star_prod, star_zpow₀, star_inv₀, star_neg, show ∀ i, star (P.c i) = P.c i from fun i => (sf i).2.1]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [monoElt, base_scale_input, u, v, ad_zero, zero_mulVec, mulVec_zero, add_zero]
  · have : σ ∘ (ad L ℂ (σ.symm ∘ x) *ᵥ P.e i) = σ ∘ (0 : Vec2 n ℂ) := congrArg (fun w : Vec2 n ℂ => σ ∘ w)
      (nsmul_eq_zero_of_mem_kernel (L := G L) top lie val progression2 r' d t ne ne' (b σ.symm) i).1
    rwa [comp_ad_mulVec, comp_symm_comp, comp_zero2] at this
  obtain ⟨q, hq⟩ := exists_rat_diagonal_rep (L := G L) (x := σ.symm ∘ permutationTags J) lie val z progression2 d (raising_bracket_self_diagonal t hSpec2 rowSchedule) (γ := σ.symm I) (μ := P.μ σ) fun i =>
    ⟨(symm_eigenvector_of_eigenvector (P.third_joint_of_generation_and_bounds σ i)).trans (congrArg (· • P.e i) (by rw [map_mul, map_intCast])),
      (symm_eigenvector_of_eigenvector (EndomorphismLevelData.basisThreePointLimit P cm σ i)).trans (congrArg (· • P.f i) (by rw [map_neg, map_mul, map_intCast]))⟩
  obtain ⟨j, hj⟩ := exists_two_values_of_diff_le_one (ν := fun m : s => m.1 ⬝ᵥ P.μ σ) fun m m' =>
    (sub_dotProduct _ _ _).symm.trans_le (hSpec _ ⟨σ, rfl⟩ _ _ ((a _).1 m.2) ((a _).1 m'.2))
  refine ⟨2 * q - 2 * j - 1, (-1) ^ j, fun m => 2 * j + 1 - 2 * (m.1 ⬝ᵥ P.μ σ : ℤ), zpow_ne_zero _ (by norm_num), fun m => ?_, ?_⟩
  · have u : 0 < ∏ i, ((-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i) ^ m.1 i := Finset.prod_pos fun i _ => zpow_pos (EndomorphismLevelData.signMatrix P hIndexJ cm σ i) _
    have v : σ (∏ i, (-P.c i)⁻¹ ^ m.1 i) = (∏ i, (-(σ (P.c i)).re)⁻¹ ^ m.1 i : ℝ) := by
      push_cast
      simp only [map_prod, map_zpow₀, map_inv₀, map_neg, conj_eq_iff_re.1 ((EndomorphismLevelData.progression2 P cm σ).1 _).2.1]
    simp only [mul_zpow, Finset.prod_mul_distrib, ← _root_.zpow_mul, prod_neg_one_pow_eq_pow_sum, mul_comm (P.μ σ _)] at u
    rw [v, ofReal_re]
    rcases hj m with g | g <;> rw [show ∑ i, _ = _ from g] at u <;> simp only [g]
    · exact ⟨.inl (by ring), u.trans_eq (by ring)⟩
    · exact ⟨.inr (by push_cast; ring), u.trans_eq (by rw [zpow_add_one₀ (by norm_num)]; push_cast; ring)⟩
  · refine (congrArg (fun M : Matrix s s ℂ => (2 : ℂ) • M.map σ) hq).trans ?_
    refine (congrArg _ (diagonal_map (map_zero σ))).trans ((diagonal_smul _ _).symm.trans (congrArg diagonal (funext fun m => ?_)))
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_sub, map_ratCast, map_intCast, RingEquiv.apply_symm_apply]
    push_cast; ring
theorem eq_of_agree_on_generators (P : RationalSlTwoFrame L J E A ⊤) (hIndexJ : J ∈ periodPoints2 L) (cm : IsSpecialPoint E) {ρ ρ' : Vec2 n ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (l : ∀ x y, ρ (ad L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x) (l' : ∀ x y, ρ' (ad L ℂ x *ᵥ y) = ρ' x * ρ' y - ρ' y * ρ' x)
    (v : ∀ i, ρ (P.e i) = ρ' (P.e i) ∧ ρ (P.f i) = ρ' (P.f i))
    (z : ∀ x, (∀ i, ad L ℂ x *ᵥ P.e i = 0 ∧ ad L ℂ x *ᵥ P.f i = 0) → ρ x = ρ' x) (x) : ρ x = ρ' x :=
  have k : ∀ y x, ρ y = ρ' y → ρ x = ρ' x → ρ (ad L ℂ y *ᵥ x) = ρ' (ad L ℂ y *ᵥ x) := fun y x a b => by rw [l, l', a, b]
  all (L := G L) (EndomorphismLevelData.top P hIndexJ cm) (LinearMap.eqLocus ρ ρ') z v (fun i x a => ⟨k _ x (v i).1 a, k _ x (v i).2 a⟩) x
theorem DegreeCompatible.blockDiagonal_rep (R : DegreeCompatible L J E ι) {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Nonempty κ]
    (o : τ ≃ ι × κ) : ∃ Q : DegreeCompatible L J E τ, (Q.h = fun j => R.h (o j).1) ∧
      ∀ x, Q.ρ x = (blockDiagonal fun _ => R.ρ x).submatrix o o := by
  obtain ⟨Φ, u, a, b, c⟩ := BlockDiagonalEmbedding (E := E) o
  refine ⟨⟨Φ.toLinearMap ∘ₗ R.ρ, fun j => R.h (o j).1, fun x y => (congrArg Φ (R.lie x y)).trans (by
    rw [map_sub, map_mul, map_mul]; rfl), fun x => (c _).1 (R.tr x), fun k => (c _).2.2.2 (R.partitionEntropy k), fun p => R.hm _, fun x => ?_,
    fun x z => R.inj x fun σ => a _ (z σ), fun σ => ?_⟩, rfl, fun x => u _⟩
  · have := congrArg Φ (R.fiberPerm x)
    rwa [map_add, map_mul, map_mul, map_zero, b, (c _).2.1] at this
  · obtain ⟨a, η, ε, u, v, w⟩ := R.third_joint_of_generation_and_bounds σ
    have := congrArg Φ w
    rw [map_smul, b, (c _).2.2.1] at this
    exact ⟨a, η, fun j => ε (o j).1, u, fun j => v _, this⟩
theorem lie_lattice_of_rational_basis {V : Type} [AddCommGroup V] [Module ℚ V] (B : V →ₗ[ℚ] V →ₗ[ℚ] V) (a : ∀ x y, B x y = -B y x)
    (j : ∀ x y z, B x (B y z) - B y (B x z) = B (B x y) z) (b₀ : Module.Basis (Fin n) ℚ V) {d : ℚ} (d0 : d ≠ 0)
    (c : Fin n × Fin n × Fin n → ℤ) (hc : ∀ p, (c p : ℚ) = d * b₀.repr (B (b₀ p.1) (b₀ p.2.2)) p.2.1) :
    ∃ (L : LieLattice2 n) (e : V ≃ₗ[ℚ] Vec2 n ℚ), (∀ x y, e (B x y) = ad L ℚ (e x) *ᵥ e y) ∧ (∀ i k j, L.c i k j = c (i, k, j)) ∧
      ∀ k, e.symm (Pi.single k 1) = d • b₀ k := by
  let b := b₀.isUnitSMul fun _ => d0.isUnit
  have hb : ∀ i, b i = (d : ℚ) • b₀ i := fun i => b₀.isUnitSMul_apply _ i
  let Φ : V →ₗ[ℚ] SquareMatrix n ℚ := (LinearMap.toMatrix b b).toLinearMap ∘ₗ B
  have hMulVecEquiv : ∀ x y, Φ x *ᵥ b.equivFun y = b.equivFun (B x y) := fun x y => LinearMap.toMatrix_mulVec_repr b b (B x) y
  have e : ∀ i j, B (b i) (b j) = ∑ k, (c (i, k, j) : ℚ) • b k := fun i j => by
    have : ∀ k, (c (i, k, j) : ℚ) = d * b₀.repr (B (b₀ i) (b₀ j)) k := fun k => hc (i, k, j)
    simp only [hb, this, map_smul, LinearMap.smul_apply]
    conv_lhs => rw [← b₀.sum_repr (B (b₀ i) (b₀ j))]
    simp only [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun k _ => by congr 1; ring
  have r : ∀ i j k, (c (i, k, j) : ℚ) = b.repr (B (b i) (b j)) k := fun i j k => by rw [e, b.repr_sum_self]
  have p : ∀ i, (of fun k j => c (i, k, j)).map (Int.cast : ℤ → ℚ) = Φ (b i) := fun i => Matrix.ext fun k j =>
    (r i j k).trans (LinearMap.toMatrix_apply b b (B (b i)) k j).symm
  refine ⟨⟨fun i => of fun k j => c (i, k, j), fun i j k => Int.cast_injective (α := ℚ) ?_, fun i i' => ?_⟩, b.equivFun,
    fun x y => ?_, fun _ _ _ => rfl, fun k => by rw [← hb]; simp [Pi.single_apply]⟩
  · simp only [of_apply, Int.cast_neg, r]
    rw [a]; simp
  · refine Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective ?_
    let F := (Int.castRingHom ℚ).mapMatrix (m := Fin n)
    have p' : ∀ i, F (of fun k j => c (i, k, j)) = Φ (b i) := p
    change F _ = F _
    simp only [map_sub, map_mul, map_sum, map_zsmul, p', of_apply, ← Int.cast_smul_eq_zsmul ℚ]
    simp only [← map_smul]
    rw [← map_sum, ← e]
    refine ext_of_mulVec_single fun l => ?_
    obtain ⟨z, hz⟩ := b.equivFun.surjective (Pi.single l 1)
    rw [← hz, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hMulVecEquiv, hMulVecEquiv, hMulVecEquiv, hMulVecEquiv, hMulVecEquiv, ← map_sub, j]
  · rw [← hMulVecEquiv, ad]
    simp only [p, ← map_smul]
    rw [← map_sum, b.sum_equivFun]
open PureShimura2.LT.M.DegreeCompatible
theorem DegreeCompatible.realize_typeA_frame {D : Datum2} (R : DegreeCompatible D.L D.y₀ E (Fin (r + 1))) (cm : IsSpecialPoint E) (hRankPos2 : 0 < r) (z : D.y₀ ≠ 0) (e : M.unitaryLieAlgebra E R.h ≃ₗ[ℚ] Vec2 n ℚ)
    (he : ∀ x y, e ⁅x, y⁆ = ad L ℚ (e x) *ᵥ e y) : ∃ (α : Matrix (Fin n) (Fin D.n) ℚ) (pt : realMatrix α *ᵥ D.y₀ ∈ periodPoints2 L),
      HasCompatibleGaloisLift D ⟨n, L, _, pt⟩ α 0 ∧ ∃ P : RationalSlTwoFrame L (realMatrix α *ᵥ D.y₀) E (CartanMatrix.A r) ⊤, (P.IsGaloisCompatible2 ∧ ∃ σ, P.μ σ ≠ 0) ∧
        ∃ R' : DegreeCompatible L (realMatrix α *ᵥ D.y₀) E (Fin (r + 1)), R'.h = R.h ∧ R'.ρ = basisLinearCombination e ∧ (∀ x, R'.ρ (hqMem3 ℂ α *ᵥ x) = R.ρ x) ∧
          ∀ i, R'.ρ (P.e i) = single i.castSucc i.succ 1 ∧ P.e i ∈ R'.On2 := by
  have := cm.1
  obtain ⟨K⟩ := closureToolkit_nonempty E
  have v1 : ∀ {n} (k : Fin n), padicVal ℂ (Pi.single k 1) = Pi.single k 1 := fun k => funext fun j => by
    simp [padicVal, Pi.single_apply, apply_ite]
  let g : Vec2 D.n ℚ →ₗ[ℚ] M.unitaryLieAlgebra E R.h := (R.ρ.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℂ).compLeft _).codRestrict
    (M.unitaryLieAlgebra E R.h).toSubmodule fun x => show R.ρ (padicVal ℂ x) ∈ M.unitaryLieAlgebra E R.h from ⟨fun p q => by
      rw [eq_sum_single, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem E _) (R.partitionEntropy k p q), R.tr _,
      (congrArg (fun w => _ + _ * R.ρ w) (funext fun k => (star_ratCast (x k)).symm)).trans (R.fiberPerm (padicVal ℂ x))⟩
  have g1 : ∀ x, (g x).1 = R.ρ (padicVal ℂ x) := fun _ => rfl
  obtain ⟨α, a⟩ : ∃ α : Matrix (Fin n) (Fin D.n) ℚ, ∀ x, α *ᵥ x = e (g x) :=
    ⟨LinearMap.toMatrix' (e.toLinearMap ∘ₗ g), LinearMap.toMatrix'_mulVec _⟩
  have hEquiv : IsAdjointIntertwiner D.L L α := fun x => ext_iff_mulVec.2 fun y => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, a, a, a, ← he]
    refine congrArg e (Subtype.ext ?_)
    rw [LieSubalgebra.coe_bracket, g1, g1, g1, ← ratCastMatrix_mulVec, ← ad_ratCast_eq_ratCastMatrix_ad, R.lie, Ring.lie_def]
  have k : ∀ x, basisLinearCombination e (hqMem3 ℂ α *ᵥ x) = R.ρ x := fun x => by
    rw [eq_sum_single R.ρ]
    refine (eq_sum_single (basisLinearCombination e ∘ₗ (hqMem3 ℂ α).mulVecLin) x).trans (Finset.sum_congr rfl fun k _ => congrArg _ ?_)
    rw [← v1, LinearMap.comp_apply, mulVecLin_apply, ratCastMatrix_mulVec, a]
    exact (coordMap_ratCast e _).trans (congrArg _ (e.symm_apply_apply _))
  have j : permutationTags (realMatrix α *ᵥ D.y₀) = hqMem3 ℂ α *ᵥ permutationTags D.y₀ := (complexify_mulVec2 _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => ofReal_ratCast _))
  let R' : DegreeCompatible L (realMatrix α *ᵥ D.y₀) E (Fin (r + 1)) := ⟨basisLinearCombination e, R.h, sum_ad_smul_eq_commutator _ fun i j => by
      have := coordMap_ratCast e (e ⁅e.symm (Pi.single i 1), e.symm (Pi.single j 1)⁆)
      rw [e.symm_apply_apply, he, e.apply_symm_apply, e.apply_symm_apply] at this
      exact this.symm.trans ((Fintype.linearCombination_apply _ _ _).trans (Finset.sum_congr rfl fun k _ => by
        rw [Function.comp, ad_single_single, Rat.cast_intCast])),
    fun x => (coordMap_trace_and_adjoint e x).1, fun l p q => by
      rw [basisLinearCombination, Fintype.linearCombination_apply_single, one_smul]; exact (e.symm _).2.1 p q, R.hm, fun x => (coordMap_trace_and_adjoint e x).2,
    eq_zero_of_galois_coordMap_vanish e K, fun σ => by rw [j, signMatrix, k]; exact R.third_joint_of_generation_and_bounds σ⟩
  have s := fun M => exists_galois_coordinates e K cm.2.1 (fun a m => (cm.2.2 starRingAut a m).1) R.hm R.projective_height_properties (M := M)
  have hSingleExists : ∀ p q, p ≠ q → ∃ x : Vec2 n ℂ, (∀ k, x k ∈ E) ∧ R'.ρ x = single p q 1 ∧ x ∈ R'.On2 := fun p q d =>
    (s _ (fun a b => by rw [single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (trace_single_eq_of_ne _ _ _ d)).imp
      fun x h => ⟨h.1, h.2.1, h.2.2.1⟩
  have pt := R'.point2 cm fun x u => funext fun l => ofReal_eq_zero.1 (congrFun (R'.inj (permutationTags x) fun σ => eq_zero_of_commutes_single (R'.tr _) fun p q d => by
    obtain ⟨w, -, b, -⟩ := hSingleExists p q d
    rw [← b, ← R'.lie, ← comp_symm_comp σ w, ← comp_ad_mulVec, ad_complexify, u, Matrix.map_zero _ ofReal_zero, zero_mulVec, comp_zero2, map_zero]) l)
  obtain ⟨P, hP⟩ := R'.fix_advice cm hRankPos2 hSingleExists fun W w x => by
    rw [pi_eq_sum_univ' x]
    refine sum_mem fun l _ => W.smul_mem _ ((W.smul_mem_iff (two_ne_zero' ℂ)).1 ?_)
    obtain ⟨y, -, -, b, c⟩ := s _ (e.symm (Pi.single l 1)).2.1 (e.symm (Pi.single l 1)).2.2.1
    have := c (e.symm _).2
    rw [Subtype.coe_eta, e.apply_symm_apply] at this
    exact (congrArg (· ∈ W) (this.trans (congrArg _ (v1 l)))).mp (sum_mem fun t _ => w _ _ b)
  have i : Function.Injective α.mulVec := (injective_iff_map_eq_zero α.mulVecLin).2 fun x u =>
    R.eq_zero_of_rep_rat_cast ((g1 x).symm.trans (congrArg _ (e.map_eq_zero_iff.1 ((a x).symm.trans u))))
  refine ⟨α, pt, compatibleLift_of_injective cayley_param_bijection hEquiv i (mem_connectedComponentIn D.mem) pt (mem_connectedComponentIn pt), P,
    ⟨hP.1, exists_weight_coord_ne_zero P pt fun u => z (funext fun l => ofReal_eq_zero.1 (congrFun (R.inj (permutationTags D.y₀) fun σ => ?_) l))⟩, R', rfl, rfl, k, hP.2⟩
  rw [← k, ← signMatrix, ← j, u, show permutationTags (0 : Vec2 n ℝ) = 0 from funext fun _ => ofReal_zero, comp_zero2, map_zero]

end PureShimura2.LT.M
