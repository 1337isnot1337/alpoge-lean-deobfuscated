/- Reading edition
Proves eigenvector spanning and matrix equality lemmas for integrally split adjoints,
weight triangularity of commuting or parabolic elements, and for non-semisimple elements
produces infinitely many pairwise distinct σ-fixed cosets.
-/

import P.PureShimura.W.WeightTriangularityAndFrobeniusCosets
import P.PureShimura.J.JordanAndSl2TripleDecompositions
import P.PureShimura.U.UnipotentOrbitCardinalityBound
import P.PureShimura.T.TorusConjugationIntegralSubmonoid
import P.PureShimura.E.EigenspaceSumsAndKillingOrthogonality
import P.PureShimura.I.IwasawaDecompositionOverValuationRings

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Polynomial FiniteGrowthAlgebra
open PadicFrobeniusLift (InDoubleCoset)
section
variable {n : ℕ} {Lt : LieLattice2 n} {F : Type} [Field F] [CharZero F]
theorem mem_of_eigenvectors_mem {h : Vec2 n F} (z : ∃ t : Finset ℤ, aeval (ad Lt F h) (∏ i ∈ t, (X - C i : ℤ[X])) = 0) (N : Submodule F (Vec2 n F))
    (k : ∀ (i : ℤ) x, ad Lt F h *ᵥ x = (i : F) • x → x ∈ N) (x : Vec2 n F) : x ∈ N := by
  obtain ⟨t, z⟩ := z
  refine UnipotentWeightBounds.span_bounded_elements_eq_top (L := Lt) (s := t) (O := {h}) (fun a m => ?_) (fun a m b m' => ?_) N
    (fun χ x w => k _ x (w h (Finset.mem_singleton_self h))) x
  · rw [Finset.mem_singleton.1 m, UnipotentWeightBounds.PortIndex, ← z, ← aeval_map_algebraMap F _ (∏ i ∈ t, (X - C i : ℤ[X])), Lagrange.nodal_eq,
      Polynomial.map_prod]
    simp
  · rw [Finset.mem_singleton.1 m, Finset.mem_singleton.1 m', L.ad_mulVec_self]
    simp
theorem matrix_eq_of_eq_on_eigenvectors {h : Vec2 n F} (z : ∃ t : Finset ℤ, aeval (ad Lt F h) (∏ i ∈ t, (X - C i : ℤ[X])) = 0) {A B : SquareMatrix n F}
    (k : ∀ (i : ℤ) x, ad Lt F h *ᵥ x = (i : F) • x → A *ᵥ x = B *ᵥ x) : A = B :=
  mulVec_injective (funext (mem_of_eigenvectors_mem z (LinearMap.eqLocus A.mulVecLin B.mulVecLin) k))
theorem mulVec_eq_self_of_commute_ad (u : (killingMatrix2 Lt ℚ).det ≠ 0) {y : SquareMatrix n F} (a : Lie.isAutomorphismMatrix Lt y) {z : Vec2 n F} (c : Commute y (ad Lt F z)) : y *ᵥ z = z :=
  sub_eq_zero.1 (evalSup.eq_zero_of_ad_eq_zero2 (det_killingMatrix_ne_zero_of_rat u) (by rw [L.ad_sub, a.1.mul_right_cancel ((a.2 z).symm.trans c.eq), sub_self]))
theorem commuting_entry_zero_of_weight_lt {E y : SquareMatrix n F} (d : Fin n → ℤ) (h : (diagonal fun a => (d a : F)) * E - E * (diagonal fun a => (d a : F)) = (2 : F) • E)
    (A : ∀ x (k : ℤ), k < 0 → Commute x E → (diagonal fun a => (d a : F)) * x - x * (diagonal fun a => (d a : F)) = (k : F) • x → x = 0)
    (c : Commute y E) (a b) (lt : d a < d b) : y a b = 0 := by
  have h1 : ∀ a b, E a b = 0 ∨ d a = d b + 2 := fun a b => or_iff_not_imp_left.2 fun z => by
    have := congrFun (congrFun h a) b
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, mul_comm (E a b), ← sub_mul] at this
    exact_mod_cast eq_add_of_sub_eq' (mul_right_cancel₀ z this)
  have := A (.of fun i j => if d i - d j = d a - d b then y i j else 0) _ (sub_neg.2 lt) (Matrix.ext fun i j => by
    have e := congrFun (congrFun c.eq i) j
    simp only [Matrix.mul_apply, of_apply] at e ⊢
    by_cases f : d i - d j = d a - d b + 2
    · refine (Finset.sum_congr rfl fun l _ => ?_).trans (e.trans (Finset.sum_congr rfl fun l _ => ?_))
      · exact (h1 l j).elim (fun z => by simp [z]) fun z => by rw [if_pos (by omega)]
      · exact (h1 i l).elim (fun z => by simp [z]) fun z => by rw [if_pos (by omega)]
    · refine (Finset.sum_eq_zero fun l _ => ?_).trans (Finset.sum_eq_zero fun l _ => ?_).symm
      · exact (h1 l j).elim (fun z => by simp [z]) fun z => by rw [if_neg (by omega), zero_mul]
      · exact (h1 i l).elim (fun z => by simp [z]) fun z => by rw [if_neg (by omega), mul_zero]) (Matrix.ext fun i j => by
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, of_apply]
    split_ifs with f
    · rw [← f, Int.cast_sub, smul_eq_mul]
      ring
    · simp)
  simpa using congrFun (congrFun this a) b
theorem isUnit_natCast_of_inv_mem (A : Subring F) {m : ℕ} (h0 : m ≠ 0) (h : (m : F)⁻¹ ∈ A) : IsUnit (m : A) :=
  IsUnit.of_mul_eq_one ⟨_, h⟩ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 h0)))
omit [CharZero F] in
theorem automorphism_of_map_field {F' : Type} [Field F'] (f : F →+* F') {g : SquareMatrix n F} (h : Lie.isAutomorphismMatrix Lt (g.map f)) : Lie.isAutomorphismMatrix Lt g := by
  have e : ∀ x, (ad Lt F x).map f = ad Lt F' (f ∘ x) := fun x => Matrix.ext fun i j => by simp [ad, Matrix.sum_apply]
  refine ⟨(isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => ((isUnit_iff_isUnit_det _).1 h.1).ne_zero ?_),
    fun x => Matrix.map_injective f.injective ?_⟩
  · exact (f.map_det g).symm.trans (by rw [z, map_zero])
  · simp only [Matrix.map_mul, e, show f ∘ (g *ᵥ x) = g.map f *ᵥ f ∘ x from funext (RingHom.map_mulVec f g _)]
    exact h.2 _
omit [CharZero F] in
theorem tripleNormLimit.map {F' : Type} [Field F'] (f : F →+* F') {g : SquareMatrix n F} (h : tripleNormLimit g) : tripleNormLimit (g.map f) := by
  refine (Separable.map (f := f) h).of_dvd (minpoly.dvd _ _ ?_)
  rw [show g.map f = f.mapMatrix g from rfl, ← map_aeval_eq_aeval_map (RingHom.ext fun a => (diagonal_map (map_zero f)).symm),
    minpoly.aeval, map_zero]
variable {l : ℕ} {H : Transfer4.WeightedLieData n l} {Λ : FiniteGrowthAlgebra.AuxVar2 l} {μ ν ρ : Fin l → ℤ} {O : ValuationSubring F} {ϖ : Fˣ} {g : SquareMatrix n F}
omit [CharZero F] in
theorem diagonal_weight_triangular (d : Fin n → F) : isWeightTriangular H ν (diagonal d) := mem_cone_iff.2 (blockTriangular_diagonal d)
theorem weight_triangular_of_mem_parabolic (σ : Std H) {A : Subring F} (r : ∀ a, 0 < H.wt a ⬝ᵥ ρ → 0 ≤ H.wt a ⬝ᵥ ν) (h : g ∈ Upper H Λ A ρ) : isWeightTriangular H ν g :=
  fun i j a => ((exists_constant_bound σ F).U_le_heightSubmodule (C := ⟨⟨{v | 0 ≤ v ⬝ᵥ ν}, fun {x y} (a : 0 ≤ x ⬝ᵥ ν) (b : 0 ≤ y ⬝ᵥ ν) =>
    show 0 ≤ (x + y) ⬝ᵥ ν by rw [add_dotProduct]; exact add_nonneg a b⟩,
    (zero_dotProduct ν).ge⟩) (fun i _ b => r i b.2) h).2 i j fun b => a.not_ge (sub_nonneg.1 (LE.le.trans_eq b (sub_dotProduct _ _ ν)))
theorem exists_parabolic_fixed_vector (δ : SecondAuxIndex.AdmissibleRing H O.toSubring) (a : Lie.isAutomorphismMatrix H.L g) (exists_bezout_on_zero_locus : ¬ tripleNormLimit g) : ∃ k ∈ G H ⊤ O.toSubring, ∃ ν, ∃ z ≠ 0,
    (∀ y, Commute y g → isWeightTriangular H ν (k * y * k⁻¹)) ∧ (∀ i, (k *ᵥ z) i ≠ 0 → 0 < H.wt i ⬝ᵥ ν) ∧
    ∀ y, Lie.isAutomorphismMatrix H.L y → Commute y g → y *ᵥ z = z := by
  have σ := δ.standard_statement
  have u := (exists_constant_bound σ ℚ).killingMatrix2.ne_zero
  obtain ⟨s, z, h, hFirstCond, hSum8, -, -, -, -, hStep53, hZSpec, hHSpec⟩ := exists_jacobson_morozov_decomposition u a
  obtain ⟨_, -, nil⟩ := integral_semisimple_conjugacy _ _ H σ
  obtain ⟨k, k1_2, ν, k2⟩ := nil ⊤ F h (eq_top_iff.2 fun x _ => mem_of_eigenvectors_mem hFirstCond _ (fun i x b =>
    Submodule.mem_iSup_of_mem i (Module.End.mem_eigenspace_iff.2 b)) x)
  rw [K_eq_G_top two_ne_zero.isUnit] at k1_2
  obtain ⟨ρ, r1, r2, -⟩ := σ.refine ν
  obtain ⟨v, v1, t, t1, k₀, hLower8, e⟩ := δ.exists_decomp4 (fun a b _ => r1 a b) k1_2
  obtain ⟨-, one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := inv_mem_and_mul_inv σ k1_2
  have hm := ((exists_constant_bound σ F).mem_lieAut_of_mem_G k1_2).2
  have f : isWeightTriangular H ν (v * t) := (weight_triangular_of_mem_parabolic σ r2 v1).mul (let ⟨d, b⟩ := exists_diagonal_of_mem_T t1; b ▸ diagonal_weight_triangular d)
  have hUnitMul : IsUnit (v * t) := isUnit_of_mul_isUnit_left (e ▸ isUnit_of_mem_group σ k1_2)
  have e0 : k₀ = (v * t)⁻¹ * k := by rw [e, ← Matrix.mul_assoc, (mul_inv_and_inv_mul hUnitMul).2, Matrix.one_mul]
  have e1 : ad H.L F (k *ᵥ h) *ᵥ k *ᵥ z = (2 : F) • k *ᵥ z := by rw [← L.harm.monoElt hm, hSum8, mulVec_smul]
  have e2 : ∀ x, powAct alpha_add_three_le_two_pow_I_two one_le_I_two (ad H.L F (k *ᵥ x)) = ad H.L F x := fun x => by
    rw [show powAct alpha_add_three_le_two_pow_I_two one_le_I_two _ = k⁻¹ * _ * k from rfl, Matrix.mul_assoc, ← hm, ← Matrix.mul_assoc, alpha_add_three_le_two_pow_I_two, Matrix.one_mul]
  refine ⟨k₀, hLower8, ν, z, mt hStep53 exists_bezout_on_zero_locus, fun y c => ?_, fun i b => ?_, fun y b c => mulVec_eq_self_of_commute_ad u b (hZSpec y c)⟩
  · rw [show k₀⁻¹ = k⁻¹ * (v * t) from inv_eq_left_inv (by rw [Matrix.mul_assoc, ← e, alpha_add_three_le_two_pow_I_two]), e0, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ k, Matrix.mul_assoc _ _ k⁻¹]
    refine ((f.inv2 hUnitMul).mul (commuting_entry_zero_of_weight_lt (E := ad H.L F (k *ᵥ z)) _ (by rw [← k2, ← L.ad_bracket_eq_commutator, e1, L.ad_smul]) (fun x c c0 b d => ?_)
      (L.harm.ad_mulVec_eq_conj hm one_le_I_two z ▸ (hZSpec y c).map (powAct one_le_I_two alpha_add_three_le_two_pow_I_two)))).mul f
    have := hHSpec (powAct alpha_add_three_le_two_pow_I_two one_le_I_two x) c c0 (e2 z ▸ b.map _) (by
      rw [← e2 h, ← map_mul, ← map_mul, ← map_sub, k2, d, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, map_zsmul])
    rw [← Matrix.one_mul x, ← Matrix.mul_one (1 * x), ← one_le_I_two, Matrix.mul_assoc k, ← Matrix.mul_assoc _ k, Matrix.mul_assoc k,
      show k⁻¹ * x * k = 0 from this, Matrix.mul_zero, Matrix.zero_mul]
  · rw [e0, ← mulVec_mulVec, mulVec, dotProduct] at b
    obtain ⟨j, -, b⟩ := Finset.exists_ne_zero_of_sum_ne_zero b
    have := congrFun e1 j
    rw [k2, mulVec_diagonal] at this
    have h2 : H.wt j ⬝ᵥ ν = 2 := by exact_mod_cast mul_right_cancel₀ (right_ne_zero_of_mul b) this
    have := mt (f.inv2 hUnitMul i j) (left_ne_zero_of_mul b)
    omega
theorem conj_tensorPow_mem2 (δ : SecondAuxIndex.AdmissibleRing H O.toSubring) (h : ϖ.1 ∈ O.toSubring) (a : g ∈ G H Λ O.toSubring) (f : isWeightTriangular H ν g) :
    H.scale2 ν ϖ * g * H.scale2 (-ν) ϖ ∈ G H Λ O.toSubring := δ.int
  (mul_mem (mul_mem (T_le_G (SecondAuxIndex.torusElt_mem_torus2 _ _)) (G_mono2 le_rfl le_top a)) (T_le_G (SecondAuxIndex.torusElt_mem_torus2 _ _))) fun i j => by
    rw [Transfer4.WeightedLieData.scale2, Transfer4.WeightedLieData.scale2, mul_diagonal, diagonal_mul]
    by_cases b : H.wt i ⬝ᵥ ν < H.wt j ⬝ᵥ ν
    · rw [f i j b, mul_zero, zero_mul]
      exact zero_mem _
    · rw [mul_right_comm, ← Units.val_mul, ← _root_.zpow_add]
      exact mul_mem (SecondAuxIndex.uniformizer_zpow_mem h (by rw [dotProduct_neg]; omega)) (G_entries_mem δ.two a i j)
theorem mul_le_scaled_pow_add_comm {A : Subring F} [IsLocalRing A] (γ : IsGoodRing H A) (δ : SecondAuxIndex.AdmissibleRing H A) (h : ϖ.1 ∈ A)
    (hm : ∀ a ∈ IsLocalRing.maximalIdeal A, ϖ⁻¹.1 * a.1 ∈ A) (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1) (ν) (hg : InDoubleCoset H Λ A ϖ μ g) :
    ∃ μ', FiniteGrowthAlgebra.HasBoundedDuplicationModel H Λ μ μ' ∧ ∃ k ∈ G H Λ A, isWeightTriangular H ν k ∧ ∃ k' ∈ G H Λ A, g = k * H.scale2 μ' ϖ * k' := by
  obtain ⟨_, hK6, k', k2, rfl⟩ := hg
  obtain ⟨k, k1_2, rfl⟩ := SecondAuxIndex.group_le_map γ.two hK6
  obtain ⟨ρ, r1, r2, -⟩ := γ.standard_statement.refine ν
  obtain ⟨η, e1, e2, -⟩ := γ.standard_statement.refine (-μ)
  obtain ⟨u, u1, s, ⟨s1, w, s2, hSFactor⟩, y, hYSpec, v, v1, y2, rfl⟩ := γ.exists_bruhat_residue_decomposition δ (fun a b _ => r1 a b) (fun a b _ => e1 a b) k1_2
  obtain ⟨μ', hμ⟩ := SecondAuxIndex.exists_dual_of_addEquiv w μ
  obtain ⟨-, z, hTraceBounds, hTopGram⟩ := isConjIntegral_iff.1 (mul_mem (Submonoid.mem_comap.1 (γ.nsmul_eq_zero_of_mem_kernel δ (IsLocalRing.residue A) (M := (stabilizerMonoid H μ Λ A ϖ).comap A.subtype.mapMatrix)
    (fun i a b c d => Submonoid.mem_comap.2 (mapMatrix_root A.subtype γ.two i c ▸ rootElt_mem_conjIntegral a b c.2 (by
      have := mul_mem (SecondAuxIndex.uniformizer_zpow_mem h (sub_nonneg.2 (m i))) (hm c ((IsLocalRing.residue_eq_zero_iff c).1 d))
      rwa [← mul_assoc, ← Units.val_mul, ← _root_.zpow_sub_one, sub_sub_cancel_left] at this)))
    (fun t a _ => G_kernel_le_conjIntegral (SecondAuxIndex.map_mem_G2 γ.two (T_le_G a))) hYSpec y2)) (upper_le_conjIntegral h e2 (SecondAuxIndex.upper_subtype_map_mem γ.two v1)))
  refine ⟨μ', ⟨_, hSFactor, hμ⟩, _, upper_le_G (SecondAuxIndex.upper_subtype_map_mem γ.two u1), weight_triangular_of_mem_parabolic γ.standard_statement r2 (SecondAuxIndex.upper_subtype_map_mem γ.two u1), _,
    mul_mem (mul_mem (SecondAuxIndex.map_mem_G2 γ.two s1) hTraceBounds) k2, ?_⟩
  rw [mul_assoc (u * s), map_mul, map_mul, map_mul, mul_assoc (_ * A.subtype.mapMatrix s), hTopGram, ← mul_assoc, mul_assoc _ _ (H.scale2 μ ϖ),
    (monomial_map A.subtype s2).scale2 hμ]
  simp only [mul_assoc]
theorem conj_preserves_cartan_coset (γ : IsGoodRing H O.toSubring) (δ : SecondAuxIndex.AdmissibleRing H O.toSubring) (d : IsDVRWithUniformizer O ϖ) (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1)
    (w : InDoubleCoset H Λ O.toSubring ϖ μ g) (f : isWeightTriangular H ν g) : InDoubleCoset H Λ O.toSubring ϖ μ (H.scale2 ν ϖ * g * H.scale2 (-ν) ϖ) := by
  obtain ⟨-, h, d⟩ := d
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨μ', c, k, k1_2, k2, k', hLower8, rfl⟩ := mul_le_scaled_pow_add_comm γ δ h (fun a b => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 (d.le b)
    exact (Units.inv_mul_cancel_left ϖ r.1).symm ▸ r.2) m ν w
  obtain ⟨s, s1, s2⟩ := γ.exists_weyl_rep_conj_torusElt c
  have f' := isWeightTriangular.mul (g := H.scale2 (-μ') ϖ) (diagonal_weight_triangular _) ((k2.inv2 (isUnit_of_mem_group γ.standard_statement k1_2)).mul f)
  rw [← Matrix.mul_assoc k⁻¹, ← Matrix.mul_assoc k⁻¹, (inv_mem_and_mul_inv γ.standard_statement k1_2).2.2, Matrix.one_mul, ← Matrix.mul_assoc, torusElt_neg_mul,
    Matrix.one_mul] at f'
  refine ⟨_, mul_mem (conj_tensorPow_mem2 δ h k1_2 k2) s1, _, mul_mem (inv_mem_and_mul_inv γ.standard_statement s1).1 (conj_tensorPow_mem2 δ h hLower8 f'), ?_⟩
  rw [Matrix.mul_assoc _ s, s2]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc s, (inv_mem_and_mul_inv γ.standard_statement s1).2.1, Matrix.one_mul, ← Matrix.mul_assoc _ (H.scale2 μ' ϖ) (H.scale2 ν ϖ * _), tensorPow_add,
    ← Matrix.mul_assoc _ (H.scale2 ν ϖ), tensorPow_add, neg_add_cancel_comm]
end
theorem Loc.S.perm_apply_eq_of_fixes_torsion {p n : ℕ} {e : Loc p} {M : SquareMatrix n e.K} (s : e.S M) {w : Vec2 n e.K} (h : M *ᵥ w = w) : w = 0 := funext fun i => by
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun k => e.w.V.valuation (w k)) ⟨i, Finset.mem_univ i⟩
  by_contra h0
  have h2 : 0 < e.w.V.valuation (w k) := ((Valuation.pos_iff _).2 fun z => h0 (Subtype.ext z)).trans_le (hk i (Finset.mem_univ _))
  refine (congrArg (fun x : e.K => e.w.V.valuation x) (congrFun h k)).not_lt ?_
  rw [mulVec, dotProduct, AddSubmonoidClass.coe_finset_sum]
  exact Valuation.map_sum_lt _ h2.ne' fun l _ => (e.w.V.valuation.map_mul _ _).trans_lt
    ((mul_le_mul_right (hk l (Finset.mem_univ _)) _).trans_lt (mul_lt_of_lt_one_left h2 (e.lowerTail.2 (s k l))))
def infiniteCosetsOfNonSemisimple : Prop := ForAllPrimes fun e _ => ∀ x b j : SquareMatrix e.s.N e.K, x ∈ G e.H ⊤ ⊤ → x.map e.σ = x → b.map e.σ = b → j.map e.σ = j →
  Commute b x → Commute j x → e.modularRelationBound ⊤ e.μ b 1 → j ∈ G e.H ⊤ e.W.toSubring → ¬ tripleNormLimit x → ∃ h : ℕ → SquareMatrix e.s.N e.K, ∀ i,
    (h i).map e.σ = h i ∧ e.modularRelationBound ⊤ e.μ b (h i) ∧ e.sameIntegralCoset (h i) (j * h i) ∧
    ∀ i', i < i' → ∀ g ∈ G e.H ⊤ ⊤, g.map e.σ = g → Commute g x → ¬ e.sameIntegralCoset (h i) (g * h i')
theorem parallelogram_law (output : boundedFiberWitnesses) : infiniteCosetsOfNonSemisimple := fun s => by
  obtain ⟨c, c0, std_properties⟩ := s.hH.1.std_properties
  refine ⟨c, c0, fun p e hNegS hc x b j x1 hxAux hbCondition hSum8 hIndexCondition hStep53 hCost hFirstCond exists_bezout_on_zero_locus => ?_⟩
  subst hNegS
  have σ := e.hH.1
  have hUniformizerData := (output.2 p e).1
  have hϖ : e.ϖ.1 ∈ e.W.toSubring := hUniformizerData.2.1
  let F := RingHom.eqLocusField e.σ.toRingHom (RingHom.id _)
  have up : ∀ y : SquareMatrix e.s.N e.K, y.map e.σ = y → ∃ y₀ : SquareMatrix e.s.N F, y = y₀.map F.subtype := fun y h =>
    ⟨.of fun i j => ⟨y i j, congrFun (congrFun h i) j⟩, rfl⟩
  have cm : ∀ {y y' : SquareMatrix e.s.N F}, Commute (y.map F.subtype) (y'.map F.subtype) → Commute y y' := fun h =>
    Matrix.map_injective F.subtype.injective (Matrix.map_mul.trans (h.eq.trans Matrix.map_mul.symm))
  have u : e.v.ν (c.factorial : ℂ)⁻¹ ≤ 1 := by
    rw [map_inv₀, e.nu2 (e.v.hp.1.coprime_iff_not_dvd.2 (mt e.v.hp.1.dvd_factorial.1 hc.not_ge)).symm, inv_one]
  obtain ⟨γ, δ⟩ := std_properties c le_rfl _ (isUnit_natCast_of_inv_mem e.W.toSubring c.factorial_ne_zero ((e.hMemIff14 _).2 u))
  obtain ⟨x, rfl⟩ := up x hxAux
  obtain ⟨k₀, hK6, ν, z, z0, p1, p2, hDecompSpec⟩ := exists_parabolic_fixed_vector (O := e.W.comap F.subtype) (std_properties c le_rfl _ (isUnit_natCast_of_inv_mem
    (e.W.comap F.subtype).toSubring c.factorial_ne_zero
    ((e.hMemIff14 _).2 u))).2 (automorphism_of_map_field _ ((exists_constant_bound σ _).mem_lieAut_of_mem_G x1)) (mt (tripleNormLimit.map _) exists_bezout_on_zero_locus)
  have k1_2 : k₀.map F.subtype ∈ G e.H ⊤ e.W.toSubring := map_mem_group2 two_ne_zero.isUnit _ (fun _ h => h) hK6
  have k2 : (k₀.map F.subtype).map e.σ = k₀.map F.subtype := Matrix.ext fun i j => (k₀ i j).2
  have hFixedCommute : ∀ (i : ℕ) y, y.map e.σ = y → Commute y (x.map F.subtype) →
      isWeightTriangular e.H ((i : ℤ) • ν) (k₀.map F.subtype * y * (k₀.map F.subtype)⁻¹) := fun i y a b => by
    obtain ⟨y, rfl⟩ := up y a
    rw [← map_inv' (isUnit_of_mem_group σ hK6), ← Matrix.map_mul, ← Matrix.map_mul]
    refine fun a a' f => (p1 y (cm b)).map _ a a' ?_
    rw [dotProduct_smul, dotProduct_smul] at f
    exact lt_of_mul_lt_mul_left f i.cast_nonneg
  have hWeightPosOfNeZero : ∀ i, (k₀.map F.subtype *ᵥ F.subtype ∘ z) i ≠ 0 → 0 < e.H.wt i ⬝ᵥ ν := fun i a => p2 i fun f => a
    ((RingHom.map_mulVec _ _ _ i).symm.trans (by rw [f, map_zero]))
  generalize k₀.map F.subtype = k at k1_2 k2 hFixedCommute hWeightPosOfNeZero
  obtain ⟨i0, one_le_I_two, alpha_add_three_le_two_pow_I_two⟩ := inv_mem_and_mul_inv σ k1_2
  have hScaledInvMul : ∀ ν, k⁻¹ * e.H.scale2 (-ν) e.ϖ * (e.H.scale2 ν e.ϖ * k) = 1 := fun ν => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ k, torusElt_neg_mul, Matrix.one_mul, alpha_add_three_le_two_pow_I_two]
  have hσ : ∀ ν, (k⁻¹ * e.H.scale2 ν e.ϖ).map e.σ = k⁻¹ * e.H.scale2 ν e.ϖ := fun ν => Matrix.map_mul.trans (congrArg₂ _
    ((map_inv' (isUnit_of_mem_group σ k1_2) e.σ.toRingHom).trans (congrArg _ k2)) ((mapMatrix_tensorPow e.σ.toRingHom ν e.ϖ).trans
      (congrArg _ (Units.ext (show e.σ e.ϖ.1 = e.ϖ.1 by rw [e.hϖ, map_natCast])))))
  refine ⟨fun i => k⁻¹ * e.H.scale2 (-((i : ℤ) • ν)) e.ϖ, fun i => ⟨hσ _, ⟨mul_mem (G_mono2 le_rfl le_top i0) (T_le_G (SecondAuxIndex.torusElt_mem_torus2 _ _)), ?_⟩,
    ⟨_, conj_tensorPow_mem2 δ hϖ (mul_mem (mul_mem k1_2 hFirstCond) i0) (hFixedCommute i j hSum8 hStep53), ?_⟩, fun i' lt g g1 g2 hgAux ⟨r, r1, r2⟩ => z0 ?_⟩⟩
  · obtain ⟨-, a, a1, a', a2, f⟩ := hCost
    rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at f
    have := conj_preserves_cartan_coset (μ := e.μ) γ δ hUniformizerData (fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; omega)
      ⟨_, mul_mem k1_2 a1, _, mul_mem a2 i0, by rw [f]; simp only [Matrix.mul_assoc]⟩ (hFixedCommute i b hbCondition hIndexCondition)
    rw [hσ, inv_eq_right_inv (hScaledInvMul _)]
    simpa only [Matrix.mul_assoc] using this
  · rw [← Matrix.one_mul (j * _), ← hScaledInvMul ((i : ℤ) • ν)]
    simp only [Matrix.mul_assoc]
  · obtain ⟨g, rfl⟩ := up g g2
    have h1 : g.map F.subtype *ᵥ F.subtype ∘ z = F.subtype ∘ z := funext fun a => (RingHom.map_mulVec _ _ _ a).symm.trans
      (by rw [hDecompSpec g (automorphism_of_map_field _ ((exists_constant_bound σ _).mem_lieAut_of_mem_G g1)) (cm hgAux)]; rfl)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt lt
    let d : Fin e.s.N → e.K := fun a => if 0 < e.H.wt a ⬝ᵥ ν then (e.ϖ ^ ((m + 1) * e.H.wt a ⬝ᵥ ν)).1 else 0
    have h2 : diagonal d *ᵥ (e.H.scale2 ((i : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z =
        (e.H.scale2 (((i + m + 1 : ℕ) : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z := funext fun a => by
      simp only [← mulVec_mulVec, Transfer4.WeightedLieData.scale2, mulVec_diagonal, d]
      split_ifs with f
      · rw [← mul_assoc, ← Units.val_mul, ← _root_.zpow_add, dotProduct_smul, dotProduct_smul]
        congr 3
        push_cast
        simp only [smul_eq_mul]
        ring
      · rw [not_not.1 (mt (hWeightPosOfNeZero a) f), mul_zero, mul_zero, mul_zero]
    have h3 := Loc.S.perm_apply_eq_of_fixes_torsion (Loc.S.mul (G_entries_mem δ.two r1) (g' := diagonal d) fun a a' => by
      rw [diagonal_apply]
      simp only [d]
      split_ifs with f f'
      · rw [Units.val_zpow_eq_zpow_val, e.hϖ]
        refine lt_of_eq_of_lt (congrArg e.v.ν (map_zpow₀ e.K.subtype _ _)) ?_
        rw [map_zpow₀, map_natCast]
        exact zpow_lt_one₀ (e.v.ν.pos (Nat.cast_ne_zero.2 e.v.hp.1.ne_zero)) (e.lowerTail.1 e.w.lt) (by positivity)
      all_goals simp) (w := (e.H.scale2 ((i : ℤ) • ν) e.ϖ * k) *ᵥ F.subtype ∘ z) (by
      rw [← mulVec_mulVec, h2, mulVec_mulVec, ← Matrix.one_mul r, ← mul_eq_one_comm.1 (hScaledInvMul ((i : ℤ) • ν)), Matrix.mul_assoc _ _ r,
        ← r2, Matrix.mul_assoc, Matrix.mul_assoc (g.map _), hScaledInvMul, Matrix.mul_one, ← mulVec_mulVec, h1])
    suffices F.subtype ∘ z = 0 from funext fun a => F.subtype.injective (congrFun this a)
    rw [← one_mulVec (_ ∘ z), ← hScaledInvMul ((i : ℤ) • ν), ← mulVec_mulVec, h3, mulVec_zero]

end PureShimura2.LatticeModel
