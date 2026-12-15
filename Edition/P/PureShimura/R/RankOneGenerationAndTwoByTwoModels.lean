/- Reading edition
Compares pairs of rank one root data, models the action of root elements on a two
dimensional span by 2×2 matrices, and shows root elements lie in submonoids containing the
torus and an element with suitable eigenvalue.
-/

import P.PureShimura.V.ValuativeGroupDecompositionLemmas
import P.PureShimura.C.CorootLatticeAndWeylRepresentatives
import P.PureShimura.G.GL2GenerationFromDiagonalAndTrace
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R]
open SecondAuxIndex (WittMultiIndex IntLatticeAut AdmissibleRing IsRegularCoweight)
variable {i j i' j' : Fin n} {m m' : ℤ} {ν ν' : Fin l → ℤ} {Λ : AuxVar2 l}

theorem LocalPowers.dotProduct_eq_zero_symm (c : LocalPowers H i j m ν) (c' : LocalPowers H i' j' m' ν') (h : H.wt i' ⬝ᵥ ν = 0) : H.wt i ⬝ᵥ ν' = 0 := by
  have a := c.weight_sum2 ν'
  rw [Finset.sum_congr rfl fun a _ => mul_comm _ _, c'.weight_sum2, h, mul_zero] at a
  exact (mul_eq_zero.1 a.symm).resolve_left c.scaled_adjoint_product_nonneg.ne'
theorem Std.eq_of_mutual_pairing_two (σ : Std H) (c : LocalPowers H i j m ν) (c' : LocalPowers H i' j' m' ν') (h : H.wt i' ⬝ᵥ ν = 2) (h' : H.wt i ⬝ᵥ ν' = 2) : i' = i := by
  obtain ⟨a, e⟩ := (σ.sub_mem_range_and_reflection_mem_range c ⟨i', rfl⟩ (by omega)).1
  refine H.one _ _ (sub_eq_zero.1 (e ▸ by_contra fun z => ?_)) c'.coroot2
  obtain ⟨_, _, η, d⟩ := σ.exists_sl2_data z
  have := d.two
  rw [e, sub_dotProduct, c.dotProduct_eq_zero_symm d (by rw [e, sub_dotProduct, h, c.two, sub_self]),
    c'.dotProduct_eq_zero_symm d (by rw [e, sub_dotProduct, h', c'.two, sub_self])] at this
  omega
theorem Std.exists_scalar_mul_integral_poly (σ : Std H) (hi : H.wt i ≠ 0) : ∃ η, H.wt i ⬝ᵥ η = 1 := by
  have r := SecondAuxIndex.ones_coweight_regular (Λ := ⊤) σ
  have nn : ∀ {a}, SlotIndex H 1 ⊤ (H.wt a) → 0 ≤ H.wt a := fun {a} h =>
    (σ.base.2 a).resolve_right fun c => h.2.2.not_ge (Finset.sum_nonpos fun k _ => by simpa using c k)
  have k := fun v => σ.slotIndex_induction_reflection r (v := v) (p := fun v => ∃ η, v ⬝ᵥ η = 1) (fun v s => by
    obtain ⟨a, rfl⟩ := s.1.1
    obtain ⟨_, _, η, d⟩ := σ.exists_sl2_data s.1.discriminant_ne_zero_of_adjoint
    obtain ⟨t, -, ht⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => 0) (g := fun t => H.wt a t * η t) (s := Finset.univ)
      (by rw [Finset.sum_const_zero]; exact two_pos.trans_eq d.two.symm)
    have h1 := pos_of_mul_pos_left ht
    have h2 := pos_of_mul_pos_right ht (nn s.1 t)
    refine ⟨Pi.single t 1, by_contra fun z => s.2 (Pi.single t 1) (-(Pi.single t 1 - H.wt a)) ⟨σ.base.1 t, trivial, by simp⟩
      ⟨σ.neg_mem_weights (σ.sub_mem_range_and_reflection_mem_range d (σ.base.1 t) (by simpa using h2)).1, trivial, SecondAuxIndex.dotProduct_one_pos (fun u => ?_) fun e => z (by
        simp [← sub_eq_zero.1 (neg_eq_zero.1 e)])⟩ (by abel)⟩
    by_cases f : u = t
    · simpa [f] using Int.add_one_le_of_lt (h1 h2.le)
    · simpa [f] using nn s.1 u) fun i j m ν c _ v _ ⟨η, h⟩ => (exists_dual_vector2 (reflection3 (H.wt i) ν) η).imp fun _ e => by rw [← e, c.reflection_involutive, h]
  exact (σ.degree_blockSum_ge r ⟨i, rfl⟩ trivial hi).elim (k _) fun a => let ⟨η, h⟩ := k _ a; ⟨-η, by simpa using h⟩
theorem rootElt_fixes_single (i) (a : R) : x H i a *ᵥ Pi.single i 1 = Pi.single i 1 := by
  simp only [x, add_mulVec, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec, ad_single_self_eq_zero, mulVec_zero, smul_zero, add_zero, one_mulVec]
theorem inv_mem_of_finite_submonoid {M : Type} [Monoid M] [Finite M] {S : Submonoid M} {a b : M} (h : a ∈ S) (e : a * b = 1) (e' : b * a = 1) : b ∈ S :=
  (Submonoid.powers_le (P := S.comap (Units.coeHom M)) (n := ⟨a, b, e, e'⟩)).2 h
    (mem_powers_iff_mem_zpowers.2 (inv_mem (Subgroup.mem_zpowers _)))
variable (i j) in
def sl2Vector (r : R) (h : Vec2 n R) (M : SquareMatrix 2 R) : Vec2 n R := M 0 1 • Pi.single i 1 + (M 1 0 * r) • Pi.single j 1 + (M 0 0 - M 1 1) • h
variable (i j) in
def sl2EquivariantSubmonoid (r : R) (h : Vec2 n R) : Submonoid (GL (Fin 2) R × SquareMatrix n R) where
  carrier := {a | ∀ M, a.2 *ᵥ sl2Vector i j r h M = sl2Vector i j r h (a.1.1 * M * a.1⁻¹.1)}
  one_mem' := fun M => by simp
  mul_mem' := fun a b M => by simp [← mulVec_mulVec, a _, b _, mul_assoc]
variable {F k : Type} [Field F] [Field k] {g : SquareMatrix n F} (γ : IsGoodRing H F) (δ : AdmissibleRing H F) (c : LocalPowers H i j m ν)
  (hΛ : ∀ a, H.wt a ≠ 0 → (H.wt a ∈ Λ ↔ a = i ∨ a = j))
include γ δ c hΛ
theorem IsGoodRing.exists_torus_mul_root_of_column (hg : g ∈ G H Λ ⊤) (e : ∀ a, a ≠ i → g a i = 0) : ∃ t ∈ T H ⊤, ∃ a, g = t * x H i a := by
  have hUniquePosWeight : ∀ {a}, H.wt a ∈ Λ → 0 < H.wt a ⬝ᵥ ν → a = i := fun {a} p q =>
    ((hΛ a (SecondAuxIndex.wt_ne_zero_of_dotProduct_ne_zero q.ne')).1 p).resolve_right fun f => by rw [f, c.hSum8] at q; omega
  have r : IsRegularCoweight H Λ ν := fun a p q => ((hΛ a p).1 q).elim (fun f => by rw [f, c.two]; omega) fun f => by rw [f, c.hSum8]; omega
  have up : ∀ {u : SquareMatrix n F}, u ∈ Upper H Λ ⊤ ν → ∃ a, u = x H i a := SecondAuxIndex.unipotent_induction (P := fun u => ∃ a, u = x H i a) ⟨0, (rootElt_zero i).symm⟩
    (fun a _ p b _ => ⟨b, by rw [hUniquePosWeight p.1 p.2]⟩) (by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨_, γ.root_mul_root c.coroot2 a b⟩)
  obtain ⟨u, u1, s, ⟨s1, w, s2, hInnerSpec⟩, v, v1, f⟩ := γ.bruhat_decomposition r r hg
  obtain ⟨a, rfl⟩ := up u1
  obtain ⟨b, rfl⟩ := up v1
  obtain ⟨s', -, hSEq, -⟩ := γ.G_le_units s1
  have h1 := congrArg (x H i (-a) *ᵥ ·) (SecondAuxIndex.mapVector e)
  simp only [mulVec_smul, rootElt_fixes_single] at h1
  rw [mulVec_mulVec, show x H i (-a) * g = s * x H i b by
    rw [f, ← mul_assoc, ← mul_assoc, γ.root_mul_root c.coroot2, neg_add_cancel, rootElt_zero, one_mul], ← mulVec_mulVec, rootElt_fixes_single] at h1
  obtain ⟨z, hz⟩ := SecondAuxIndex.exists_ne_zero_of_mul_eq_one hSEq i
  obtain rfl : z = i := by_contra fun q => hz (by simpa [q] using congrFun h1 z)
  have hMemCond := γ.standard_statement.weyl_eq_one_of_preserves_positive r hInnerSpec fun v p => by
    obtain ⟨y, rfl⟩ := p.1
    obtain rfl := hUniquePosWeight p.2.1 p.2.2
    exact (not_not.1 (mt (s2 y y) hz) : _ = toLinearEnd w _) ▸ p
  obtain ⟨y, -, rfl⟩ := SecondAuxIndex.mem_torus_iff.1 (δ.tor (A := ⊤) (γ.G_le_heightSubmodule s1).1 hSEq
    (fun p q t => s2 p q fun o => t (sub_eq_zero.2 (o.trans (LinearMap.congr_fun hMemCond _)))) fun _ => trivial)
  exact ⟨_, SecondAuxIndex.torusElement_mem_torus y, _, by rw [f, SecondAuxIndex.root_elt_mul_torus, mul_assoc, γ.root_mul_root c.coroot2]⟩
theorem IsGoodRing.ev (χ : F →+* k) (hg : g ∈ G H Λ ⊤) (e : ∀ a, a ≠ i → g a i = 0) {v : Vec2 n k} {z : k} (v0 : v ≠ 0) (h : χ.mapMatrix g *ᵥ v = z • v) :
    ∃ y : Fˣ, χ y = z := by
  obtain ⟨_, t, a, rfl⟩ := γ.exists_torus_mul_root_of_column δ c hΛ hg e
  obtain ⟨y, -, rfl⟩ := SecondAuxIndex.mem_torus_iff.1 t
  obtain ⟨b, b1, b2⟩ := Set.exists_min_image {b | v b ≠ 0} (fun b => H.wt b ⬝ᵥ ν) (Set.toFinite _) (Function.ne_iff.1 v0)
  have := mulVec_mem_supportedOn_of_graded (S'' := {u | H.wt b ⬝ᵥ ν < u ⬝ᵥ ν}) (S' := {u | H.wt b ⬝ᵥ ν ≤ u ⬝ᵥ ν}) (y := v) (rootElt_sub_one_mem (S := positiveHalfspace ν) (i := i) (by simp [positiveHalfspace, c.two])
    (by simp [positiveHalfspace, c.two]) (χ a)) (fun p q => by_contra fun f => q (b2 p f))
    (fun p s q f => (lt_add_of_pos_of_le s f).trans_eq (add_dotProduct p q ν).symm) b (lt_irrefl (H.wt b ⬝ᵥ ν))
  rw [sub_mulVec, one_mulVec, Pi.sub_apply, sub_eq_zero] at this
  rw [map_mul, mapMatrix_root _ γ.two, ← mulVec_mulVec, SecondAuxIndex.torusElement2, RingHom.mapMatrix_apply, diagonal_map (map_zero χ)] at h
  have h' := congrFun h b
  rw [mulVec_diagonal, this] at h'
  exact ⟨_, mul_right_cancel₀ b1 h'⟩
omit δ hΛ in
theorem IsGoodRing.progression2 : ∃ (r : F) (h : Vec2 n F), r ≠ 0 ∧ h i = 0 ∧ (∀ a, ∃ A : GL (Fin 2) F, A.1 = !![1, a; 0, 1] ∧ (A, x H i a) ∈ sl2EquivariantSubmonoid i j r h) ∧
    (∀ a, ∃ A : GL (Fin 2) F, A.1 = !![1, 0; a, 1] ∧ A⁻¹.1 = !![1, 0; -a, 1] ∧ (A, x H j (a * r)) ∈ sl2EquivariantSubmonoid i j r h) ∧
    ∀ (u : Fin l → Fˣ) (A : GL (Fin 2) F), A.1.IsDiag → A.1 0 0 = SecondAuxIndex.selectCoordinateBlock u (H.wt i) * A.1 1 1 → (A, SecondAuxIndex.torusElement2 H u) ∈ sl2EquivariantSubmonoid i j r h := by
  obtain ⟨p, hp, up⟩ := γ.basisThreePointLimit (γ.coordStepRel_spec c)
  have p0 := up.ne_zero
  have t0 := γ.two.ne_zero
  have q : ∀ s, ad H.L F (Pi.single s 1) *ᵥ ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 = -((((H.wt s ⬝ᵥ ν : ℤ) : F) * p) • (Pi.single s 1 : Vec2 n F)) := fun s => by
    rw [ad_mul_vec_antisymm, SecondAuxIndex.ad_bracket_eq_coroot_diagonal c γ.two hp, SecondAuxIndex.diagonal_mulVec_single2]
  have hQi := q i
  have hQj := q j
  have hBracket := ad_mul_vec_antisymm (L := H.L) (R := F) (Pi.single j 1) (Pi.single i 1)
  have hAdMemZero : ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 ∈ supportedOn2 H F {0} := mulVec_mem_supportedOn_of_graded (ad_single_mem_graded (S := {H.wt i}) rfl) (single_mem_supportedOn (S := {H.wt j}) rfl) (by rintro _ rfl _ rfl; exact c.of_equiv2)
  rw [c.two] at hQi
  rw [c.hSum8] at hQj
  refine ⟨p⁻¹, (2 * p)⁻¹ • ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1, inv_ne_zero p0, by rw [Pi.smul_apply, hAdMemZero i c.coroot2, smul_zero],
    fun a => ⟨⟨!![1, a; 0, 1], !![1, -a; 0, 1], by simp [one_fin_two], by simp [one_fin_two]⟩, rfl, fun M => ?_⟩,
    fun a => ⟨⟨!![1, 0; a, 1], !![1, 0; -a, 1], by simp [one_fin_two], by simp [one_fin_two]⟩, rfl, rfl, fun M => ?_⟩, fun u A d e M => ?_⟩
  iterate 2
    simp only [sl2Vector, x, add_mulVec, smul_mulVec, pow_two (ad _ _ _), ← mulVec_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_neg, ad_single_self_eq_zero, hQi, hQj, hBracket,
      mulVec_zero, Units.inv_mk, Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Ring.inverse_eq_inv']
    match_scalars <;> field_simp <;> ring
  have a1 := d (show (0 : Fin 2) ≠ 1 by decide)
  have a2 := d (show (1 : Fin 2) ≠ 0 by decide)
  have a3 := A.det_ne_zero
  have hInvEq8 : SecondAuxIndex.selectCoordinateBlock u (H.wt j) = (SecondAuxIndex.selectCoordinateBlock u (H.wt i))⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← SecondAuxIndex.selectCoordinateBlock_add, c.of_equiv2, SecondAuxIndex.selectCoordinateBlock_zero])
  have hWtNeZero := (SecondAuxIndex.selectCoordinateBlock u (H.wt i)).ne_zero
  rw [det_fin_two, a1, zero_mul, sub_zero] at a3
  have hRightNeZero := right_ne_zero_of_mul a3
  simp only [sl2Vector, mulVec_add, mulVec_smul, show SecondAuxIndex.torusElement2 H u *ᵥ ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 = ad H.L F (Pi.single i 1) *ᵥ Pi.single j 1 from funext fun a => by
    by_cases f : H.wt a = 0 <;> simp [SecondAuxIndex.torusElement2, mulVec_diagonal, f, SecondAuxIndex.selectCoordinateBlock_zero, hAdMemZero a, -mulVec_single, -mulVec_mulVec]]
  simp only [SecondAuxIndex.torusElement2, SecondAuxIndex.diagonal_mulVec_single2, coe_units_inv, inv_def, adjugate_fin_two, det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, of_apply,
    cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, a1, a2, e, hInvEq8, Units.val_inv_eq_inv_val, Ring.inverse_eq_inv', smul_eq_mul, mul_zero, sub_zero]
  match_scalars <;> field_simp <;> ring
omit γ δ c hΛ
variable {r : F} {h : Vec2 n F} {A : GL (Fin 2) F}
theorem apply_eq_zero_of_lower_eq_zero (b : (A, g) ∈ sl2EquivariantSubmonoid i j r h) (e : A.1 1 0 = 0) (a) (f : a ≠ i) : g a i = 0 := by
  simpa [sl2Vector, Matrix.mul_apply, Fin.sum_univ_two, inv_def, adjugate_fin_two, e, f] using congrFun (b !![0, 1; 0, 0]) a
theorem apply_eq_zero_of_upper_eq_zero (hrNe3 : r ≠ 0) (b : (A, g) ∈ sl2EquivariantSubmonoid i j r h) (e : A.1 0 1 = 0) (a) (f : a ≠ j) : g a j = 0 := by
  simpa [sl2Vector, Matrix.mul_apply, Fin.sum_univ_two, inv_def, adjugate_fin_two, e, f, hrNe3, mulVec_smul] using congrFun (b !![0, 0; 1, 0]) a
theorem auxNode (hNe24 : i ≠ j) (h0 : h i = 0) (b : (A, g) ∈ sl2EquivariantSubmonoid i j r h) (e : A.1 = !![1, 1; 0, 1]) (f : g i j = 0) : r = 0 := by
  simpa [sl2Vector, e, inv_def, adjugate_fin_two, det_fin_two, mulVec_smul, hNe24, h0, f] using congrFun (b !![0, 0; 1, 0]) i
theorem hTriangleLeft {M : SquareMatrix 2 F} {s : F} (e : (M - s • (1 : SquareMatrix 2 F)).det = 0) (f : M 0 1 ≠ 0) :
    (!![1, 0; -((s - M 0 0) / M 0 1), 1] * M * !![1, 0; (s - M 0 0) / M 0 1, 1]) 1 0 = 0 := by
  simp only [det_fin_two, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul] at e
  simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
  norm_num at e
  field_simp
  linear_combination -e
variable (F) in
def sl2GenerationProperty : Prop := ∀ G : Subgroup (GL (Fin 2) F), (∀ g : GL (Fin 2) F, g.1.IsDiag → g ∈ G) →
  (∃ h ∈ G, h.1.trace ≠ 0 ∧ ∀ a : F, (h.1 - a • (1 : SquareMatrix 2 F)).det ≠ 0) → G = ⊤
include γ δ c hΛ
theorem root_mem_of_nonsquare_eigenvalue [Finite F] (hCharOk : sl2GenerationProperty F) {S : Submonoid (SquareMatrix n F)} (h1 : S ≤ G H Λ ⊤) (h2 : T H ⊤ ≤ S) (χ : F →+* k) (hg : g ∈ S) {v : Vec2 n k} {z : k}
    (v0 : v ≠ 0) (hWitness : χ.mapMatrix g *ᵥ v = z • v) (no : ¬∃ y : Fˣ, χ y = z ^ 2) (a) : x H i a ∈ S := by
  obtain ⟨r, h, hrNe3, h0, a1, a2, a3⟩ := γ.progression2 c
  obtain ⟨η, hη⟩ := γ.standard_statement.exists_scalar_mul_integral_poly c.coroot2
  have hNe24 : i ≠ j := fun e => by have := c.hSum8; rw [← e, c.two] at this; omega
  have hNotInRange : ¬∃ y : Fˣ, χ y = z := fun ⟨y, e⟩ => no ⟨y ^ 2, by simp [e]⟩
  have hMulClosed : ∀ {A B g g'}, (A, g) ∈ sl2EquivariantSubmonoid i j r h → (B, g') ∈ sl2EquivariantSubmonoid i j r h → (A * B, g * g') ∈ sl2EquivariantSubmonoid i j r h := fun a b => mul_mem a b
  obtain ⟨A, hA⟩ := SecondAuxIndex.G_induction (P := fun g => ∃ A, (A, g) ∈ sl2EquivariantSubmonoid i j r h)
    (fun u _ => ((isUnit_iff_isUnit_det (diagonal ![(SecondAuxIndex.selectCoordinateBlock u (H.wt i)).1, 1])).2 (by simp)).imp fun A e =>
      a3 u A (by rw [e]; exact isDiag_diagonal _) (by simp [e]))
    (fun b p q s _ => ((hΛ b p).1 q).elim (fun e => by rw [e]; exact (a1 s).imp fun _ f => f.2) fun e => by
      rw [e, ← div_mul_cancel₀ s hrNe3]; exact (a2 (s / r)).imp fun _ f => f.2.2)
    (fun _ _ ⟨_, p⟩ ⟨_, q⟩ => ⟨_, hMulClosed p q⟩) (h1 hg)
  obtain ⟨S', hS⟩ : ∃ S' : Subgroup (GL (Fin 2) F), ∀ B, B ∈ S' ↔ ∃ y ∈ S, (B, y) ∈ sl2EquivariantSubmonoid i j r h :=
    ⟨⟨⟨⟨{B | ∃ y ∈ S, (B, y) ∈ sl2EquivariantSubmonoid i j r h}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, mul_mem a c, hMulClosed b d⟩⟩, 1, one_mem _, one_mem _⟩,
      fun {B} b => inv_mem_of_finite_submonoid b (mul_inv_cancel B) (inv_mul_cancel B)⟩, fun _ => .rfl⟩
  have g1 : ∀ B : GL (Fin 2) F, B.1.IsDiag → B ∈ S' := fun B d => by
    have hInvEq8 := B.det_ne_zero
    rw [det_fin_two, d (show (0 : Fin 2) ≠ 1 by decide), zero_mul, sub_zero] at hInvEq8
    exact (hS B).2 ⟨_, h2 (SecondAuxIndex.torusElement_mem_torus _), a3 (fun s => Units.mk0 _ (div_ne_zero (left_ne_zero_of_mul hInvEq8) (right_ne_zero_of_mul hInvEq8)) ^ η s) B d
      (by rw [SecondAuxIndex.selectCoordinateBlock_zpow, hη, _root_.zpow_one, Units.val_mk0, div_mul_cancel₀ _ (right_ne_zero_of_mul hInvEq8)])⟩
  have g2 : A.1.trace ≠ 0 := fun e => no (γ.ev δ c hΛ χ (h1 (mul_mem hg hg)) (apply_eq_zero_of_lower_eq_zero (hMulClosed hA hA) (by
      rw [trace_fin_two] at e
      rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination A.1 1 0 * e)) v0 (by rw [map_mul, ← mulVec_mulVec, hWitness, mulVec_smul, hWitness, smul_smul, pow_two]))
  have hNoEigenvalue : ∀ s : F, (A.1 - s • (1 : SquareMatrix 2 F)).det ≠ 0 := fun s e => hNotInRange (by
    by_cases f : A.1 0 1 = 0
    · exact γ.ev δ c.symm (fun a b => (hΛ a b).trans or_comm) χ (h1 hg) (apply_eq_zero_of_upper_eq_zero hrNe3 hA f) v0 hWitness
    have t := hTriangleLeft e f
    generalize (s - A.1 0 0) / A.1 0 1 = s at t
    obtain ⟨C, c1, -, c2⟩ := a2 s
    obtain ⟨D, d1, -, d2⟩ := a2 (-s)
    have k := (hΛ j c.wt_ne_zero_right).2 (Or.inr rfl)
    have e1 := SecondAuxIndex.root_mul_neg γ.toTaggedIndex c.wt_ne_zero_right (s * r)
    rw [← neg_mul] at e1
    exact γ.ev δ c hΛ χ (mul_mem (mul_mem (rootElt_mem_G c.wt_ne_zero_right k trivial) (h1 hg)) (rootElt_mem_G c.wt_ne_zero_right k trivial))
      (apply_eq_zero_of_lower_eq_zero (hMulClosed (hMulClosed d2 hA) c2) (by rwa [Units.val_mul, Units.val_mul, c1, d1])) (v := χ.mapMatrix (x H j (-s * r)) *ᵥ v)
      (fun o => v0 (by rw [← one_mulVec v, ← map_one χ.mapMatrix, ← e1, map_mul, ← mulVec_mulVec, o, mulVec_zero]))
      (by rw [mulVec_mulVec, ← map_mul, mul_assoc, e1, mul_one, map_mul, ← mulVec_mulVec, hWitness, mulVec_smul]))
  obtain ⟨B, b1, -⟩ := a1 1
  obtain ⟨y, y2, hYEq⟩ := (hS B).1 ((hCharOk S' g1 ⟨A, (hS A).2 ⟨g, hg, hA⟩, g2, hNoEigenvalue⟩).ge (Subgroup.mem_top B))
  obtain ⟨t, t1, b, rfl⟩ := γ.exists_torus_mul_root_of_column δ c hΛ (h1 y2) (apply_eq_zero_of_lower_eq_zero hYEq (by simp [b1]))
  obtain ⟨t', t2, -, hTEq⟩ := T_le_units t1
  have b2 := mul_mem (h2 t2) y2
  have hbNeZero : b ≠ 0 := fun e => by
    obtain ⟨d, rfl⟩ := exists_diagonal_of_mem_T t1
    exact hrNe3 (auxNode hNe24 h0 hYEq b1 (by rw [e, rootElt_zero, mul_one, diagonal_apply_ne _ hNe24]))
  rw [← mul_assoc, hTEq, one_mul] at b2
  by_cases a0 : a = 0
  · rw [a0, rootElt_zero]; exact one_mem _
  have := mul_mem (mul_mem (h2 (SecondAuxIndex.torusElt_mem_torus2 η (Units.mk0 _ (div_ne_zero a0 hbNeZero)))) b2) (h2 (SecondAuxIndex.torusElt_mem_torus2 (-η) (Units.mk0 _ (div_ne_zero a0 hbNeZero))))
  rwa [torusElt_mul_rootElt, mul_assoc, SecondAuxIndex.tensorPow_mul_neg, mul_one, hη, _root_.zpow_one, Units.val_mk0, div_mul_cancel₀ _ hbNeZero] at this

end PureShimura2.FiniteGrowthAlgebra
