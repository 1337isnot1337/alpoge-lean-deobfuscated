/- Reading edition
Collects decomposition results for matrix groups over valuation rings and fields,
including torus and unipotent factorizations, finite generation of coefficient subrings,
and transport of weight space membership along ring maps.
-/

import P.PureShimura.W.WeylTransportAndBruhatResidueSplitting
import P.PureShimura.I.IwasawaDecompositionOverValuationRings
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R]
open SecondAuxIndex (WittMultiIndex IntLatticeAut AdmissibleRing IsRegularCoweight)
open IsLocalRing
variable {ρ : Fin l → ℤ} {Λ : AuxVar2 l} {S : Set (Fin l → ℤ)} {g g' t u : SquareMatrix n R} {y h d : Vec2 n R}

theorem exists_valuationSubring_residue_lift {B L K : Type} [CommRing B] [Field L] [Field K] (ψ : B →+* L) (s : Function.Surjective ψ) (β : B →+* K)
    (i : Function.Injective β) : ∃ (O : ValuationSubring K) (β' : B →+* O) (lam : L →+* ResidueField O),
      (∀ b, (β' b : K) = β b) ∧ ∀ b, lam (ψ b) = residue O (β' b) := by
  obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring ((RingHom.ker ψ).map β.rangeRestrict) fun e => by
    obtain ⟨b, hBMemIdeal, hMapBEqOne⟩ := (Ideal.mem_map_iff_of_surjective _ β.rangeRestrict_surjective).1 ((Ideal.eq_top_iff_one _).1 e)
    obtain rfl := i ((congrArg Subtype.val hMapBEqOne).trans (map_one β).symm)
    exact one_ne_zero ((map_one ψ).symm.trans hBMemIdeal)
  exact ⟨O, β.codRestrict O fun b => h1 ⟨b, rfl⟩, ψ.liftOfSurjective s ⟨(residue O).comp (β.codRestrict O fun b => h1 ⟨b, rfl⟩), fun b e =>
    (residue_eq_zero_iff _).2 (O.coe_mem_nonunits_iff.1 (h2 ⟨_, Ideal.mem_map_of_mem _ e, rfl⟩))⟩, fun _ => rfl,
    fun b => ψ.liftOfRightInverse_comp_apply _ _ _ b⟩
theorem exists_valuation_triangular_decomposition {K : Type} [Field K] {O : ValuationSubring K} (δ : AdmissibleRing H O) {g : SquareMatrix n K} (hg : g ∈ G H Λ ⊤) :
    ∃ u ∈ Upper H Λ ⊤ 1, ∃ t ∈ T H ⊤, ∃ k ∈ G H Λ (⊤ : Subring O), O.subtype.mapMatrix k = t * u * g := by
  obtain ⟨u, a, t, b, _, c, rfl⟩ := SecondAuxIndex.AdmissibleRing.exists_decomp4 (O := O) δ (SecondAuxIndex.ones_coweight_regular δ.standard_statement) hg
  obtain ⟨k, hKMem, rfl⟩ := SecondAuxIndex.group_le_map (A := O.toSubring) δ.two c
  obtain ⟨u', u1, -, hLeMul3⟩ := (δ.map O.subtype).exists_inv_mem a
  obtain ⟨t', t1, -, t2⟩ := T_le_units b
  exact ⟨u', u1, t', t1, k, hKMem, by rw [← mul_assoc, SecondAuxIndex.mul_inv_pair t2 hLeMul3, one_mul]; rfl⟩
theorem exists_finite_coefficient_subring (hg : g ∈ G H Λ ⊤) : ∃ s : Finset R, ∀ A : Subring R, ↑s ⊆ (A : Set R) → g ∈ G H Λ A := by
  classical
  exact SecondAuxIndex.G_induction (P := fun g => ∃ s : Finset R, ∀ A : Subring R, ↑s ⊆ (A : Set R) → g ∈ G H Λ A)
    (fun u _ => ⟨Finset.univ.image (fun k => (u k).1) ∪ Finset.univ.image fun k => (u k)⁻¹.1, fun A e =>
      T_le_G (SecondAuxIndex.mem_torus_iff.2 ⟨u, fun k => ⟨e (by simp), e (by simp)⟩, rfl⟩)⟩) (fun i a b c _ => ⟨{c}, fun A e => rootElt_mem_G a b (e (by simp))⟩)
    (fun a b ⟨s, c⟩ ⟨t, d⟩ => ⟨s ∪ t, fun A e => mul_mem (c A fun _ f => e (by simp [f])) (d A fun _ f => e (by simp [f]))⟩) hg
theorem exists_algHom_to_algClosed (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [Nontrivial B] [Algebra k B] [Algebra.FiniteType k B] : Nonempty (B →ₐ[k] k) := by
  obtain ⟨Q, hQ⟩ := Ideal.exists_maximal B
  let _ := Ideal.Quotient.field Q
  have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ Q)
  exact ⟨IsAlgClosed.lift.comp (Ideal.Quotient.mkₐ k Q)⟩
theorem spec {k κ : Type} [Field k] [IsAlgClosed k] [Field κ] (lam : k →+* κ) (h2 : IsUnit (2 : k)) {g : SquareMatrix n κ} (hg : g ∈ G H Λ ⊤) (z : κ) :
    ∃ (A : Subring κ) (c : k →+* A) (χ : A →+* k), A.subtype.comp c = lam ∧ χ.comp c = .id k ∧ z ∈ A ∧
      ∃ g₀ ∈ G H Λ (⊤ : Subring A), g = A.subtype.mapMatrix g₀ := by
  classical
  obtain ⟨s, hs⟩ := exists_finite_coefficient_subring hg
  let _ := lam.toAlgebra
  let B := Algebra.adjoin k (↑(insert z s) : Set κ)
  have : Algebra.FiniteType k B := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset _)
  obtain ⟨χ⟩ := exists_algHom_to_algClosed k B
  exact ⟨B.toSubring, algebraMap k B, χ.toRingHom, rfl, RingHom.ext χ.commutes, Algebra.subset_adjoin (by simp),
    SecondAuxIndex.group_le_map (map_ofNat (algebraMap k B) 2 ▸ h2.map (algebraMap k B) : IsUnit (2 : B)) (hs _ fun _ a => Algebra.subset_adjoin (by simp [a]))⟩
open PowerSeries in
theorem exists_valuation_extension_powerSeries (k : Type) [Field k] : ∃ (F : Type) (_ : Field F) (ι : k⟦X⟧ →+* F) (O : ValuationSubring F) (B : Subring k⟦X⟧) (j : B →+* O)
    (c : k →+* B) (s : B), O.subtype.comp j = ι.comp B.subtype ∧ B.subtype.comp c = C ∧ s.1 = X ∧ residue O (j s) = 1 ∧
      ∀ r : B, IsUnit (constantCoeff r.1) → IsUnit (residue O (j r)) → IsUnit r := by
  have i := IsFractionRing.injective k⟦X⟧ (FractionRing k⟦X⟧)
  obtain ⟨O, β, lam, h1, h2⟩ := exists_valuationSubring_residue_lift (Polynomial.evalRingHom (1 : k)) (fun a => ⟨Polynomial.C a, Polynomial.eval_C⟩)
    ((algebraMap k⟦X⟧ (FractionRing k⟦X⟧)).comp Polynomial.coeToPowerSeries.ringHom) (i.comp (Polynomial.coe_injective k))
  have m : ∀ p : Polynomial k, (p : k⟦X⟧) ∈ O.toSubring.comap (algebraMap _ _) := fun p => (h1 p ▸ (β p).2 : _ ∈ O)
  refine ⟨_, _, algebraMap _ _, O, O.toSubring.comap (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)), ((algebraMap k⟦X⟧ _).comp (Subring.subtype _)).codRestrict O
    fun r => Subring.mem_comap.1 r.2,
    (C : k →+* k⟦X⟧).codRestrict _ fun a => Polynomial.coe_C a ▸ m _, ⟨_, m Polynomial.X⟩, rfl, rfl, Polynomial.coe_X,
    (congrArg _ (Subtype.ext (h1 _).symm)).trans ((h2 _).symm.trans (by simp)), fun r a b => ?_⟩
  obtain ⟨p, hp⟩ := (isUnit_iff_constantCoeff.2 a).exists_right_inv
  obtain ⟨q, hq⟩ := (isUnit_of_map_unit _ _ b).exists_left_inv
  have : (q : FractionRing k⟦X⟧) = algebraMap _ _ p :=
    left_inv_eq_right_inv (a := algebraMap k⟦X⟧ _ r.1) (congrArg Subtype.val hq) (by rw [← map_mul, hp, map_one])
  exact IsUnit.of_mul_eq_one ⟨p, Subring.mem_comap.2 (this ▸ q.2)⟩ (Subtype.ext hp)
theorem exists_path_to_identity {B k₀ k₁ : Type} [CommRing B] [CommRing k₀] [CommRing k₁] (c : R →+* B) (e₀ : B →+* k₀) (e₁ : B →+* k₁) {s : B}
    (h0 : e₀ s = 0) (h1 : e₁ s = 1) (hu : ∀ r, IsUnit (e₀ r) → IsUnit (e₁ r) → IsUnit r) (h2 : IsUnit (2 : R)) (hg : g ∈ G H Λ ⊤) :
    ∃ p ∈ G H Λ (⊤ : Subring B), e₀.mapMatrix p = 1 ∧ e₁.mapMatrix p = (e₁.comp c).mapMatrix g := by
  have t2 : IsUnit (2 : B) := map_ofNat c 2 ▸ h2.map c
  let M : Submonoid (SquareMatrix n R) := ⟨⟨{g | ∃ p ∈ G H Λ (⊤ : Subring B), e₀.mapMatrix p = 1 ∧ e₁.mapMatrix p = (e₁.comp c).mapMatrix g},
    fun ⟨_, a, b, d⟩ ⟨_, a', b', d'⟩ => ⟨_, mul_mem a a', by rw [map_mul, b, b', one_mul], by rw [map_mul, map_mul, d, d']⟩⟩,
    1, one_mem _, map_one _, by rw [map_one, map_one]⟩
  refine (sup_le (add_bound_le_pow fun ν u _ _ => ?_) (unipotentSubmonoid_le fun i a b z _ => ⟨_, rootElt_mem_G a b (a := s * c z) trivial, ?_, ?_⟩) : _ ≤ M) hg
  · obtain ⟨v, hVSpec⟩ := hu (1 + s * (c u - 1)) (by simp [h0]) (by simpa [h1] using (u.isUnit.map c).map e₁)
    exact ⟨_, T_le_G (torusElt_mem_T ν (u := v) trivial trivial), by rw [mapMatrix_tensorPow, ← tensorPow_one (H := H) ν]; exact congrArg _ (Units.ext (by simp [hVSpec, h0])),
      by rw [mapMatrix_tensorPow, mapMatrix_tensorPow]; exact congrArg _ (Units.ext (by simp [hVSpec, h1]))⟩
  · rw [mapMatrix_root _ t2, map_mul, h0, zero_mul, rootElt_zero]
  · rw [mapMatrix_root _ t2, mapMatrix_root _ h2, map_mul, h1, one_mul]; rfl
section
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem mapMatrix_mulVec_comp2 (g : SquareMatrix n R) (y : Vec2 n R) : φ.mapMatrix g *ᵥ (φ ∘ y) = φ ∘ (g *ᵥ y) := funext fun i => (φ.map_mulVec g y i).symm
theorem map_mem_weightSpace (a : y ∈ supportedOn2 H R S) : φ ∘ y ∈ supportedOn2 H R' S := fun i b => by simp [a i b]
theorem mem_weightSpace_of_injective (i : Function.Injective φ) (a : φ ∘ y ∈ supportedOn2 H R' S) : y ∈ supportedOn2 H R S := fun j b => i ((a j b).trans (map_zero φ).symm)
theorem ad_map_ringHom (y : Vec2 n R) : φ.mapMatrix (ad H.L R y) = ad H.L R' (φ ∘ y) := by ext; simp [ad, Matrix.sum_apply]
theorem mapMatrix_mem_taggedSlotIndex (a : g ∈ TaggedSlotIndex H R S) : φ.mapMatrix g ∈ TaggedSlotIndex H R' S := fun i j b => by simp [a i j b]
theorem mem_rootSpace_of_injective (i : Function.Injective φ) (a : φ.mapMatrix g ∈ TaggedSlotIndex H R' S) : g ∈ TaggedSlotIndex H R S :=
  fun p q b => i ((a p q b).trans (map_zero φ).symm)
variable (H) in
def ConjugatesIntoZeroBlock (k g : SquareMatrix n R) : Prop := ∃ k', k * k' = 1 ∧ k * g * k' ∈ TaggedSlotIndex H R (natSmulCancels (l := l) 1)
theorem ConjugatesIntoZeroBlock.map (a : ConjugatesIntoZeroBlock H t g) : ConjugatesIntoZeroBlock H (φ.mapMatrix t) (φ.mapMatrix g) :=
  let ⟨k, b, c⟩ := a; ⟨φ.mapMatrix k, by rw [← map_mul, b, map_one], by rw [← map_mul, ← map_mul]; exact mapMatrix_mem_taggedSlotIndex φ c⟩
theorem ConjugatesIntoZeroBlock.comap2 (i : Function.Injective φ) (e : t * u = 1) (a : ConjugatesIntoZeroBlock H (φ.mapMatrix t) (φ.mapMatrix g)) : ConjugatesIntoZeroBlock H t g :=
  let ⟨k, b, c⟩ := a
  ⟨u, e, mem_rootSpace_of_injective φ i (by rwa [map_mul, map_mul, right_inv_eq_right_inv (by rw [← map_mul, e, map_one] : _ * φ.mapMatrix u = 1) b])⟩
end
theorem IsGoodRing.main_statement_of_theta_inputs [IsLocalRing R] (γ : IsGoodRing H R) (δ : AdmissibleRing H R) (hg : g ∈ G H Λ ⊤) (e : g ∈ TaggedSlotIndex H R (natSmulCancels (l := l) 1)) : ∃ t ∈ T H ⊤, ∃ u ∈ Upper H Λ ⊤ 1, g = t * u := by
  obtain ⟨u, a, v, b, m, c, rfl⟩ := γ.bigCell_decomposition_of_unit_lead δ hg (isUnit_lead (γ.G_le_units hg).choose_spec.2.1 (Or.inr (mem_stabilizers_of_nonneg_graded e).2))
  replace c := SecondAuxIndex.mem_torus_of_mem_centralizer_group (SecondAuxIndex.ones_coweight_regular γ.standard_statement) c
  obtain ⟨v', v1, v2, -⟩ := γ.exists_inv_mem b
  obtain ⟨m', m1, hLiftRelation, -⟩ := T_le_units c
  have := mul_mem_graded_of_add_mem e (mul_mem_graded_of_add_mem (γ.upper_mem_nonneg_graded v1) (T_le_heightSubmodule (natSmulCancels (l := l) 1) m1).2 fun _ a _ b => add_mem a b) fun _ a _ b => add_mem a b
  rw [mul_assoc u, mul_assoc u, SecondAuxIndex.mul_inv_pair hLiftRelation v2, mul_one] at this
  exact ⟨m, c, v, b, by rw [γ.upper_eq_one_of_nonpos_graded a (by rwa [neg_neg]), one_mul]⟩
theorem TaggedIndex.unipotent_reduces_to_cartan (γ : TaggedIndex H R) (hd : ad H.L R h = diagonal d) (h0 : h ∈ supportedOn2 H R {0}) (hy : y - h ∈ supportedOn2 H R (affineLineGrading Λ ρ 0)) :
    ∃ u ∈ Upper H Λ ⊤ ρ, ∃ z ∈ supportedOn2 H R (affineLineGrading Λ ρ 0), (∀ a, IsUnit (d a) → z a = 0) ∧ u *ᵥ y = h + z := by
  have : ∀ k, ∃ u ∈ Upper H Λ ⊤ ρ, ∃ z ∈ supportedOn2 H R (affineLineGrading Λ ρ 0), (∀ a, IsUnit (d a) → z a = 0) ∧ u *ᵥ y - (h + z) ∈ supportedOn2 H R (affineLineGrading Λ ρ k) := fun k => by
    induction k with
    | zero => exact ⟨1, one_mem _, 0, zero_mem _, fun _ _ => rfl, by rwa [one_mulVec, add_zero]⟩
    | succ k ih =>
      obtain ⟨u, u1, z, hZMem, hZSpec, hLeMul3⟩ := ih
      obtain ⟨w, hw⟩ : ∃ w, u *ᵥ y = h + z + w := ⟨_, (add_sub_cancel _ _).symm⟩
      rw [hw, add_sub_cancel_left] at hLeMul3
      have hWMemGradeZero : w ∈ supportedOn2 H R (affineLineGrading Λ ρ 0) := fun a b => hLeMul3 a fun c => b ⟨c.1, (Int.natCast_nonneg k).trans_lt c.2⟩
      have e0 : (fun a => Ring.inverse (d a) * w a) ∈ supportedOn2 H R (affineLineGrading Λ ρ k) := fun a b => mul_eq_zero_of_right _ (hLeMul3 a b)
      obtain ⟨t, t1, t2⟩ := γ.exists_upper_lifting_ad e0
      refine ⟨_, mul_mem t1 u1, z + (w - diagonal d *ᵥ fun a => Ring.inverse (d a) * w a), fun a b => by simp [mulVec_diagonal, hZMem a b, hWMemGradeZero a b],
        fun a b => by simp [mulVec_diagonal, hZSpec a b, Ring.mul_inverse_cancel_left _ _ b], ?_⟩
      convert add_mem (mulVec_mem_supportedOn_of_graded t2 h0 (by rintro v a _ rfl; rwa [add_zero])) (mulVec_mem_supportedOn_of_graded (add_mem (mem_affineLineGrading_of_le t2 k.le_succ) (ad_mem_graded_of_support e0)) (add_mem hZMem hWMemGradeZero) fun v a z b =>
        (⟨add_mem a.1 b.1, by have := a.2; have := b.2; rw [add_dotProduct]; push_cast; omega⟩ : _ ∈ affineLineGrading Λ ρ (k + 1))) using 1
      rw [← mulVec_mulVec, hw, sub_add_cancel, sub_mulVec _ (ad _ _ _), ad_mul_vec_antisymm, hd]
      simp only [sub_mulVec, one_mulVec, mulVec_add]; abel
  obtain ⟨k, hk⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ ρ).toNat
  obtain ⟨u, a, z, b, c, e⟩ := this k
  exact ⟨u, a, z, b, c, sub_eq_zero.1 (funext fun b => e b fun c => by have := c.2; have := hk b; omega)⟩
theorem TaggedIndex.unipotent_commute_with_torus {k : Type} [Field k] (γ : TaggedIndex H k) {t u : SquareMatrix n k} (ht : t ∈ T H ⊤) (hu : u ∈ Upper H Λ ⊤ ρ) :
    ∃ v ∈ Upper H Λ ⊤ ρ, ∃ u' ∈ Upper H Λ ⊤ ρ, v * (t * u) = t * u' * v ∧ t * u' = u' * t := by
  obtain ⟨t', t1, t2, hLiftRelation2⟩ := T_le_units ht
  obtain ⟨z, -, rfl⟩ := SecondAuxIndex.mem_torus_iff.1 t1
  let Λ' : AuxVar2 l := Λ ⊓ (AddMonoidHom.mk' (fun v => Additive.ofMul (SecondAuxIndex.selectCoordinateBlock z v)) fun a b => congrArg _ (SecondAuxIndex.selectCoordinateBlock_add z a b)).ker
  have cm : ∀ e ∈ Upper H Λ' ⊤ ρ, t * e = e * t := fun e a => by
    have : SecondAuxIndex.torusElement2 H z * e = e * SecondAuxIndex.torusElement2 H z := Matrix.ext fun p q => by
      rw [SecondAuxIndex.torusElement2, diagonal_mul, mul_diagonal, mul_comm]
      exact (em (H.wt p - H.wt q ∈ Λ')).elim (fun c => by rw [← sub_add_cancel (H.wt p) (H.wt q), SecondAuxIndex.selectCoordinateBlock_add, show SecondAuxIndex.selectCoordinateBlock z _ = 1 from c.2, one_mul])
        fun c => by rw [(γ.G_le_heightSubmodule (upper_le_G a)).2 p q c, zero_mul, zero_mul]
    rw [← mul_one (t * e), ← hLiftRelation2, mul_assoc, ← mul_assoc e, ← this, ← mul_assoc, ← mul_assoc, t2, one_mul]
  have le : Upper H Λ' (⊤ : Subring k) ρ ≤ Upper H Λ ⊤ ρ := U_mono fun _ _ a => ⟨a.1.1, a.2⟩
  have : ∀ j, ∃ v ∈ Upper H Λ ⊤ ρ, ∃ u₁ ∈ Upper H Λ ⊤ ρ, ∃ u₀ ∈ Upper H Λ' ⊤ ρ, v * (t * u) = t * u₁ * v ∧ u₁ - u₀ ∈ TaggedSlotIndex H k (affineLineGrading Λ ρ j) := fun j => by
    induction j with
    | zero => exact ⟨1, one_mem _, u, hu, 1, one_mem _, by simp, (γ.mem_upper_iff.1 hu).2⟩
    | succ j ih =>
      obtain ⟨v, v1, p, p1, q, hQMem, e, f⟩ := ih
      have L : ∀ {a b y}, b ∈ Upper H Λ ⊤ ρ → y ∈ supportedOn2 H k (affineLineGrading Λ ρ j) → a - 1 - ad H.L k y ∈ TaggedSlotIndex H k (affineLineGrading Λ ρ (j + 1)) →
          a * b - b - ad H.L k y ∈ TaggedSlotIndex H k (affineLineGrading Λ ρ (j + 1)) ∧ b * a - b - ad H.L k y ∈ TaggedSlotIndex H k (affineLineGrading Λ ρ (j + 1)) := fun {a b y} h1 h2 h3 => by
        have h4 := add_mem (mem_affineLineGrading_of_le h3 j.le_succ) (ad_mem_graded_of_support h2)
        exact ⟨by convert add_mem h3 (mem_affineLineGrading_of_le (mul_mem_affineLineGrading (SecondAuxIndex.lattice_add_mem2 Λ) h4 (γ.mem_upper_iff.1 h1).2) (by omega)) using 1; noncomm_ring,
          by convert add_mem h3 (mem_affineLineGrading_of_le (mul_mem_affineLineGrading (SecondAuxIndex.lattice_add_mem2 Λ) (γ.mem_upper_iff.1 h1).2 h4) (by omega)) using 1; noncomm_ring⟩
      obtain ⟨q', hQInvMem, hQMulInv, hQInvMul⟩ := γ.exists_inv_mem (le hQMem)
      obtain ⟨y, hYMem, y2⟩ := exists_ad_approx_of_automorphism γ (M := q' * p - 1) (by rw [add_sub_cancel]; exact (γ.mem_upper_iff.1 (mul_mem hQInvMem p1)).1) (by
        convert add_mem f (mem_affineLineGrading_of_le (mul_mem_affineLineGrading (SecondAuxIndex.lattice_add_mem2 Λ) (γ.mem_upper_iff.1 hQInvMem).2 f) (by omega)) using 1
        rw [sub_mul, one_mul, add_sub_cancel, mul_sub, hQInvMul])
      replace hYMem : y ∈ supportedOn2 H k (affineLineGrading Λ ρ j) := fun _ => γ.apply_eq_zero_of_ad_mem hYMem
      obtain ⟨y₀, a1, a2, a3⟩ := exists_projection_supportedOn (H := H) Λ' y
      obtain ⟨r, r1, r2⟩ := γ.exists_upper_lifting_ad (Λ := Λ') (ν := ρ) (k := j) (y := y₀) fun a b =>
        (em (H.wt a ∈ Λ')).elim (fun c => a3 _ hYMem a fun s => b ⟨c, s.2⟩) (a1 a)
      have hScaledDiffMem : (fun a => ((SecondAuxIndex.selectCoordinateBlock z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) ∈ supportedOn2 H k (affineLineGrading Λ ρ j) := fun a b =>
        mul_eq_zero_of_right _ (sub_mem (a3 _ hYMem) hYMem a b)
      have hMulVecScaledDiff : SecondAuxIndex.torusElement2 H z *ᵥ (fun a => ((SecondAuxIndex.selectCoordinateBlock z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) =
          (fun a => ((SecondAuxIndex.selectCoordinateBlock z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) + (y₀ - y) := funext fun a => by
        rw [SecondAuxIndex.torusElement2, mulVec_diagonal, Pi.add_apply, ← sub_eq_iff_eq_add', ← sub_one_mul]
        by_cases c : (y₀ - y) a = 0
        · rw [c, mul_zero, mul_zero]
        exact mul_inv_cancel_left₀ (fun s => c (a2 a (not_not.2 ⟨by_contra fun b => c (sub_mem (a3 _ hYMem) hYMem a fun s => b s.1),
          (Units.ext (sub_eq_zero.1 s) : SecondAuxIndex.selectCoordinateBlock z _ = 1)⟩))) _
      generalize (fun a => ((SecondAuxIndex.selectCoordinateBlock z (H.wt a) : k) - 1)⁻¹ * (y₀ - y) a) = η at hScaledDiffMem hMulVecScaledDiff
      obtain ⟨s, s1, s2⟩ := γ.exists_upper_lifting_ad hScaledDiffMem
      obtain ⟨s', hSInvMem, -, hSInvMul⟩ := γ.exists_inv_mem s1
      have hProductBound := γ.norm2 (Λ' := ⊥) (by simp) (T_le_G t1) (T_le_G ht) hLiftRelation2 s1
      have n1 := mul_mem (mul_mem hProductBound p1) hSInvMem
      refine ⟨_, mul_mem s1 v1, _, n1, _, mul_mem hQMem r1, by
        simp only [mul_assoc, e, ← mul_assoc s', hSInvMul, ← mul_assoc t (SecondAuxIndex.torusElement2 H z), t2, one_mul], ?_⟩
      convert sub_mem (add_mem (sub_mem (L (a := SecondAuxIndex.torusElement2 H z * s * t) p1 (add_mem hScaledDiffMem (sub_mem (a3 _ hYMem) hYMem)) ?_).1 (L n1 hScaledDiffMem s2).2) (L (le hQMem) hYMem y2).2)
        (L (le hQMem) (a3 _ hYMem) (mem_of_subset2 r2 fun _ a => ⟨a.1.1, a.2⟩)).2 using 1
      · rw [mul_assoc _ s', hSInvMul, mul_one, ← mul_assoc q, hQMulInv, one_mul, ad_add, ad_sub]; abel
      rw [← hMulVecScaledDiff, (SecondAuxIndex.torusElement_isHomogeneous z).ad_mulVec_eq_conj hLiftRelation2, ← hLiftRelation2, ← sub_mul, ← sub_mul, ← mul_sub_one, ← mul_sub]
      exact mul_mem_graded_of_add_mem (mul_mem_graded_of_add_mem (T_le_heightSubmodule ⊥ t1).2 s2 (by rintro _ rfl v a; rwa [zero_add])) (T_le_heightSubmodule ⊥ ht).2 (by rintro v a _ rfl; rwa [add_zero])
  obtain ⟨j, hj⟩ := Finite.exists_le fun p : Fin n × Fin n => ((H.wt p.1 - H.wt p.2) ⬝ᵥ ρ).toNat
  obtain ⟨v, a, p, b, q, c, e, f⟩ := this j
  obtain rfl : p = q := sub_eq_zero.1 (Matrix.ext fun a b => f a b fun c => c.2.not_ge (Int.toNat_le.1 (hj (a, b))))
  exact ⟨v, a, p, b, e, cm p c⟩
theorem TaggedIndex.mem_normalizer2 [Nontrivial R] (γ : TaggedIndex H R) (h : g ∈ weylNormalizerSubmonoid H R Λ) : g ∈ N H Λ ⊤ :=
  let ⟨a, _, b, _⟩ := h; ⟨a, fun j hj => let ⟨i, e, _⟩ := b.ex γ a j; ⟨i, b.mapVector hj e⟩⟩

end PureShimura2.FiniteGrowthAlgebra
