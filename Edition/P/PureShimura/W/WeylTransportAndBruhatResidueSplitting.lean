/- Reading edition
Shows ring maps preserve torus and unipotent subgroups, proves uniqueness of lower torus
upper factorizations, relates cocharacters through Weyl elements, and decomposes group
elements over local rings into unipotent, Weyl and residually trivial parts.
-/

import P.PureShimura.M.MonomialRepresentativesOfWeylElements
import P.PureShimura.L.LeviDecompositionAndUniformizerCosets
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R]
open SecondAuxIndex (WittMultiIndex IntLatticeAut AdmissibleRing IsRegularCoweight)
variable {ν ν' nuThird μ ρ : Fin l → ℤ} {Λ Λ' : AuxVar2 l} {g g' : SquareMatrix n R}

section
variable {R' : Type} [CommRing R'] (φ : R →+* R')
theorem map_mem_unipotent (h2 : IsUnit (2 : R)) {Ψ} (h : g ∈ U H ⊤ Ψ) : φ.mapMatrix g ∈ U H ⊤ Ψ :=
  (unipotentSubmonoid_le fun i a b c _ => Submonoid.mem_comap.2 (mapMatrix_root φ h2 i c ▸ rootElt_mem_U a b trivial) : _ ≤ (U H ⊤ Ψ).comap φ.mapMatrix) h
theorem map_mem_torus (h : g ∈ T H ⊤) : φ.mapMatrix g ∈ T H ⊤ :=
  (add_bound_le_pow fun ν u _ _ => Submonoid.mem_comap.2 (mapMatrix_tensorPow φ ν u ▸ torusElt_mem_T ν trivial trivial) : _ ≤ (T H ⊤).comap φ.mapMatrix) h
theorem mapMatrix_unipotentProduct (h2 : IsUnit (2 : R)) (s) (a : Vec2 n R) : φ.mapMatrix (F H s a) = F H s fun i => φ (a i) := by
  rw [F, map_list_prod, List.map_map]; exact congrArg (fun f => (s.map f).prod) (funext fun i => mapMatrix_root _ h2 i _)
theorem IsGoodRing.upper_mem_of_kernel_generators (γ : IsGoodRing H R) {M : Submonoid (SquareMatrix n R)} (hx : ∀ i, H.wt i ∈ Λ → 0 < H.wt i ⬝ᵥ ρ → ∀ a, φ a = 0 → x H i a ∈ M)
    (hg : g ∈ Upper H Λ ⊤ ρ) (h1 : φ.mapMatrix g = 1) : g ∈ M := by
  classical
  have nd := (Finset.univ.filter fun i => H.wt i ∈ affineLineGrading Λ ρ 0).nodup_toList
  have hs : ∀ i, i ∈ (Finset.univ.filter fun i => H.wt i ∈ affineLineGrading Λ ρ 0).toList ↔ H.wt i ∈ affineLineGrading Λ ρ 0 := by simp
  obtain ⟨a, ⟨a1, rfl⟩, -⟩ := γ.change_support_weight_bound (SecondAuxIndex.lattice_add_mem2 Λ) nd hs (γ.mem_upper_iff.1 hg)
  have := ((γ.map φ).change_support_weight_bound (SecondAuxIndex.lattice_add_mem2 Λ) nd hs (one_mem _)).unique (y₁ := fun i => φ (a i)) (y₂ := 0)
    ⟨fun i b => by simp [a1 i b], h1.symm.trans (mapMatrix_unipotentProduct φ γ.two _ a)⟩ ⟨fun _ _ => rfl, by simp [F, rootElt_zero]⟩
  exact SecondAuxIndex.ordered_product_mem fun i b => hx i ((hs i).1 b).1 ((hs i).1 b).2 _ (congrFun this i)
end
theorem TaggedIndex.upper_eq_one_of_nonpos_graded (γ : TaggedIndex H R) (hg : g ∈ Upper H Λ ⊤ ρ) (h : g ∈ TaggedSlotIndex H R (natSmulCancels (-ρ))) : g = 1 :=
  sub_eq_zero.1 (eq_zero_of_mem_disjoint (γ.mem_upper_iff.1 hg).2 (sub_mem h (diagonal_mem_graded (zero_mem (natSmulCancels (-ρ))) _)) fun v a b => by
    have : 0 ≤ v ⬝ᵥ -ρ := b
    have := a.2
    rw [dotProduct_neg] at *; omega)
theorem TaggedIndex.eq_one_of_lower_torus_upper (γ : TaggedIndex H R) {u t v : SquareMatrix n R} (hu : u ∈ Upper H Λ ⊤ (-ρ)) (ht : t ∈ T H ⊤) (hWitness : v ∈ Upper H Λ ⊤ ρ) (e : u * t * v = 1) :
    u = 1 ∧ t = 1 ∧ v = 1 := by
  obtain ⟨v', v1, v2, -⟩ := γ.exists_inv_mem hWitness
  have e1 : u * t = v' := by rw [← mul_one (u * t), ← v2, ← mul_assoc, e, one_mul]
  obtain rfl := γ.upper_eq_one_of_nonpos_graded v1 (e1 ▸ mul_mem_graded_of_add_mem (γ.upper_mem_nonneg_graded hu) (T_le_heightSubmodule (natSmulCancels (-ρ)) ht).2 fun _ a _ b => add_mem a b)
  obtain ⟨t', t1, t2, -⟩ := T_le_units ht
  obtain rfl := γ.upper_eq_one_of_nonpos_graded hu (left_inv_eq_right_inv e1 t2 ▸ (T_le_heightSubmodule _ t1).2)
  exact ⟨rfl, by rwa [one_mul] at e1, by rwa [mul_one] at v2⟩
variable (H Λ) in
def HasBoundedDuplicationModel (ν ν' : Fin l → ℤ) : Prop := ∃ ω ∈ weylSubmonoid H Λ, ∀ v, ω v ⬝ᵥ ν' = v ⬝ᵥ ν
theorem HasBoundedDuplicationModel.symm (h : HasBoundedDuplicationModel H Λ ν ν') : HasBoundedDuplicationModel H Λ ν' ν :=
  let ⟨_, a, b⟩ := h; let ⟨ω, c, d, _⟩ := weylMonoid_le_invertible a; ⟨ω, c, fun v => (b _).symm.trans (congrArg (· ⬝ᵥ ν') (LinearMap.congr_fun d v))⟩
theorem HasBoundedDuplicationModel.trans (h : HasBoundedDuplicationModel H Λ ν ν') (h' : HasBoundedDuplicationModel H Λ ν' nuThird) : HasBoundedDuplicationModel H Λ ν nuThird :=
  let ⟨_, a, b⟩ := h; let ⟨_, c, d⟩ := h'; ⟨_, mul_mem c a, fun v => (d _).trans (b v)⟩
theorem weylSubmonoid_mono (h : Λ ≤ Λ') : weylSubmonoid H Λ ≤ weylSubmonoid H Λ' := Submonoid.closure_mono fun _ ⟨i, j, m, ν, c, s, e⟩ => ⟨i, j, m, ν, c, h s, e⟩
theorem exists_dual_vector2 (ω : IntLatticeEnd l) (ν) : ∃ ν', ∀ v, ω v ⬝ᵥ ν = v ⬝ᵥ ν' := ⟨fun k => ω (Pi.single k 1) ⬝ᵥ ν, fun v => by
  conv_lhs => rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_dotProduct, smul_eq_mul]⟩
theorem Std.hermitianDomain2 (σ : Std H) (Λ ρ ν) : ∃ ν', HasBoundedDuplicationModel H Λ ν' ν ∧ ∀ v, SlotIndex H ρ Λ v → 0 ≤ v ⬝ᵥ ν' :=
  let ⟨ω, a, b⟩ := σ.mem_transporter_of_generators Λ ρ ν; let ⟨ν', c⟩ := exists_dual_vector2 ω ν; ⟨ν', ⟨ω, a, c⟩, fun v p => c v ▸ b v p⟩
theorem Std.weight_pairing_transfer (σ : Std H) (h : HasBoundedDuplicationModel H Λ ν ν') {p : ℤ → Prop} (e : ∀ i, p (H.wt i ⬝ᵥ ν')) (i) : p (H.wt i ⬝ᵥ ν) := by
  obtain ⟨ω, a, b⟩ := h
  obtain ⟨j, f⟩ := (σ.weyl_preserves_weights_and_lattice a).1 _ ⟨i, rfl⟩
  rw [← b, ← f]; exact e j
theorem Std.weylConjugate_restrict (σ : Std H) {μ μ'} (m : ∀ i, H.wt i ⬝ᵥ μ ≤ 1) (m' : ∀ i, H.wt i ⬝ᵥ μ' ≤ 1) (h : HasBoundedDuplicationModel H Λ (ν - μ) (ν - μ')) :
    HasBoundedDuplicationModel H (hPrimeCase Λ ν) μ μ' := by
  obtain ⟨ρ, r1, r2, -⟩ := σ.refine ν
  have k : ∀ {μ}, (∀ i, H.wt i ⬝ᵥ μ ≤ 1) → ∃ η, HasBoundedDuplicationModel H (hPrimeCase Λ ν) η μ ∧ HasBoundedDuplicationModel H Λ (ν - η) (ν - μ) ∧ ∀ v, SlotIndex H ρ Λ v → 0 ≤ v ⬝ᵥ (ν - η) := fun {μ} m => by
    obtain ⟨ω, a, b⟩ := σ.mem_transporter_of_generators (hPrimeCase Λ ν) ρ (-μ)
    obtain ⟨η, c⟩ := exists_dual_vector2 ω μ
    refine ⟨η, ⟨ω, a, c⟩, ⟨ω, weylSubmonoid_mono inf_le_left a, fun v => ?_⟩, ?_⟩
    · rw [dotProduct_sub, dotProduct_sub, c, sub_eq_zero.1 ((sub_dotProduct _ _ _).symm.trans (SecondAuxIndex.mem_kernel_lattice_iff.1 ((σ.weyl_preserves_weights_and_lattice a).2 v)).2)]
    rintro _ ⟨⟨i, rfl⟩, p, q⟩
    have := fun z => b _ ⟨⟨i, rfl⟩, SecondAuxIndex.mem_kernel_lattice_iff.2 ⟨p, z⟩, q⟩
    have := r2 i q
    have := σ.weight_pairing_transfer (p := (· ≤ 1)) ⟨ω, a, c⟩ m i
    simp only [dotProduct_neg, dotProduct_sub, c] at *
    omega
  obtain ⟨η, a1, a2, a3⟩ := k m
  obtain ⟨η', hEtaSpec, hTagCapacity, hEtaAux⟩ := k m'
  obtain ⟨ω, c, d⟩ := a2.trans (h.trans hTagCapacity.symm)
  obtain rfl := sub_right_injective (σ.eq_of_weyl_pairing (fun a b _ => r1 a b) a3 hEtaAux c d)
  exact a1.symm.trans hEtaSpec
theorem IsGoodRing.exists_weyl_rep_conj_torusElt {A : Subring R} (γ : IsGoodRing H A) (h : HasBoundedDuplicationModel H Λ ν ν') : ∃ s ∈ G H Λ A, ∀ u, s * H.scale2 ν u = H.scale2 ν' u * s := by
  obtain ⟨ω, a, b⟩ := h
  obtain ⟨s, s1, w, s2, rfl⟩ := γ.exists_monomial_of_lattice a
  exact ⟨_, SecondAuxIndex.map_mem_G2 γ.two s1, (monomial_map A.subtype s2).scale2 b⟩

variable (γ : IsGoodRing H R) (δ : AdmissibleRing H R)
include γ δ
theorem IsGoodRing.nsmul_eq_zero_of_mem_kernel {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] {M : Submonoid (SquareMatrix n R)}
    (hx : ∀ i, H.wt i ≠ 0 → H.wt i ∈ Λ → ∀ a, φ a = 0 → x H i a ∈ M) (ht : ∀ t ∈ T H ⊤, φ.mapMatrix t = 1 → t ∈ M)
    (hg : g ∈ G H Λ ⊤) (h1 : φ.mapMatrix g = 1) : g ∈ M := by
  obtain ⟨g', g1, g2, -⟩ := γ.G_le_units hg
  obtain ⟨u, a, t, b, v, c, rfl⟩ := γ.leadingCoefficientSpace δ φ (fun a b => SecondAuxIndex.ones_coweight_regular (Λ := ⊤) γ.standard_statement a b trivial) (γ.G_le_heightSubmodule hg).1 g2 (γ.G_le_heightSubmodule hg).2 (γ.G_le_heightSubmodule g1).2 h1
  obtain ⟨e1, e2, hMapEq⟩ := (γ.map φ).eq_one_of_lower_torus_upper (map_mem_unipotent φ γ.two a) (map_mem_torus φ b) (map_mem_unipotent φ γ.two c) (by rwa [← map_mul, ← map_mul])
  exact mul_mem (mul_mem (γ.upper_mem_of_kernel_generators φ (fun i p q => hx i (SecondAuxIndex.wt_ne_zero_of_dotProduct_ne_zero q.ne') p) a e1) (ht t b e2))
    (γ.upper_mem_of_kernel_generators φ (fun i p q => hx i (SecondAuxIndex.wt_ne_zero_of_dotProduct_ne_zero q.ne') p) c hMapEq)
theorem IsGoodRing.weylGroup_map_surjective {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] (sj : Function.Surjective φ) :
    weylNormalizerSubmonoid H R' Λ ≤ (weylNormalizerSubmonoid H R Λ).map φ.mapMatrix := by
  rintro g ⟨a, w, b, c⟩
  obtain ⟨s, s1, w', s2, hWEq⟩ := γ.exists_monomial_of_lattice c
  obtain rfl : w' = w := AddEquiv.ext (LinearMap.congr_fun hWEq)
  obtain ⟨t, ht, rfl⟩ := (δ.map φ).exists_torus_eq_mul_of_same_weyl ((γ.map φ).map (Subring.topEquiv (R := R')).symm.toRingHom).two a (map_mem_group φ γ.two s1) b (monomial_map φ s2)
  exact mul_mem ⟨s, ⟨s1, _, s2, c⟩, rfl⟩ (Submonoid.monotone_map torus_le_monomialSubmonoid (torus_le_map φ sj ht))
theorem IsGoodRing.exists_bruhat_residue_decomposition [IsLocalRing R] (hμ : IsRegularCoweight H Λ μ) (hν : IsRegularCoweight H Λ ν) (hg : g ∈ G H Λ ⊤) : ∃ u ∈ Upper H Λ ⊤ μ, ∃ s ∈ weylNormalizerSubmonoid H R Λ, ∃ y ∈ G H Λ ⊤,
    ∃ v ∈ Upper H Λ ⊤ ν, (IsLocalRing.residue R).mapMatrix y = 1 ∧ g = u * s * y * v := by
  have sj := IsLocalRing.residue_surjective (R := R)
  obtain ⟨u, u1, s, s1, v, v1, e⟩ := (γ.map (IsLocalRing.residue R)).bruhat_decomposition hμ hν (map_mem_group (IsLocalRing.residue R) γ.two hg)
  replace u1 := unipotent_le_map _ γ.two sj u1
  replace v1 := unipotent_le_map _ γ.two sj v1
  replace s1 := γ.weylGroup_map_surjective δ _ sj s1
  obtain ⟨u, u1, rfl⟩ := u1
  obtain ⟨v, v1, rfl⟩ := v1
  obtain ⟨s, s1, rfl⟩ := s1
  obtain ⟨t, t1, t2, hTEq⟩ := γ.G_le_units (mul_mem (upper_le_G u1) s1.1)
  obtain ⟨v', v2, v3, hVEq⟩ := γ.G_le_units (upper_le_G v1)
  refine ⟨u, u1, s, s1, _, mul_mem (mul_mem t1 hg) v2, v, v1, ?_, by rw [mul_assoc, mul_assoc _ v', hVEq, mul_one, ← mul_assoc, t2, one_mul]⟩
  rw [map_mul, map_mul, e]; simp only [← map_mul]; rw [← mul_assoc, hTEq, one_mul, v3, map_one]

end PureShimura2.FiniteGrowthAlgebra
