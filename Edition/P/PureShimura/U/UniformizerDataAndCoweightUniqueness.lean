/- Reading edition
Packages a uniformizer with valuation-style factorization of units, shows opposite upper
subgroups meet trivially, Levi conjugation preserves them, and dominant coweights
representing equal double cosets coincide.
-/

import P.PureShimura.L.LeviDecompositionAndUniformizerCosets
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R] {Λ : AuxVar2 l} {A : Subring R} {Ψ PsiSub : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : SquareMatrix n R}

open IsLocalRing
variable {K : Type} [Field K] {O : ValuationSubring K} {ϖ : Kˣ}
variable (O ϖ) in
structure IsUniformizer2 : Prop where
  mem : ϖ.1 ∈ O.toSubring
  pow : ∀ r : ℤ, (ϖ ^ r).1 ∈ O.toSubring ↔ 0 ≤ r
  fac : ∀ a : Kˣ, ∃ r : ℤ, ∃ ε ∈ O.toSubring.toSubmonoid.units, a = ϖ ^ r * ε
theorem isUniformizer_of_dvr (d : IsDVRWithUniformizer O ϖ) : IsUniformizer2 O ϖ := by
  obtain ⟨uniformizer, h, e⟩ := d
  have nu : ¬IsUnit (⟨ϖ.1, h⟩ : O) := (mem_maximalIdeal _).1 (e ▸ Ideal.mem_span_singleton_self _)
  have f : ∀ a : Kˣ, a.1 ∈ O → ∃ r : ℤ, ∃ ε ∈ O.toSubring.toSubmonoid.units, a = ϖ ^ r * ε := fun a ha => by
    obtain ⟨r, b, b1, b2⟩ := WfDvdMonoid.max_power_factor' (a₀ := (⟨a.1, ha⟩ : O)) (fun z => a.ne_zero (congrArg Subtype.val z)) nu
    obtain ⟨ε, rfl⟩ := notMem_maximalIdeal.1 (show b ∉ maximalIdeal O by rw [e, Ideal.mem_span_singleton]; exact b1)
    exact ⟨r, Units.map O.subtype.toMonoidHom ε, ⟨ε.1.2, ε⁻¹.1.2⟩, Units.ext (by simpa using congrArg Subtype.val b2)⟩
  refine ⟨h, fun r => zpow_mem_iff_nonneg (A := O.toSubring) h fun z => nu (IsUnit.of_mul_eq_one ⟨_, z⟩ (Subtype.ext ϖ.mul_inv)),
    fun a => (O.mem_or_inv_mem a.1).elim (f a) fun ha => ?_⟩
  obtain ⟨r, ε, p, q⟩ := f a⁻¹ (by rwa [Units.val_inv_eq_inv_val])
  exact ⟨-r, ε⁻¹, inv_mem p, by rw [_root_.zpow_neg, ← mul_inv, ← q, inv_inv]⟩
theorem IsUniformizer2.bound (φ : IsUniformizer2 O ϖ) (g : SquareMatrix n K) : ∃ B : ℤ, ∀ a b, ((ϖ ^ B).1 • g) a b ∈ O.toSubring := by
  have : ∀ z : K, ∃ r : ℤ, ∀ B, r ≤ B → (ϖ ^ B).1 * z ∈ O.toSubring := fun z => by
    by_cases h : z = 0
    · exact ⟨0, fun _ _ => by rw [h, mul_zero]; exact zero_mem _⟩
    obtain ⟨z, rfl⟩ := isUnit_iff_ne_zero.2 h
    obtain ⟨r, ε, p, rfl⟩ := φ.fac z
    exact ⟨-r, fun B q => by
      rw [Units.val_mul, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add]; exact mul_mem ((φ.pow _).2 (by omega)) p.1⟩
  choose r hr using this
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : Fin n × Fin n => r (g p.1 p.2)
  exact ⟨B, fun a b => hr _ B (hB (a, b))⟩
theorem two_mul_sum_eq_coroot (c : LocalPowers H i j m ν) (s : Fin l → ℤ) : 2 * ∑ a, H.wt a ⬝ᵥ ν * H.wt a ⬝ᵥ s = (∑ a, (H.wt a ⬝ᵥ ν) ^ 2) * H.wt i ⬝ᵥ s := by
  simp only [dotProduct.eq_1 _ s, Finset.mul_sum _ _ (_ ⬝ᵥ ν), ← mul_assoc]
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul, ← mul_assoc, c.form, mul_assoc]
theorem sum_sq_dotProduct_pos (c : LocalPowers H i j m ν) : 0 < ∑ a, (H.wt a ⬝ᵥ ν) ^ 2 := by
  have := Finset.single_le_sum (fun a _ => sq_nonneg (H.wt a ⬝ᵥ ν)) (Finset.mem_univ i)
  rw [c.two] at this; omega
theorem box (σ : Std H) {B : ℤ} (h : ∀ a, 0 ≤ B + H.wt a ⬝ᵥ ν) : ν ∈ Set.Icc (fun _ => -B) fun _ => B := by
  have : ∀ k, -B ≤ ν k ∧ ν k ≤ B := fun k => by
    obtain ⟨i, hi⟩ := σ.base.1 k
    obtain ⟨j, e⟩ := of_equiv2 σ i
    have p := h i
    have q := h j
    rw [dotProduct_neg_of_add_eq_zero e] at q
    rw [hi, single_dotProduct] at p q
    omega
  exact ⟨fun k => (this k).1, fun k => (this k).2⟩
theorem upper_inter_opposite_eq_one (γ : TaggedIndex H R) (h : g ∈ Upper H Λ ⊤ ν) (h' : g ∈ Upper H Λ ⊤ (-ν)) : g = 1 :=
  sub_eq_zero.1 (eq_zero_of_mem_disjoint ((mem_upper_iff_homogeneous γ).1 h).2 ((mem_upper_iff_homogeneous γ).1 h').2 fun v a b => by
    have p := a.2; have q := b.2; rw [dotProduct_neg] at q; omega)
theorem levi_conj_mem_upper (γ : TaggedIndex H R) {u} (h : g ∈ G H (hPrimeCase Λ ν) ⊤) (h' : g' ∈ G H (hPrimeCase Λ ν) ⊤) (e : g * g' = 1) (hu : u ∈ Upper H Λ ⊤ ν) :
    g * u * g' ∈ Upper H Λ ⊤ ν := by
  obtain ⟨p, q⟩ := (mem_upper_iff_homogeneous γ).1 hu
  refine (mem_upper_iff_homogeneous γ).2 ⟨((isHomogeneous_of_mem γ h).mul p).mul (isHomogeneous_of_mem γ h'), ?_⟩
  rw [show g * u * g' - 1 = g * (u - 1) * g' by rw [mul_sub, sub_mul, mul_one, e]]
  exact mul_mem_graded_of_add_mem (S := affineLineGrading Λ ν 0) (mul_mem_graded_of_add_mem (mem_weightSpace_of_mem h) q fun v a w b => ⟨add_mem a.1 b.1, by
    rw [add_dotProduct, (mem_kernel_lattice_iff.1 a).2, zero_add]; exact b.2⟩) (mem_weightSpace_of_mem h') fun v a w b => ⟨add_mem a.1 b.1, by
    rw [add_dotProduct, (mem_kernel_lattice_iff.1 b).2, add_zero]; exact a.2⟩
theorem nonneg_of_pos_height (σ : Std H) (h : 0 < H.wt i ⬝ᵥ 1) : 0 ≤ H.wt i := (σ.base.2 i).resolve_right fun f =>
  h.not_ge (Finset.sum_nonpos fun k _ => by simpa using f k)
variable (H Λ) in
def IsDominantCoweight (ν : Fin l → ℤ) : Prop := ∀ i, H.wt i ∈ Λ → 0 ≤ H.wt i → 0 ≤ H.wt i ⬝ᵥ ν
theorem IsDominantCoweight.neg2 (d : IsDominantCoweight H Λ ν) (σ : Std H) (i) (_ : H.wt i ≠ 0) (h : H.wt i ∈ {v | v ∈ Λ ∧ 0 < v ⬝ᵥ (-1)}) : H.wt i ∈ Λ ∧ H.wt i ⬝ᵥ ν ≤ 0 := by
  obtain ⟨j, e⟩ := of_equiv2 σ i
  have := d j (mem_of_add_eq_zero e h.1) (nonneg_of_pos_height σ (by rw [dotProduct_neg_of_add_eq_zero e, ← dotProduct_neg]; exact h.2))
  rw [dotProduct_neg_of_add_eq_zero e] at this
  exact ⟨h.1, by omega⟩
section
variable (γ' : AdmissibleRing H O.toSubring) (φ : IsUniformizer2 O ϖ) {g : SquareMatrix n K}
include γ' φ
theorem AdmissibleRing.dominant_coweight_unique [IsLocalRing O.toSubring] (hundred_le_lam : leviDecompProperty H O.toSubring Λ) (d : IsDominantCoweight H Λ ν) (d' : IsDominantCoweight H Λ μ) (hg : g ∈ G H Λ O.toSubring)
    (h : SameCoset H Λ O.toSubring (H.scale2 ν ϖ) (g * H.scale2 μ ϖ)) : μ = ν := by
  have γ := (γ'.map O.toSubring.subtype).toTaggedIndex
  have σ := γ'.standard_statement
  obtain ⟨u, a1, s, a2, v, a3, t, hIterAckFour, v', hIterAckFive, rfl⟩ := γ'.exists_bruhat_decomp_subring hundred_le_lam (ones_coweight_regular σ).neg2 (ones_coweight_regular σ).neg2 hg
  obtain ⟨u0, b1, b2⟩ := exists_inv_mem γ a1
  obtain ⟨s0, ⟨c1, w, c2, ω, hFinBranch, hSlotLabels⟩, hWidthFactor⟩ := weylRepresentativeSet.inv2 γ a2
  obtain ⟨ρ, hρ⟩ := exists_dual_of_addEquiv w ν
  have h1 : SameCoset H Λ O.toSubring (u * s * (v * t * v') * H.scale2 μ ϖ) (u * (s * (v * H.scale2 μ ϖ))) := by
    simpa only [mul_assoc] using (((sameCoset_mul_tensorPow φ.mem hIterAckFive (d'.neg2 σ)).mul t).trans (rightCoset_torus_mul_torusElt hIterAckFour)).mul (u * s * v)
  have h2 := (((sameCoset_mul_tensorPow φ.mem b1 (d.neg2 σ)).symm γ).trans ((h.trans h1).mul u0)).mul s0
  rw [← mul_assoc u0, mul_eq_one_comm.1 b2, one_mul, ← mul_assoc s0, mul_eq_one_comm.1 hWidthFactor, one_mul, c2.scale2 hρ] at h2
  obtain ⟨k, k1_2, k2⟩ := ((h2.symm γ).trans ⟨s0, c1, rfl⟩).mul (H.scale2 (-ρ) ϖ)
  rw [mul_eq_one_comm.1 (tensorPow_mul_neg ρ ϖ), one_mul] at k2
  have := box σ (ν := μ - ρ) (B := 0) fun a => (φ.pow _).1 (by
    have := G_entries_mem γ'.two k1_2 a a
    rw [← k2, WeightedLieData.scale2, WeightedLieData.scale2, diagonal_mul, mul_diagonal, upper_diag_eq_one γ (upper_mem_top a3), one_mul, ← Units.val_mul, ← _root_.zpow_add] at this
    rwa [zero_add, sub_eq_neg_add, dotProduct_add])
  obtain rfl : μ = ρ := sub_eq_zero.1 (le_antisymm this.2 this.1)
  have p : ∀ {ν}, IsDominantCoweight H Λ ν → ∀ v, SlotIndex H 1 Λ v → 0 ≤ v ⬝ᵥ ν := fun d => by rintro _ ⟨⟨i, rfl⟩, a, b⟩; exact d i a (nonneg_of_pos_height σ b)
  exact σ.eq_of_weyl_pairing (ones_coweight_regular σ) (p d) (p d') hFinBranch fun v => hSlotLabels v ▸ hρ v
theorem AdmissibleRing.exists_dominant_coset_rep (hg : g ∈ G H Λ ⊤) : ∃ ν, IsDominantCoweight H Λ ν ∧ ∃ k ∈ G H Λ O.toSubring, SameCoset H Λ O.toSubring (H.scale2 ν ϖ) (k * g) := by
  have γ := (γ'.map O.toSubring.subtype).toTaggedIndex
  have σ := γ'.standard_statement
  let D : SquareMatrix n K → Prop := fun y => ∃ k ∈ G H Λ O.toSubring, SameCoset H Λ O.toSubring y (k * g)
  have hMulLeft : ∀ {k y}, k ∈ G H Λ O.toSubring → D y → D (k * y) := fun a ⟨k, b, c⟩ => ⟨_, mul_mem a b, mul_assoc _ k g ▸ c.mul _⟩
  have hRelTransfer : ∀ {y y'}, SameCoset H Λ O.toSubring y y' → D y → D y' := fun a ⟨k, b, c⟩ => ⟨k, b, (a.symm γ).trans c⟩
  let S : Set (Fin l → ℤ) := {ν | ∃ μ, IsRegularCoweight H Λ μ ∧ ∃ u ∈ Upper H Λ (⊤ : Subring K) μ, D (u * H.scale2 ν ϖ)}
  have fin : S.Finite := by
    obtain ⟨B, hB⟩ := φ.bound g
    refine (Set.finite_Icc _ _).subset fun ν ⟨μ, _, u, p, k, q, k', q', e⟩ => box σ (B := B) fun a => (φ.pow _).1 ?_
    have := mul_apply_mem (mul_apply_mem (G_entries_mem γ'.two q) hB) (G_entries_mem γ'.two q') a a
    rwa [mul_smul_comm, smul_mul_assoc, ← e, Matrix.smul_apply, WeightedLieData.scale2, mul_diagonal, upper_diag_eq_one γ p, one_mul, smul_eq_mul, ← Units.val_mul,
      ← _root_.zpow_add] at this
  have hUnitMem : ∀ (ρ) {ε : Kˣ}, ε ∈ O.toSubring.toSubmonoid.units → H.scale2 ρ ε ∈ G H Λ O.toSubring := fun ρ ε p =>
    T_le_G (mem_torus_iff.2 ⟨_, fun k => zpow_mem p _, tensorPow_eq_torusElt ρ ε⟩)
  have ne : S.Nonempty := by
    obtain ⟨u, p, t, q, k, r, e⟩ := γ'.exists_decomp4 (ones_coweight_regular σ) hg
    obtain ⟨v, -, rfl⟩ := mem_torus_iff.1 q
    choose ν ε a b using fun s => φ.fac (v s)
    refine ⟨ν, 1, ones_coweight_regular σ, u, p, hRelTransfer ⟨_, mul_mem (T_le_G (mem_torus_iff.2 ⟨ε, a, rfl⟩)) r, ?_⟩ ⟨1, one_mem _, .of_eq2 (one_mul g).symm⟩⟩
    rw [e, tensorPow_eq_torusElt, ← mul_assoc, mul_assoc u, mul_assoc u, torusElement_mul, ← mul_assoc, show v = (fun s => ϖ ^ ν s) * ε from funext b]
  obtain ⟨ν, ⟨μ, hMuMem, u, p, q⟩, hMax2⟩ := Set.exists_max_image S (fun ν => ∑ a, (H.wt a ⬝ᵥ ν) ^ 2) fin ne
  have h0 : D (H.scale2 ν ϖ) := by
    refine regular_chamber_induction σ hMuMem.neg2 (P := fun ρ => ∀ u ∈ Upper H Λ (⊤ : Subring K) ρ, u ∈ Upper H Λ ⊤ μ → D (u * H.scale2 ν ϖ) → D (H.scale2 ν ϖ))
      (fun i ρ ρ₀ ρ' r r' f d ih u p1 p2 q => ?_) (fun ρ h u p1 p2 q => ?_) hMuMem u p p q
    swap
    · rwa [upper_inter_opposite_eq_one γ p2 (mem_upper_of_unipotent p1 fun i _ b => ⟨b.1, h i b.1 b.2⟩), one_mul] at q
    obtain ⟨j, e⟩ := of_equiv2 σ i
    have hi := wt_ne_zero_of_dotProduct_ne_zero d.pos.ne'
    obtain ⟨v, hvMem, a, rfl⟩ := split γ d.mem d.pos p1
    have v0 : v ∈ Upper H Λ ⊤ ρ₀ := mem_upper_of_unipotent hvMem fun a _ c => ⟨c.1, (d.hOtherIndices2 a (fun f => c.2.2 (by rw [f])) c.1 c.2.1).1⟩
    have up : ∀ {v : SquareMatrix n K}, v ∈ Upper H Λ ⊤ ρ₀ → v ∈ Upper H Λ ⊤ ρ' := fun h => mem_upper_of_unipotent h fun a _ c =>
      let ⟨s, t⟩ := d.ne_and_pos_of_pos σ r c.1 c.2; ⟨c.1, (d.hOtherIndices2 a s c.1 t).2⟩
    have hRootMem : x H i (-a) ∈ Upper H Λ ⊤ μ := rootElt_mem_upper d.mem (by rw [dotProduct_neg] at f; omega) trivial
    by_cases ha : a ∈ O.toSubring
    · have z : ∀ b : K, x H i b ∈ G H (hPrimeCase Λ ρ₀) ⊤ := fun b => rootElt_mem_G hi ⟨d.mem, d.zero⟩ trivial
      refine ih _ (up (levi_conj_mem_upper γ (z _) (z _) (mul_eq_one_comm.1 (root_mul_neg γ hi a)) v0)) (by rw [mul_assoc]; exact mul_mem hRootMem p2) ?_
      simpa only [mul_assoc] using hMulLeft (rootElt_mem_G hi d.mem (neg_mem ha)) q
    obtain ⟨a', e1⟩ : ∃ a', a = (ϖ ^ (H.wt i ⬝ᵥ ν)).1 * a' := ⟨_, (Units.mul_inv_cancel_left _ _).symm⟩
    rw [mul_assoc, e1, ← torusElt_mul_rootElt, ← mul_assoc] at q
    by_cases ha' : a' ∈ O.toSubring
    · exact ih v (up v0) (by simpa only [mul_assoc, root_mul_neg γ hi, mul_one] using mul_mem p2 hRootMem) (hRelTransfer ⟨_, rootElt_mem_G hi d.mem ha', rfl⟩ q)
    exfalso
    obtain ⟨a', rfl⟩ : IsUnit a' := isUnit_iff_ne_zero.2 fun z => ha' (z ▸ zero_mem _)
    obtain ⟨m, τ, b, c, k, k1_2, k2⟩ := γ'.exists_root_decomposition_of_nonintegral hi d.mem e a' ha'
    obtain ⟨s, ε, hEpsMem, rfl⟩ := φ.fac a'
    have s1 : ¬0 ≤ s := fun z => ha' (mul_mem ((φ.pow _).2 z) hEpsMem.1)
    have s2 : ¬0 ≤ H.wt i ⬝ᵥ ν + s := fun z => ha (by
      rw [e1, Units.val_mul, ← mul_assoc, ← Units.val_mul, ← _root_.zpow_add]; exact mul_mem ((φ.pow _).2 z) hEpsMem.1)
    have := hMax2 (ν + s • τ) ⟨ρ', r', _, mul_mem (up v0) (rootElt_mem_upper (a := (ϖ ^ (H.wt j ⬝ᵥ ν)).1 * b) (mem_of_add_eq_zero e d.mem)
      (by have := d.neg; rw [dotProduct_neg_of_add_eq_zero e]; omega) trivial), hRelTransfer ⟨_, mul_mem (hUnitMem τ hEpsMem) k1_2, by
        rw [k2, ← tensorPow_mul, ← tensorPow_add, tensorPow_zsmul, mul_assoc v (x H j _), ← mul_assoc (x H j _) (H.scale2 ν ϖ), ← torusElt_mul_rootElt]
        simp only [mul_assoc]⟩ q⟩
    have f1 := two_mul_sum_eq_coroot c ν
    have f2 := mul_pos (sum_sq_dotProduct_pos c) (mul_pos_of_neg_of_neg (not_le.1 s1) (not_le.1 s2))
    have hQuadExpand : ∑ a, (H.wt a ⬝ᵥ (ν + s • τ)) ^ 2 = ∑ a, (H.wt a ⬝ᵥ ν) ^ 2 + s * (2 * ∑ a, H.wt a ⬝ᵥ τ * H.wt a ⬝ᵥ ν) + s ^ 2 * ∑ a, (H.wt a ⬝ᵥ τ) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
    simp only [hQuadExpand, f1] at this
    nlinarith
  obtain ⟨ρ, h1, hMax2⟩ := Set.exists_max_image {ν | D (H.scale2 ν ϖ)} (fun ν => ∑ a, H.wt a ⬝ᵥ ν * H.wt a ⬝ᵥ 1)
    (fin.subset fun ν h => ⟨1, ones_coweight_regular σ, 1, one_mem _, by rwa [one_mul]⟩) ⟨ν, h0⟩
  refine ⟨ρ, fun i a b => by_contra fun f => ?_, h1⟩
  have hi : H.wt i ≠ 0 := wt_ne_zero_of_dotProduct_ne_zero (ν := ρ) (by omega)
  obtain ⟨j, e⟩ := of_equiv2 σ i
  obtain ⟨m, τ, c, hm⟩ := γ'.coordStepRel_spec i j hi e
  obtain ⟨s, s1, s2⟩ := γ'.exists_weyl_rep_sl2 c hm
  have hProdMem := mul_mem (mul_mem (rootElt_mem_G hi a (one_mem _)) (rootElt_mem_G (wt_ne_zero_of_add_eq_zero e hi) (mem_of_add_eq_zero e a) s1)) (rootElt_mem_G hi a (one_mem _))
  have := hMax2 (ρ - (H.wt i ⬝ᵥ ρ) • τ) (hRelTransfer ⟨_, hProdMem, s2.scale2 (fun v => by
    simp only [reflection_apply, sub_dotProduct, smul_dotProduct, dotProduct_sub, dotProduct_smul, c.two, smul_eq_mul]; ring) ϖ⟩ (hMulLeft hProdMem h1))
  have f1 := two_mul_sum_eq_coroot c 1
  have f2 := mul_pos (mul_pos (sum_sq_dotProduct_pos c) (dotProduct_one_pos b hi)) (neg_pos.2 (not_le.1 f))
  simp only [dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at this
  rw [← f1] at f2
  nlinarith
end

theorem orbit_transitivity_of_common_extension (hundred_le_lam : boundedCommonFieldExtension) : orbitTransitivityUpToScale := fun n l H σ => by
  obtain ⟨c, hc⟩ := exists_factorial_threshold_local hundred_le_lam σ
  refine ⟨c + 1, by omega, fun Λ K _ O ϖ d ok g hg => ?_⟩
  haveI : IsLocalRing O.toSubring := inferInstanceAs (IsLocalRing O)
  obtain ⟨γ', b⟩ := hc _ (by omega) _ ok.scaleParameter
  have γ := (γ'.map O.toSubring.subtype).toTaggedIndex
  obtain ⟨ν, p, k, q, r⟩ := γ'.exists_dominant_coset_rep (isUniformizer_of_dvr d) hg
  obtain ⟨k', q', e⟩ := G_le_units γ q
  refine ⟨ν, ⟨p, k', q', ?_⟩, fun μ ⟨p', k1_2, hMulMem, r1⟩ => γ'.dominant_coweight_unique (isUniformizer_of_dvr d) (b Λ) p p' (mul_mem q hMulMem) (r.trans (mul_assoc k k1_2 _ ▸ SameCoset.mul r1 k))⟩
  have := (r.symm γ).mul k'
  rwa [← mul_assoc, mul_eq_one_comm.1 e, one_mul] at this

end PureShimura2.FiniteGrowthAlgebra.SecondAuxIndex
