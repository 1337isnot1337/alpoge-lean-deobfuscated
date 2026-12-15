/- Reading edition
Lemmas on matrix groups over valued fields: inverse membership, Iwasawa-type factorisation
g = u·m·k, Weyl-type normaliser elements, and weight-lattice automorphisms fixing all
weights being trivial.
-/

import P.PureShimura.D.DiagonalPolynomialLiftConstruction
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal
open Matrix PureShimura2.L SecondAuxIndex IsLocalRing
open Transfer4 (WeightedLieData)
open LatticeModel (AdmissibleSubspaceSequence)
variable {n l : ℕ} {H : WeightedLieData n l} {Λ Λ' : AuxVar2 l} {ν μ μ' η : Fin l → ℤ} {w : IntLatticeAut l}
theorem remaining_condition {α : Type} {N : ℕ} (φ : Fin N → α) {f : α → α} (i : Function.Injective f) (m : ∀ a, f (φ a) ∈ Set.range φ) (a) :
    f^[N.factorial] (φ a) = φ a := by
  classical
  have h : Set.MapsTo f (Set.range φ) (Set.range φ) := Set.forall_mem_range.2 m
  exact (h.coe_iterate_restrict ⟨_, a, rfl⟩ _).symm.trans (congrArg Subtype.val
    ((Function.isPeriodicPt_factorial_card_of_mem_periodicPts ((h.restrict_inj.2 i.injOn).mem_periodicPts ⟨_, a, rfl⟩)).trans_dvd
      (Nat.factorial_dvd_factorial ((Fintype.card_range_le φ).trans_eq (Fintype.card_fin N)))))
theorem eq_one_of_fixes_all_weights (σ : Std H) {ω : IntLatticeEnd l} (h : ∀ a, ω (H.wt a) = H.wt a) : ω = 1 := LinearMap.pi_ext' fun k => LinearMap.ext_ring (by
  obtain ⟨a, e⟩ := σ.base.1 k
  exact (e ▸ h a : ω (Pi.single k 1) = Pi.single k 1))
theorem ratIndicator {ω : IntLatticeEnd l} {e : ℕ} (e0 : 0 < e) (h : ω ^ e = 1) : ∃ χ, (∀ v, ω v ⬝ᵥ χ = v ⬝ᵥ χ) ∧
    ∀ μ, (∀ v, ω v ⬝ᵥ μ = v ⬝ᵥ μ) → ∀ a, H.wt a ⬝ᵥ χ = 0 → H.wt a ⬝ᵥ μ = 0 := by
  obtain ⟨Ω, hOmegaEqGeomSum⟩ : ∃ Ω, Ω = ∑ i ∈ Finset.range e, ω ^ i := ⟨_, rfl⟩
  obtain ⟨χ, a⟩ := gen (fun a : {a // Ω (H.wt a) ≠ 0} => Ω (H.wt a)) fun a => a.2
  have b : ∀ v, v ⬝ᵥ (fun k => Ω (Pi.single k 1) ⬝ᵥ χ) = Ω v ⬝ᵥ χ := fun v => by
    conv_rhs => rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_dotProduct, smul_eq_mul]
  refine ⟨fun k => Ω (Pi.single k 1) ⬝ᵥ χ, fun v => ?_, fun μ c i d => ?_⟩
  · rw [b, b, ← Module.End.mul_apply, hOmegaEqGeomSum, Finset.sum_mul]
    simp only [← pow_succ, sum_range_shift_of_end_eq_start (ω ^ ·) (h.trans (pow_zero ω).symm)]
  have f : ∀ j v, (ω ^ j) v ⬝ᵥ μ = v ⬝ᵥ μ := fun j v => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Module.End.mul_apply, c, ih]
  have := congrArg (· ⬝ᵥ μ) (show Ω (H.wt i) = 0 from by_contra fun z => a ⟨i, z⟩ (b _ ▸ d))
  simpa [hOmegaEqGeomSum, LinearMap.sum_apply, sum_dotProduct, f, e0.ne'] using this
section
variable {R : Type} [CommRing R] {A : Subring R} {g g' u u' M : SquareMatrix n R}
theorem inv_mem_and_mul_inv_eq_one (γ : TaggedIndex H R) (h : g ∈ G H Λ A) : g⁻¹ ∈ G H Λ A ∧ g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 :=
  let ⟨_, a, e⟩ := G_le_units γ h; (inv_eq_right_inv e).symm ▸ ⟨a, e, mul_eq_one_comm.1 e⟩
theorem map_mul_eq_one_of_mul_eq_one {R' : Type} [CommRing R'] {Φ : Type} [FunLike Φ R R'] [RingHomClass Φ R R'] (φ : Φ) (e : g * g' = 1) :
    g.map φ * g'.map φ = 1 := by rw [← Matrix.map_mul, e, Matrix.map_one _ (map_zero φ) (map_one φ)]
theorem mul_mul_cancel_left (e : g * g' = 1) (M : SquareMatrix n R) : g * (g' * M) = M := by rw [← mul_assoc, e, one_mul]
theorem apply_eq_zero_of_wt_ne (τ : R ≃+* R) (e : g * g' = 1) (h : WittMultiIndex H w (g' * g.map τ)) (j : ℕ) :
    ∀ a b, H.wt a ≠ (toLinearEnd w ^ j) (H.wt b) → (g' * g.map (τ ^ j : R ≃+* R)) a b = 0 := by
  induction j with
  | zero => exact fun a b f => (partitionEntropy (mul_eq_one_comm.1 e) a b).trans (one_apply_ne fun z => f (by rw [z]; rfl))
  | succ j ih =>
    intro a b f
    rw [show g' * g.map (τ ^ (j + 1) : R ≃+* R) = g' * g.map τ * (g' * g.map (τ ^ j : R ≃+* R)).map τ by
      rw [Matrix.map_mul, mul_assoc, mul_mul_cancel_left (map_mul_eq_one_of_mul_eq_one τ e), pow_succ']; rfl, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases k : H.wt c = (toLinearEnd w ^ j) (H.wt b)
    · rw [h a c (by rw [k]; rwa [pow_succ'] at f), zero_mul]
    · rw [map_apply, ih c b k, map_zero, mul_zero]
theorem smul_mem_of_mul_upper (γ : TaggedIndex H R) {a b c : SquareMatrix n R} (h : u ∈ Upper H Λ ⊤ η) (h' : u' ∈ Upper H Λ ⊤ η) (p : a ∈ G H (hPrimeCase Λ η) ⊤)
    (q : b ∈ G H (hPrimeCase Λ η) ⊤) (r : c ∈ G H (hPrimeCase Λ η) ⊤) (t : R) (k : t • (a * u * b * u' * c) ∈ integralMatrices A) : t • (a * b * c) ∈ integralMatrices A := by
  obtain ⟨a1, a2, a3⟩ := inv_mem_and_mul_inv_eq_one γ p
  obtain ⟨b1, b2, hProductAux⟩ := inv_mem_and_mul_inv_eq_one γ (mul_mem p q)
  have s := mem_weightSpace_of_mem (mul_mem (mul_mem p q) r)
  have := mul_mem_graded_of_add_mem (S'' := {v | v ⬝ᵥ η ≠ 0}) ((mem_upper_iff_homogeneous γ).1 (mul_mem (levi_conj_mem_upper γ p a1 a2 h) (levi_conj_mem_upper γ (mul_mem p q) b1 b2 h'))).2 s
    fun v f w f' => by simpa [add_dotProduct, (mem_kernel_lattice_iff.1 f').2] using f.2.ne'
  rw [sub_mul, one_mul, mul_assoc (a * u * _), mul_assoc (a * b * u'), mul_mul_cancel_left hProductAux, mul_assoc (a * u), mul_assoc a b u',
    mul_assoc a _ c, mul_mul_cancel_left a3, ← mul_assoc, ← mul_assoc] at this
  refine mem_entrywise_iff.2 fun i j => (eq_or_ne ((H.wt i - H.wt j) ⬝ᵥ η) 0).elim (fun z => ?_) fun z => ?_
  · rw [Matrix.smul_apply, ← sub_eq_zero.1 (this i j (not_not.2 z))]
    exact mem_entrywise_iff.1 k i j
  · rw [Matrix.smul_apply, s i j fun f => z f.2, smul_zero]
    exact zero_mem _
theorem isWeightTriangular_conj (h : WittMultiIndex H w g) (e : g * g' = 1) (k : M ∈ TaggedSlotIndex H R (natSmulCancels μ')) (d : ∀ v, w v ⬝ᵥ μ' = v ⬝ᵥ μ) : LatticeModel.isWeightTriangular H μ (g' * M * g) :=
  fun i j f => Matrix.mul_apply.trans (Finset.sum_eq_zero fun b _ => by
    by_cases p : H.wt b = w (H.wt j)
    · refine mul_eq_zero_of_left (Matrix.mul_apply.trans (Finset.sum_eq_zero fun a _ => ?_)) _
      by_cases q : H.wt i = w.symm (H.wt a)
      · refine mul_eq_zero_of_right _ (k a b fun z => f.not_ge ?_)
        rw [← d, ← d (H.wt i), q, w.apply_symm_apply, ← p, ← sub_nonneg, ← sub_dotProduct]
        exact z
      · rw [h.inv2 e i a q, zero_mul]
    · rw [h b j p, mul_zero])
end
variable {p ε : ℕ} {K F : Type} [Field K] [Field F]
section
variable {O : ValuationSubring K} {ϖ : Kˣ} {g g' b t : SquareMatrix n K} (γ : degreeFactor3 H O.toSubring)
include γ
theorem exists_iwasawa_decomposition (η) (h : g ∈ G H Λ ⊤) : ∃ u ∈ Upper H Λ ⊤ η, ∃ m ∈ G H (hPrimeCase Λ η) ⊤, ∃ k ∈ G H Λ O.toSubring, g = u * m * k := by
  obtain ⟨ρ, a, b, -⟩ := γ.d.standard_statement.refine η
  obtain ⟨u, u1, t, t1, k, k1_2, rfl⟩ := γ.d.exists_decomp4 (fun i c _ => a i c) h
  obtain ⟨u, hLeMul3, m, m1, rfl⟩ := (γ.map O.toSubring.subtype).d.toTaggedIndex.unipotent_le_parabolic (Λ' := hPrimeCase Λ η) (fun _ => mem_kernel_lattice_iff.1)
    (fun _ p q => mem_kernel_lattice_iff.2 ⟨p, q⟩) b u1
  exact ⟨u, hLeMul3, _, mul_mem m1 (SecondAuxIndex.T_le_G t1), k, k1_2, by rw [mul_assoc u]⟩
theorem exists_weyl_of_mem_normalizer (h : g ∈ N H Λ O.toSubring) : ∃ w, WittMultiIndex H w g :=
  ((γ.map O.toSubring.subtype).d.mem_goodSet_of_mem_N ⟨mem_G_of_le le_top h.1, h.2⟩).2.imp fun _ => And.left
variable (φ : IsUniformizer2 O ϖ)
include φ
theorem segmentProfile (c : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (hb : PadicFrobeniusLift.InDoubleCoset H Λ O.toSubring ϖ μ b) (h : g ∈ G H Λ ⊤)
    (k : g⁻¹ * b * g ∈ G H (hPrimeCase Λ η) ⊤) : ∃ μ', IwasawaForm H (hPrimeCase Λ η) O.toSubring ϖ (g⁻¹ * b * g) μ' ∧ (∀ i, |H.wt i ⬝ᵥ μ'| ≤ 1) ∧
      ∃ s ∈ G H Λ O.toSubring, ∃ w, WittMultiIndex H w s ∧ ∀ v, w v ⬝ᵥ μ' = v ⬝ᵥ μ := by
  have δ := (γ.map O.toSubring.subtype).d.toTaggedIndex
  obtain ⟨g1, g2, hComp10⟩ := inv_mem_and_mul_inv_eq_one δ h
  obtain ⟨u, u1, m, m1, y, theta_mem_projective_cone, e⟩ := exists_iwasawa_decomposition γ η g1
  obtain ⟨u', hLeMul3, hWeightOne2⟩ := exists_inv_mem δ u1
  obtain ⟨rho_inv_mul_rho, base_ad_cube_mul_vec, hPullData⟩ := inv_mem_and_mul_inv_eq_one δ m1
  obtain ⟨y2, hDimSplit, -⟩ := inv_mem_and_mul_inv_eq_one δ theta_mem_projective_cone
  obtain ⟨μ', -, k1_2, a1, hMuAux, a2, f⟩ := γ.d.exists_dominant_coset_rep φ (mul_mem (mul_mem rho_inv_mul_rho k) m1)
  have le : ∀ {k}, k ∈ G H (hPrimeCase Λ η) O.toSubring → k ∈ integralMatrices O.toSubring := G_mem_entrywise γ
  have t1 : IwasawaForm H (hPrimeCase Λ η) O.toSubring ϖ (g⁻¹ * b * g) μ' := by
    have := IwasawaForm.powAct φ δ rho_inv_mul_rho hPullData (((IwasawaForm.G (inv_mem_and_mul_inv_eq_one δ a1).1).mul20 (.scale2 μ')).mul_tag_zero_right (.G (inv_mem_and_mul_inv_eq_one δ a2).1))
    rwa [f, mul_assoc k1_2⁻¹, mul_assoc _ hMuAux, (inv_mem_and_mul_inv_eq_one δ a2).2.1, mul_one, mul_mul_cancel_left (inv_mem_and_mul_inv_eq_one δ a1).2.2, mul_assoc m⁻¹, mul_mul_cancel_left base_ad_cube_mul_vec, mul_assoc _ m,
      base_ad_cube_mul_vec, mul_one] at this
  obtain ⟨c1, b1, c2, b2, rfl⟩ := hb
  have t2 : ∀ i, -1 ≤ H.wt i ⬝ᵥ μ' := fun i => by
    have := mem_entrywise_iff.1 (smul_mem_of_mul_upper (A := O.toSubring) δ hLeMul3 u1 (mul_mem (mem_G_of_le le_top a1) rho_inv_mul_rho) k (mul_mem m1 (mem_G_of_le le_top a2)) ϖ.1 (by
      convert mul_mem (mul_mem (mul_mem (le a1) (G_mem_entrywise γ (mul_mem theta_mem_projective_cone b1))) (show ϖ.1 • H.scale2 μ ϖ ∈ _ from mem_entrywise_iff.2 fun i j => by
        rw [WeightedLieData.scale2, Matrix.smul_apply, diagonal_apply]
        split_ifs
        · rw [smul_eq_mul, ← Units.val_mul, ← _root_.zpow_one_add]
          exact (φ.pow _).2 (by have := abs_le.1 (c i); omega)
        · simp)) (mul_mem (G_mem_entrywise γ (mul_mem b2 y2)) (le a2)) using 1
      have e' : ∀ M, g * (u * (m * M)) = y⁻¹ * M := fun M => by
        rw [← mul_mul_cancel_left g2 (y⁻¹ * M), e, mul_assoc, mul_assoc, mul_mul_cancel_left hDimSplit]
      simp only [mul_assoc, e', mul_smul_comm, smul_mul_assoc]
      simp only [e, mul_assoc, mul_mul_cancel_left (mul_eq_one_comm.1 hWeightOne2), mul_mul_cancel_left hPullData])) i i
    rw [mul_assoc k1_2, ← mul_assoc _ m, mul_assoc k1_2, ← f, WeightedLieData.scale2, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul,
      ← Units.val_mul, ← _root_.zpow_one_add, φ.pow] at this
    omega
  have hAbsWeightDotLeOne : ∀ i, |H.wt i ⬝ᵥ μ'| ≤ 1 := fun i => abs_le.2 ⟨t2 i, by
    obtain ⟨j, e⟩ := of_equiv2 γ.d.standard_statement i
    have := t2 j
    rw [dotProduct_neg_of_add_eq_zero e] at this
    omega⟩
  obtain ⟨ω, hOmegaSpec, hOmegaEq⟩ := exists_weyl_shift_of_bounded_coweights (Λ' := Λ) γ.d.standard_statement one_pos (coweight_diff_mem_coroot_span φ γ (t1.mono fun _ a => a.1)
    (IwasawaForm.powAct φ δ h g2 (((IwasawaForm.G b1).mul20 (.scale2 μ)).mul_tag_zero_right (.G b2)))) (fun i a => ⟨hAbsWeightDotLeOne i, fun _ => a⟩) (fun i _ => c i) (by simp)
  obtain ⟨s, s1, w, s2, hWitnessEq⟩ := exists_G_weyl_rep γ.x hOmegaSpec
  exact ⟨μ', t1, hAbsWeightDotLeOne, s, s1, w, s2, fun v => by rw [hWitnessEq, hOmegaEq]⟩
variable (τ : K →+* K) (i : ∀ a ∈ O.toSubring, τ a ∈ O.toSubring)
include i
theorem codeBit_zero_of_fixes_uniformizer (f : Units.map τ ϖ = ϖ) (h : g ∈ G H Λ ⊤) (k : g⁻¹ * g.map τ ∈ G H (hPrimeCase Λ η) ⊤) :
    IwasawaForm H (hPrimeCase Λ η) O.toSubring ϖ (g⁻¹ * g.map τ) 0 := by
  have δ := (γ.map O.toSubring.subtype).d.toTaggedIndex
  obtain ⟨g1, g2, hComp10⟩ := inv_mem_and_mul_inv_eq_one δ h
  obtain ⟨u, u1, m, m1, y, theta_mem_projective_cone, e⟩ := exists_iwasawa_decomposition γ η g1
  obtain ⟨u', hLeMul3, hWeightOne2⟩ := exists_inv_mem δ u1
  obtain ⟨rho_inv_mul_rho, base_ad_cube_mul_vec, hPullData⟩ := inv_mem_and_mul_inv_eq_one δ m1
  obtain ⟨y2, hDimSplit, -⟩ := inv_mem_and_mul_inv_eq_one δ theta_mem_projective_cone
  have hTopAux := G_map τ δ.two (A' := ⊤) (fun _ _ => trivial) m1
  obtain ⟨q, hq⟩ := IwasawaForm.ex φ m1
  have := (hq.mul_tag_zero_right (.G (γ.d.int (mul_mem (mul_mem rho_inv_mul_rho k) hTopAux) (mem_entrywise_iff (A := O.toSubring).1 (by
    have := smul_mem_of_mul_upper (A := O.toSubring) δ hLeMul3 (unipotent_map_top τ δ.two u1) rho_inv_mul_rho k hTopAux 1 (by
      convert mul_mem (G_mem_entrywise γ theta_mem_projective_cone) (G_mem_entrywise γ (G_map τ δ.two i y2)) using 1
      rw [one_smul, ← mul_mul_cancel_left g2 y⁻¹, e]
      simp only [mul_assoc, hDimSplit, mul_one, Matrix.map_mul, mul_mul_cancel_left (mul_eq_one_comm.1 hWeightOne2), mul_mul_cancel_left hPullData])
    rwa [one_smul] at this))))).mul ((f ▸ hq.map τ δ.two i).inv2 δ (map_mul_eq_one_of_mul_eq_one τ base_ad_cube_mul_vec))
  rwa [add_neg_cancel, mul_assoc, mul_assoc, map_mul_eq_one_of_mul_eq_one τ base_ad_cube_mul_vec, mul_one, mul_mul_cancel_left base_ad_cube_mul_vec] at this
theorem etaOfScale {u : Kˣ} (a : u ∈ O.toSubring.toSubmonoid.units) (f : Units.map τ ϖ = u * ϖ) (e : g * g' = 1) (c : b.map τ = b)
    (h : g' * g.map τ ∈ G H Λ O.toSubring) (m : WittMultiIndex H w (g' * g.map τ)) (ht : t ∈ T H O.toSubring)
    (d : g' * b * g = t * H.scale2 η ϖ) (v) : w v ⬝ᵥ η = v ⬝ᵥ η := by
  have δ := (γ.map O.toSubring.subtype).d.toTaggedIndex
  obtain ⟨η', d'⟩ := exists_dual_of_addEquiv w η
  obtain ⟨t', t1, t2⟩ := SecondAuxIndex.T_le_units ht
  obtain ⟨h1, h2, -⟩ := inv_mem_and_mul_inv_eq_one δ h
  have k := congrArg (fun M => t' * (g' * g.map τ * M.map τ * H.scale2 (-η) ϖ)) d
  simp only [Matrix.map_mul, c] at k
  rw [show (H.scale2 η ϖ).map τ = _ from mapMatrix_tensorPow τ η ϖ, f, ← tensorPow_mul, mul_assoc (g'.map τ), mul_assoc g', mul_mul_cancel_left (map_mul_eq_one_of_mul_eq_one τ e), ← mul_mul_cancel_left e (g.map τ),
    ← mul_assoc b, ← mul_assoc g', ← mul_assoc g', d, mul_mul_cancel_left e, mul_assoc, m.scale2 (μ := -η') fun v => by
      rw [dotProduct_neg, dotProduct_neg, d'], mul_assoc t, mul_mul_cancel_left (mul_eq_one_comm.1 t2), ← mul_assoc, tensorPow_add] at k
  simp only [mul_assoc, tensorPow_mul_neg, mul_one] at k
  have := eq_zero_of_pow_mem φ γ.d.standard_statement (q := η + -η') fun j => by
    have := SecondAuxIndex.G_entries_mem γ.d.two (mul_mem (mul_mem (SecondAuxIndex.T_le_G t1) (mul_mem h (SecondAuxIndex.T_le_G (mul_mem (torus_map_mem τ i ht) (torusElt_mem_T η a.1 a.2))))) h1) j j
    rwa [mul_assoc g', ← k, mul_assoc, h2, mul_one, WeightedLieData.scale2, diagonal_apply_eq] at this
  rw [← d' v, add_neg_eq_zero.1 this]
end
end PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal
