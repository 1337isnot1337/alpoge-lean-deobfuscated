/- Reading edition
Constructs an integral basis of the symplectic Lie algebra with explicit bounds on basis
entries, dimension and structure constants, and derives a Siegel model from such a basis.
-/

import P.PureShimura.S.SymplecticLieAlgebraIntegralBasis

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.ResidueSubspaceFamily
open Matrix HermitianTransfer.B
open Siegel2 (MatrixFamily CoordinateFamily SymplecticIndex SubFamily IsInfinitesimallySymplectic siegelProof hcLe2 intToRat toR CongruentMod coefficientNorm2 GramDeterminantBounds LocalUniformization)
variable {g n : ℕ} {b : Fin n → MatrixFamily g ℤ}
theorem exists_structure_constants (inj : Function.Injective (taggedConsistencyRows ℤ b)) (sp : ∀ i, IsInfinitesimallySymplectic (b i)) (hSurj13 : ∀ A, IsInfinitesimallySymplectic A → ∃ a, taggedConsistencyRows ℤ b a = A) : ∃ L, AuxVar2 L b := by
  choose c hc using fun i j => hSurj13 (b i * b j - b j * b i) (commutator_mem4 (sp i) (sp j))
  have z : ∀ x, taggedConsistencyRows ℤ b x = ∑ i, x i • b i := fun _ => rfl
  have k : ∀ i x, taggedConsistencyRows ℤ b ((of fun k j => c i j k) *ᵥ x) = b i * taggedConsistencyRows ℤ b x - taggedConsistencyRows ℤ b x * b i := fun i x => by
    rw [show (of fun k j => c i j k) *ᵥ x = ∑ j, x j • c i j from funext fun k => by
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm], map_sum, z x, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hc, smul_sub, mul_smul_comm, smul_mul_assoc]
  refine ⟨⟨fun i => of fun k j => c i j k, fun i j k => congrFun (inj (a₁ := c i j) (a₂ := -c j i) (by
    rw [map_neg, hc, hc, neg_sub])) k, fun i j => ext_of_mulVec fun x => inj ?_⟩, inj, sp, hSurj13, fun i j => (hc i j).symm⟩
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, map_sub, k, k, k, k, sum_mulVec, map_sum]
  simp only [smul_mulVec, map_smul, k, smul_sub, Finset.sum_sub_distrib, ← smul_mul_assoc, ← Finset.sum_mul, of_apply]
  simp only [smul_mul_assoc]
  simp only [← mul_smul_comm, ← Finset.mul_sum]
  rw [← z (c i j), hc]
  noncomm_ring
theorem exists_siegelModel_of_basis (l1 : coefficientNorm2) (locUnif : LocalUniformization) (pt : HermitianTransfer.DomainPointsHaveHermitianLifts) (on : HermitianTransfer.HermitianPointsHaveDomainLifts) {L : LieLattice2 n} (h : AuxVar2 L b) : ∃ y m π, IsSiegelModel ⟨n, L, y, m⟩ (taggedConsistencyRows ℚ b) π := by
  have p0 : ∀ τ, ∃ x, τ ∈ siegelProof g → hcLe2 τ = (2 : ℝ) • taggedConsistencyRows ℝ b x := fun τ => by
    by_cases t : τ ∈ siegelProof g
    · obtain ⟨x, hx⟩ := h.exists_coords_of_symplectic ((l1 g).1 τ t).2.1
      exact ⟨(2 : ℝ)⁻¹ • x, fun _ => by rw [map_smul, hx, smul_inv_smul₀ two_ne_zero]⟩
    · exact ⟨0, fun u => absurd u t⟩
  choose π hπ using p0
  obtain ⟨τ₀, t₀⟩ := (l1 g).2.2.2
  let c : HermitianTransfer.PeriodRepresentation L (π τ₀) g 0 := ⟨fun i => intToRat (b i), Fin.elim0, Fin.elim0, τ₀,
    Fintype.linearIndependent_iff.2 fun x e => congrFun (h.basisCombination_injective (R := ℚ) (a₁ := x) (a₂ := 0) (e.trans (map_zero _).symm)),
    fun i j => by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (h.lie i j)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm),
    fun i => isInfinitesimallySymplectic_map (Int.castRingHom ℚ) (h.sp i), fun k => k.elim0, fun k => k.elim0, t₀, (((l1 g).1 _ t₀).2.2.2.2 _).2 (by
      rw [Fin.sum_univ_zero, add_zero, hπ _ t₀, latticeMap_apply]; simp only [castReal_castRat_eq_castInt])⟩
  have io : ∀ x, c.coordinateEmbedding2 x = (2 : ℝ) • taggedConsistencyRows ℝ b x := fun x => by
    rw [double_eq_add, central_linear_apply, Fin.sum_univ_zero, add_zero, rho_linear_apply, latticeMap_apply]; simp only [c, castReal_castRat_eq_castInt]
  have hTauRel : ∀ τ ∈ siegelProof g, c.Corresponds τ (π τ) := fun τ t => corresponds_of_matrix_eq c l1 t ((hπ τ t).trans (io _).symm)
  have o := hTauRel _ t₀
  have m : π τ₀ ∈ periodPoints2 L := open HermitianTransfer.HermitianLiftConstruction in
    ⟨ResidueVector c (spliceInputs_sq_eq_neg_one l1 o), .of_dotProduct_mulVec_pos (polynomial_matrix_degree_bounds killing_matrix_transpose (ad_skew_killing _)) fun y hy => by
      rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, killing_eq_trace_ad_mul, ← trace_neg, ← mul_neg]
      refine trace_mul_pos (neg_traceForm_mul_reflection_posDef l1 locUnif o) ?_ fun e => hy (h.basisCombination_injective ((eq_zero_of_commute_rankOne (h.repMatrix y) fun u _ => ?_).trans (map_zero _).symm))
      · have a := ad_skew_traceForm c y
        have b := ad_mul_reflection_eq c (spliceInputs_sq_eq_neg_one l1 o) y
        change _ = _ * -ad L ℝ (exceptionRateNNReal L _ *ᵥ y)
        generalize ad L ℝ (exceptionRateNNReal L _ *ᵥ y) = E at *
        generalize exceptionRateNNReal L _ = θ at *
        linear_combination (norm := noncomm_ring) traceForm2 c ℝ * b - a * θ
      · obtain ⟨x, hx⟩ := h.exists_coords_of_symplectic (symProd_isInfinitesimallySymplectic u u)
        rw [← hx, ← h.monoElt, e, zero_mulVec, map_zero]⟩
  refine ⟨_, m, π, h.basisCombination_injective, fun A => ⟨h.exists_coords_of_symplectic, fun ⟨x, e⟩ => e ▸ h.repMatrix x⟩,
    fun a => ⟨fun ⟨c, e⟩ => ⟨_, e ▸ (castRat_basisCombination c).symm⟩, fun ⟨B, e⟩ => ?_⟩, h.monoElt,
    ⟨fun τ t => HermitianTransfer.HermitianLiftConstruction.mem_hermitianDomain_of_corresponds pt m (hTauRel τ t), fun τ t τ' t' e => (l1 g).2.1 t t' (by rw [hπ τ t, hπ τ' t', e]), fun x hx => ?_⟩,
    fun τ t => (hπ τ t).trans (by simp only [basisCombination_single, toR, castReal_castRat_eq_castInt]; rfl)⟩
  · obtain ⟨c, rfl⟩ := h.hSurj13 B (of_cast (e ▸ h.repMatrix a))
    exact ⟨c, h.basisCombination_injective (e.trans (castRat_basisCombination c))⟩
  · obtain ⟨τ, o⟩ := on g n 0 L _ c m x hx
    exact ⟨τ, o.1.1, affine_representation_injective c ((hTauRel τ o.1.1).2.symm.trans o.2)⟩
theorem natAbs_mul_entry_le {A B : MatrixFamily g ℤ} {a c : ℕ} (h : ∀ p q, (A p q).natAbs ≤ a) (k : ∀ p q, (B p q).natAbs ≤ c) (p q) :
    ((A * B) p q).natAbs ≤ (g + g) * (a * c) := by
  rw [mul_apply]
  exact (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun r _ =>
    (Int.natAbs_mul _ _).trans_le (Nat.mul_le_mul (h p r) (k r q))).trans_eq (by simp))
theorem exists_bounded_symplectic_basis2 (g : ℕ) : ∃ n ≤ (g + g) * (g + g), ∃ (L : LieLattice2 n) (b : Fin n → MatrixFamily g ℤ), AuxVar2 L b ∧ (∀ i p q, (b i p q).natAbs ≤ g + g) ∧
    ∀ i k j, (L.c i k j).natAbs ≤ 2 * (g + g) ^ 4 := by
  classical
  have j := J_squared (Fin g) ℤ
  let e := Fintype.equivFin (Sym2 (SymplecticIndex g))
  let S := fun x : Fin _ → ℤ => (of fun p q => x (e s(p, q)) : MatrixFamily g ℤ)
  let b := fun i => -(S (Pi.single i 1) * J (Fin g) ℤ)
  have r : ∀ x, taggedConsistencyRows ℤ b x = -(S x * J (Fin g) ℤ) := fun x => by
    rw [show S x = ∑ i, x i • S (Pi.single i 1) from Matrix.ext fun p q => by simp [S, Matrix.sum_apply, Pi.single_apply],
      Finset.sum_mul, ← Finset.sum_neg_distrib, show taggedConsistencyRows ℤ b x = ∑ i, x i • b i from rfl]
    simp only [b, smul_mul_assoc, smul_neg]
  have k : ∀ i, ∃ p q, ∀ x, x i = (taggedConsistencyRows ℤ b x * J (Fin g) ℤ) p q := e.surjective.forall.2 (Sym2.ind fun p q => ⟨p, q, fun x => by
    rw [r, neg_mul, mul_assoc, j, mul_neg, neg_neg, mul_one]; rfl⟩)
  obtain ⟨L, h⟩ := exists_structure_constants (b := b) (fun x y u => funext fun i => let ⟨_, _, k⟩ := k i; by rw [k x, k y, u]) (fun i => by
    have s : (S (Pi.single i 1))ᵀ = S (Pi.single i 1) := Matrix.ext fun p q => congrArg (fun k => (Pi.single i 1 : _ → ℤ) (e k)) Sym2.eq_swap
    simp [b, IsInfinitesimallySymplectic, s, J_transpose, mul_assoc]) fun A a => by
      have s : (A * J (Fin g) ℤ)ᵀ = A * J (Fin g) ℤ := by
        rw [transpose_mul, J_transpose]
        rw [IsInfinitesimallySymplectic] at a
        linear_combination (norm := noncomm_ring) J (Fin g) ℤ * a * J (Fin g) ℤ - J (Fin g) ℤ * Aᵀ * j - j * (A * J (Fin g) ℤ)
      obtain ⟨x, u⟩ : ∃ x, S x = A * J (Fin g) ℤ := ⟨fun i => Sym2.lift ⟨A * J (Fin g) ℤ, fun p q => congrFun₂ s q p⟩ (e.symm i),
        Matrix.ext fun p q => congrArg (Sym2.lift _) (e.symm_apply_apply s(p, q))⟩
      exact ⟨x, by rw [r, u, mul_assoc, j, mul_neg, neg_neg, mul_one]⟩
  have u : ∀ p q, (J (Fin g) ℤ p q).natAbs ≤ 1 := by rintro (p | p) (q | q) <;> simp [J, one_apply] <;> split_ifs <;> simp
  have v : ∀ i p q, (b i p q).natAbs ≤ g + g := fun i p q => (Int.natAbs_neg _).trans_le ((natAbs_mul_entry_le (a := 1) (fun p q => by
    simp only [S, of_apply, Pi.single_apply]; split_ifs <;> simp) u p q).trans_eq (mul_one _))
  refine ⟨_, (Fintype.card_le_of_surjective (fun p : SymplecticIndex g × SymplecticIndex g => s(p.1, p.2)) (Sym2.ind fun p q => ⟨(p, q), rfl⟩)).trans_eq (by simp),
    L, b, h, v, fun i l j => ?_⟩
  obtain ⟨p, q, k⟩ := k l
  rw [k fun l => L.c i l j, show taggedConsistencyRows ℤ b _ = _ from (h.lie i j).symm]
  exact (natAbs_mul_entry_le (fun p q => (Int.natAbs_sub_le _ _).trans (add_le_add (natAbs_mul_entry_le (v i) (v j) p q) (natAbs_mul_entry_le (v j) (v i) p q))) u p q).trans_eq (by ring)
end PureShimura2.LinearGroup.ResidueSubspaceFamily
