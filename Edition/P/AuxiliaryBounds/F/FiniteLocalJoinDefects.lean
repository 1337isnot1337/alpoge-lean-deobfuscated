/- Reading edition
Proves that ring maps commute with doubled identity blocks and that local join defects of
generated subspaces are finite, reusing block regularization identities.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldExtensionLatticeData
public import P.ZeroEstimates.R.RegularRepresentationAlgebra
public import P.Auxiliary.S.ShiftedBaseLatticeProperties
public import P.Auxiliary.L.LocalMapDefectsAndReduction
public import P.Auxiliary.G.GeneratedSubobjectsAndReduction

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

namespace JoinDefectFiniteness

theorem blockSum_map_fromCols_eq_sup {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : M.Sub ι) : (A.blockSum B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) = A ⊔ B := by
  rw [SubmoduleTheory.blockSum_eq_sup_map, SubmoduleModel.Sub.map_sup2, SubmoduleModel.Sub.map_map2, SubmoduleModel.Sub.map_map2, Matrix.fromCols_mul_fromRows,
    Matrix.fromCols_mul_fromRows]
  simp

theorem toF_fromCols_one_one {𝔽 O : Type} [Field 𝔽] [CommRing O] [Algebra O 𝔽] {κ : Type} [DecidableEq κ] :
    (toF (toCoordPolynomial (O := O) (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) : Matrix κ (κ ⊕ κ) 𝔽) =
      Matrix.fromCols (1 : Matrix κ κ 𝔽) 1 := by
  ext i j
  rcases j with j | j <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem localJoinDefect_eq_tau_fromCols {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : FiniteRankModel.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : IntegralModelData 𝔽 O M P 𝔓) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S S' : M.Sub κ) :
    B.localJoinDefect S S' = B.tau2 (toCoordPolynomial (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) (S.blockSum S') := by
  unfold IntegralModelData.localJoinDefect IntegralModelData.tau2 IntegralModelData.map25
  rw [toF_fromCols_one_one, blockSum_map_fromCols_eq_sup, B.blockSum3, B.iso_map, OrderIso.apply_symm_apply,
    blockSum_map_fromCols_eq_sup]

theorem equiv_matrix_mul_symm {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (f : α ≃ β) :
    equivMatrix ℚ f * equivMatrix ℚ f.symm = 1 := by
  ext k k'
  simp only [Matrix.mul_apply, equivMatrix, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (f.symm k')]
  · simp [eq_comm]
  · intro i _ hi
    have : f.symm k' ≠ i := fun e => hi e.symm
    simp [Equiv.symm_apply_eq, this, show ¬ k' = f i from fun e => hi (by rw [e]; simp)]
  · simp

section weightedSimplex
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem reg_selection_matrix_inl2 : reg2 b (selectionMatrix L (Sum.inl : κ → κ ⊕ κ')) =
    selectionMatrix ℚ (Sum.inl : κ × D → κ × D ⊕ κ' × D) * equivMatrix ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl (k, a))]
  · rcases j with j | j
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [reg2, selectionMatrix, equivMatrix, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [reg2, selectionMatrix, equivMatrix, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [reg2, selectionMatrix, equivMatrix, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [reg2, selectionMatrix, equivMatrix, Finsupp.single_apply]
    · simp [reg2, selectionMatrix, equivMatrix]
  · intro x _ hx
    simp [selectionMatrix, hx]
  · simp

theorem reg_selection_matrix_inr2 : reg2 b (selectionMatrix L (Sum.inr : κ' → κ ⊕ κ')) =
    selectionMatrix ℚ (Sum.inr : κ' × D → κ × D ⊕ κ' × D) * equivMatrix ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr (k, a))]
  · rcases j with j | j
    · simp [reg2, selectionMatrix, equivMatrix]
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [reg2, selectionMatrix, equivMatrix, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [reg2, selectionMatrix, equivMatrix, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [reg2, selectionMatrix, equivMatrix, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [reg2, selectionMatrix, equivMatrix, Finsupp.single_apply]
  · intro x _ hx
    simp [selectionMatrix, hx]
  · simp

end weightedSimplex

theorem reg_from_cols_one_one {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (ω : Module.Basis D ℤ (𝓞 L)) {κ : Type} [Fintype κ] [DecidableEq κ] :
    reg2 ω (toCoordPolynomial (Matrix.fromCols (1 : Matrix κ κ ℤ) 1) : Matrix κ (κ ⊕ κ) (𝓞 L)) =
      (Matrix.fromCols (1 : Matrix (κ × D) (κ × D) ℤ) 1).submatrix id (Equiv.sumProdDistrib κ κ D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rcases j with j | j <;> rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
    first
          | simp [reg2, Matrix.one_apply, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [reg2, Matrix.one_apply, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [reg2, Matrix.one_apply, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [reg2, Matrix.one_apply, Finsupp.single_apply]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem e_block_sum5 (h : Ext L) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') (S.blockSum S') =
      ArithmeticModel.perm_matrix (Equiv.sumProdDistrib κ κ' h.D).symm (ArithmeticModel.blockSum2 (h.e κ S) (h.e κ' S')) := by
  dsimp only [ArithmeticModel.perm_matrix, ArithmeticModel.blockSum2]
  rw [SubmoduleModel.Sub.map_eq_comap_of_inverse (s := equivMatrix ℚ (Equiv.sumProdDistrib κ κ' h.D))
      (by simpa using equiv_matrix_mul_symm (Equiv.sumProdDistrib κ κ' h.D).symm)
      (equiv_matrix_mul_symm (Equiv.sumProdDistrib κ κ' h.D)),
    SubmoduleModel.Sub.prod_eq_inf_comap, SubmoduleModel.Sub.prod_eq_inf_comap, map_inf, h.baseCompat2, h.baseCompat2, SubmoduleModel.Sub.comap_inf2, SubmoduleModel.Sub.comap_comap2,
    SubmoduleModel.Sub.comap_comap2, reg_selection_matrix_inl2, reg_selection_matrix_inr2]

theorem map_fromCols_one_one {O K : Type} [CommRing O] [CommRing K] (ι : O →+* K) {κ : Type} [DecidableEq κ] :
    ((toCoordPolynomial (O := O) (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)).map ι : Matrix κ (κ ⊕ κ) K) =
      Matrix.fromCols (1 : Matrix κ κ K) 1 := by
  ext i j
  rcases j with j | j <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem localJoinDefect_ne_top (h : LocalExpansionData L) {κ : Type} [Fintype κ] [DecidableEq κ] (S S' : h.W.M.Sub κ)
    (hS : h.W.Generated S) (hS' : h.W.Generated S') (p : Place2 L) : (h.matrixBlock p).localJoinDefect S S' ≠ ∞ := by
  classical
  have hX : h.A.Generated (ArithmeticModel.blockSum2 (h.e κ S) (h.e κ S')) := ArithmeticModel.generated_direct_sum (h.generated_e S hS) (h.generated_e S' hS')
  have hfin : h.A.globalMapDefect (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1)
      (ArithmeticModel.blockSum2 (h.e κ S) (h.e κ S')) ≠ ∞ := h.deg.summable _ _ hX
  have hA : h.A.localMapDefect p.1.P (reg2 h.ω (toCoordPolynomial (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)))
      (h.e (κ ⊕ κ) (S.blockSum S')) =
        h.A.localMapDefect p.1.P (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1)
          (ArithmeticModel.blockSum2 (h.e κ S) (h.e κ S')) := by
    rw [e_block_sum5, reg_from_cols_one_one]
    exact ArithmeticModel.extendedLocalDefect_reindex p.1.P (Equiv.sumProdDistrib κ κ h.D).symm (Equiv.refl _) _ _
  have hle := h.base_change3 p.1.P {p} (fun q hq => by rw [Finset.mem_singleton.1 hq])
    (toCoordPolynomial (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) (S.blockSum S')
  rw [Finset.sum_singleton, hA] at hle
  rw [localJoinDefect_eq_tau_fromCols]
  exact ne_top_of_le_ne_top (ArithmeticModel.extendedLocalDefect_ne_top p.1.P hfin) hle

end JoinDefectFiniteness
end ZeroEstimates.Field
