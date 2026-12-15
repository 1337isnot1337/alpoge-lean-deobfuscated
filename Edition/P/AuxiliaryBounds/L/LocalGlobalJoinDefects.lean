/- Reading edition
Expresses local join defects through tau of a doubled identity matrix, computes
regularized selection matrices, and bounds weighted sums of local defects by the global
defect.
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

namespace JoinDefectComparison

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

theorem reg_selection_inl : reg2 b (selectionMatrix L (Sum.inl : κ → κ ⊕ κ')) =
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

theorem reg_selection_inr : reg2 b (selectionMatrix L (Sum.inr : κ' → κ ⊕ κ')) =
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

theorem reg_fromCols_one_one {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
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

theorem e_block_sum4 (h : Ext L) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') (S.blockSum S') =
      ArithmeticModel.perm_matrix (Equiv.sumProdDistrib κ κ' h.D).symm (ArithmeticModel.blockSum2 (h.e κ S) (h.e κ' S')) := by
  dsimp only [ArithmeticModel.perm_matrix, ArithmeticModel.blockSum2]
  rw [SubmoduleModel.Sub.map_eq_comap_of_inverse (s := equivMatrix ℚ (Equiv.sumProdDistrib κ κ' h.D))
      (by simpa using equiv_matrix_mul_symm (Equiv.sumProdDistrib κ κ' h.D).symm)
      (equiv_matrix_mul_symm (Equiv.sumProdDistrib κ κ' h.D)),
    SubmoduleModel.Sub.prod_eq_inf_comap, SubmoduleModel.Sub.prod_eq_inf_comap, map_inf, h.baseCompat2, h.baseCompat2, SubmoduleModel.Sub.comap_inf2, SubmoduleModel.Sub.comap_comap2,
    SubmoduleModel.Sub.comap_comap2, reg_selection_inl, reg_selection_inr]

variable (h : LocalExpansionData L) {κ : Type} [Fintype κ] [DecidableEq κ]

theorem sum_localJoinDefect_le_global (S S' : h.W.M.Sub κ) (hS : h.W.Generated S) (hS' : h.W.Generated S') (s : Finset (Place2 L)) :
    ∑ p ∈ s, h.logPrimeWeight p * ((h.matrixBlock p).localJoinDefect S S').toReal ≤
      (∑' ℓ : Nat.Primes, Real.log ℓ * h.A.localJoinDefect ℓ (h.e κ S) (h.e κ S')) / Fintype.card h.D := by
  classical
  have hd : (0 : ℝ) ≤ Fintype.card h.D := Nat.cast_nonneg _
  have hX : h.A.Generated (ArithmeticModel.blockSum2 (h.e κ S) (h.e κ S')) := ArithmeticModel.generated_direct_sum (h.generated_e S hS) (h.generated_e S' hS')
  have hfin : h.A.globalMapDefect (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1)
      (ArithmeticModel.blockSum2 (h.e κ S) (h.e κ S')) ≠ ∞ := h.deg.summable _ _ hX
  have hA : ∀ ℓ : Nat.Primes, h.A.localMapDefect ℓ (reg2 h.ω (toCoordPolynomial (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)))
      (h.e (κ ⊕ κ) (S.blockSum S')) =
        h.A.localMapDefect ℓ (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1) (ArithmeticModel.blockSum2 (h.e κ S) (h.e κ S')) := by
    intro ℓ
    rw [e_block_sum4, reg_fromCols_one_one]
    exact ArithmeticModel.extendedLocalDefect_reindex ℓ (Equiv.sumProdDistrib κ κ h.D).symm (Equiv.refl _) _ _
  have hsup : ∀ ℓ : Nat.Primes, h.A.localJoinDefect ℓ (h.e κ S) (h.e κ S') =
      (h.A.localMapDefect ℓ (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1)
        (ArithmeticModel.blockSum2 (h.e κ S) (h.e κ S'))).toReal := by
    intro ℓ
    rw [ArithmeticModel.joinDefect_eq_localDefect, ArithmeticModel.localDefect_eq_toReal]
  have hPrimeFiberSumBound : ∀ P : Nat.Primes, ∑ p ∈ s with p.1.P = P, ((h.matrixBlock p).localJoinDefect S S').toReal ≤
      h.A.localJoinDefect P (h.e κ S) (h.e κ S') := by
    intro P
    have hle := h.base_change3 P (s.filter fun p => p.1.P = P) (fun p hp => (Finset.mem_filter.1 hp).2)
      (toCoordPolynomial (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) (S.blockSum S')
    rw [hA] at hle
    have hPrimeFiniteSpec := ArithmeticModel.extendedLocalDefect_ne_top P hfin
    simp only [localJoinDefect_eq_tau_fromCols]
    rw [hsup, ← ENNReal.toReal_sum]
    · exact ENNReal.toReal_mono hPrimeFiniteSpec hle
    · intro p hp
      exact ne_top_of_le_ne_top (ne_top_of_le_ne_top hPrimeFiniteSpec hle)
        (Finset.single_le_sum (f := fun p => (h.matrixBlock p).tau2 (toCoordPolynomial (Matrix.fromCols (1 : Matrix κ κ ℤ) 1))
          (S.blockSum S')) (fun _ _ => zero_le) hp)
  have hnn : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * h.A.localJoinDefect ℓ (h.e κ S) (h.e κ S') := fun ℓ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg
  have hsum : Summable fun ℓ : Nat.Primes => Real.log ℓ * h.A.localJoinDefect ℓ (h.e κ S) (h.e κ S') := by
    simpa only [ArithmeticModel.joinDefect_eq_localDefect] using ArithmeticModel.summable_log_mul_localDefect hfin
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Place2 L => p.1.P) (t := s.image fun p => p.1.P)
    (fun p hp => Finset.mem_image_of_mem _ hp)]
  calc _ = ∑ P ∈ s.image (fun p : Place2 L => p.1.P),
        Real.log P / Fintype.card h.D * ∑ p ∈ s with p.1.P = P, ((h.matrixBlock p).localJoinDefect S S').toReal := by
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Ext.logPrimeWeight, show Real.log ((p.1.P : ℕ) : ℝ) = Real.log ((P : ℕ) : ℝ) by rw [(Finset.mem_filter.1 hp).2]]
    _ ≤ ∑ P ∈ s.image (fun p : Place2 L => p.1.P),
        Real.log P / Fintype.card h.D * h.A.localJoinDefect P (h.e κ S) (h.e κ S') :=
        Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_left (hPrimeFiberSumBound P)
          (div_nonneg (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)) hd)
    _ = (∑ P ∈ s.image (fun p : Place2 L => p.1.P), Real.log P * h.A.localJoinDefect P (h.e κ S) (h.e κ S')) /
        Fintype.card h.D := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun P _ => by ring
    _ ≤ _ := div_le_div_of_nonneg_right (hsum.sum_le_tsum _ fun ℓ _ => hnn ℓ) hd

end JoinDefectComparison
end ZeroEstimates.Field
