/- Reading edition
Develops algebra of shift and truncation matrices from powers of X, their effect on comaps
and dimensions, and computes the dimension of the block jet family as b times summed
growth rates.
-/

module

public import P.Zeta.S.SampledJetSpacesAndLocalWeights

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial

namespace ShiftMatrices

section OptionEquivalence

variable {A : Type} [CommRing A]

theorem mult_X_pow_mul (a c i j e : ℕ) (h : c + j ≤ i) :
    multMatrix (Polynomial.X ^ a : A[X]) i e * multMatrix (Polynomial.X ^ c) j i = multMatrix (Polynomial.X ^ (a + c)) j e := by
  ext r n
  erw [Matrix.mul_apply]
  simp only [multMatrix, ← pow_add, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single ⟨c + n, by have := n.isLt; omega⟩]
  · simp [add_assoc]
  · intro m _ hm
    have hm' : (m : ℕ) ≠ c + n := fun h' => hm (Fin.ext h')
    simp [hm']
  · simp

theorem trunc_mul_X_pow_eq_zero (b c i j : ℕ) (h : b ≤ c) :
    trunc A b i * multMatrix (Polynomial.X ^ c : A[X]) j i = 0 := by
  ext r n
  erw [Matrix.mul_apply]
  simp only [trunc, multMatrix, ← pow_add, Polynomial.coeff_X_pow, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hr := r.isLt
  by_cases h1 : (r : ℕ) = m
  · have h2 : ¬ ((m : ℕ) = c + n) := by omega
    simp [h2]
  · simp [h1]

theorem shift_select_mul_X_pow_eq_one (a i e : ℕ) (h : a + i ≤ e) :
    selectionMatrix A (fun m : Fin i => (⟨a + m, by have := m.isLt; omega⟩ : Fin e)) * multMatrix (Polynomial.X ^ a : A[X]) i e = 1 := by
  ext m n
  erw [Matrix.mul_apply]
  simp only [selectionMatrix, multMatrix, ← pow_add, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single ⟨a + m, by have := m.isLt; omega⟩]
  · simp [Matrix.one_apply, Fin.ext_iff]
  · intro r _ hr
    simp [hr]
  · simp

theorem mult_X_pow_zero_eq_one (e : ℕ) : multMatrix (Polynomial.X ^ 0 : A[X]) e e = 1 := by
  ext r n
  simp [multMatrix, Polynomial.coeff_X_pow, Matrix.one_apply, Fin.ext_iff]

end OptionEquivalence

section Auxiliary23

variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem comap_X_pow_bot2 (a i e : ℕ) (h : a + i ≤ e) :
    ((⊥ : M.Sub (Fin e)).comap2 (multMatrix (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin i)) = ⊥ := by
  refine le_antisymm ?_ bot_le
  calc ((⊥ : M.Sub (Fin e)).comap2 (multMatrix (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin i))
      ≤ (((⊥ : M.Sub (Fin i)).comap2
          (selectionMatrix K (fun m : Fin i => (⟨a + m, by have := m.isLt; omega⟩ : Fin e)))).comap2
          (multMatrix (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin i)) := SubmoduleModel.Sub.comap_mono2 _ bot_le
    _ = ⊥ := by rw [SubmoduleModel.Sub.comap_comap2, shift_select_mul_X_pow_eq_one a i e h, SubmoduleModel.Sub.comap_one]

theorem dim_map_X_pow (a i e : ℕ) (h : a + i ≤ e) (S : M.Sub (Fin i)) :
    FiniteRankModel.size2 (S.map (multMatrix (Polynomial.X ^ a : K[X]) i e) : M.Sub (Fin e)) = FiniteRankModel.size2 S := by
  have hl := FiniteRankModel.dim_eq_map_add_ker (multMatrix (Polynomial.X ^ a : K[X]) i e) S
  rw [comap_X_pow_bot2 a i e h, inf_bot_eq, FiniteRankModel.dim_bot, add_zero] at hl
  exact hl.symm

theorem comap_sup_map_of_injective {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι K}
    (ht : ((⊥ : M.Sub κ).comap2 t : M.Sub ι) = ⊥) (T : M.Sub κ) (K₀ : M.Sub ι) :
    ((T ⊔ K₀.map t).comap2 t : M.Sub ι) = T.comap2 t ⊔ K₀ := by
  have hinj : ∀ S : M.Sub ι, ((S.map t).comap2 t : M.Sub ι) = S := fun S => by
    rw [SubmoduleModel.Sub.comap_map_eq2, ht, sup_bot_eq]
  calc ((T ⊔ K₀.map t).comap2 t : M.Sub ι)
      = ((((T ⊔ K₀.map t).comap2 t : M.Sub ι).map t).comap2 t : M.Sub ι) := (hinj _).symm
    _ = (((T.comap2 t ⊔ K₀ : M.Sub ι)).map t).comap2 t := by
        rw [SubmoduleModel.Sub.map_comap_eq2, SubmoduleModel.Sub.map_sup2, SubmoduleModel.Sub.map_comap_eq2,
          (inf_sup_assoc_of_le T (SubmoduleModel.Sub.map_mono2 t (le_top : K₀ ≤ ⊤)))]
    _ = T.comap2 t ⊔ K₀ := hinj _

theorem comap_trunc_bot_eq_map (b i : ℕ) (hb : b ≤ i) :
    ((⊥ : M.Sub (Fin b)).comap2 (trunc K b i) : M.Sub (Fin i)) =
      (⊤ : M.Sub (Fin (i - b))).map (multMatrix (Polynomial.X ^ b : K[X]) (i - b) i) := by
  refine le_antisymm ?_ ?_
  · rw [SubmoduleModel.Sub.le_iff_pointwise]
    intro x hx
    rw [SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.val_bot2, Submodule.mem_bot] at hx
    rw [SubmoduleModel.Sub.mem_map2]
    refine ⟨fun m => x ⟨m + b, by have := m.isLt; omega⟩, by simp, ?_⟩
    funext r
    rw [arithmeticAction_apply]
    simp only [multMatrix, ← pow_add, Polynomial.coeff_X_pow]
    by_cases hr : b ≤ (r : ℕ)
    · rw [Finset.sum_eq_single ⟨r - b, by have := r.isLt; omega⟩]
      · rw [ite_eq_left (by dsimp only; omega), one_smul]
        congr 1
        ext
        dsimp only
        omega
      · intro m _ hm
        rw [ite_eq_right, zero_smul]
        intro h'
        apply hm
        ext
        dsimp only
        omega
      · simp
    · rw [Finset.sum_eq_zero fun m _ => by rw [ite_eq_right (by omega), zero_smul]]
      have h0 := congrFun hx ⟨r, by omega⟩
      rw [arithmeticAction_apply, Finset.sum_eq_single r] at h0
      · simpa [trunc] using h0.symm
      · intro m _ hm
        rw [trunc, ite_eq_right, zero_smul]
        intro h'
        exact hm (Fin.ext h'.symm)
      · simp
  · rw [SubmoduleModel.Sub.map_le_iff_le_comap2, SubmoduleModel.Sub.comap_comap2, trunc_mul_X_pow_eq_zero b b i (i - b) le_rfl,
      SubmoduleModel.Sub.comap_zero2]

theorem jets_comap_X_pow (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {q e : ℕ}
    (h : q ≤ e) : (𝔟.jets g e).comap2 (multMatrix (Polynomial.X ^ (e - q) : K[X]) q e) = 𝔟.jets g q := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  exact 𝔟.comap_X_pow_jets hg q n

end Auxiliary23

theorem block_index_bounds {radius8 b i : ℕ} (hBDvd : b ∣ 2 * radius8) (hi : i ∈ sampledJetOrders radius8 b) :
    b ≤ i ∧ i ≤ 2 * radius8 := by
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hi
  rw [Finset.mem_Icc] at ht
  refine ⟨Nat.le_mul_of_pos_left b (by omega), ?_⟩
  calc t * b ≤ 2 * radius8 / b * b := Nat.mul_le_mul_right b ht.2
    _ = 2 * radius8 := Nat.div_mul_cancel hBDvd

theorem block_index_gap {radius8 b i j : ℕ} (hj : j ∈ sampledJetOrders radius8 b) (hi : i ∈ sampledJetOrders radius8 b) (h : j < i) :
    j + b ≤ i := by
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hj
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hi
  have hst : s < t := Nat.lt_of_mul_lt_mul_right h
  calc s * b + b = (s + 1) * b := by ring
    _ ≤ t * b := Nat.mul_le_mul_right b hst

end ShiftMatrices

namespace UniformNodeData

variable {A : ArithmeticModel} {k : ℕ} (F : UniformNodeData A k)

open ShiftMatrices in
theorem block_family_comap_trunc {b : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * F.radius8) {B : ℕ → SaturatedFamily A.M} (hB : Antitone B)
    (hfin : ∀ i, (B i).HasFiniteDegree) (v : Fin k) {i : ℕ} (hi : i ∈ sampledJetOrders F.radius8 b) :
    (((F.nodeJetSubspace b B v).comap2 (multMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.radius8 - i)) i (2 * F.radius8))).map
        (trunc ℚ b i) : A.M.Sub (Fin b)) = (B i).jets (F.E.g v) b := by
  have hg : (F.E.g v).det ≠ 0 := F.E.det v
  obtain ⟨hIndexLe6, hIndexEq12⟩ := block_index_bounds hBDvd hi
  apply le_antisymm
  · have key : F.nodeJetSubspace b B v ≤ (B i).jets (F.E.g v) (2 * F.radius8) ⊔
        (((⊥ : A.M.Sub (Fin b)).comap2 (trunc ℚ b i) : A.M.Sub (Fin i)).map
          (multMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.radius8 - i)) i (2 * F.radius8)) : A.M.Sub (Fin (2 * F.radius8))) := by
      unfold UniformNodeData.nodeJetSubspace sampledJetSpace
      refine iSup₂_le fun j hj => ?_
      obtain ⟨hbj, hbjAux⟩ := block_index_bounds hBDvd hj
      rcases le_or_gt i j with hij | hji
      · refine le_sup_of_le_left ?_
        rw [SubmoduleModel.Sub.map_le_iff_le_comap2, jets_comap_X_pow (B i) hg hbjAux]
        exact SaturatedFamily.jets_mono (hB hij) _ _
      · refine le_sup_of_le_right ?_
        have hJLe := block_index_gap hj hi hji
        calc _ ≤ ((⊤ : A.M.Sub (Fin j)).map (multMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.radius8 - j)) j (2 * F.radius8)) :
                A.M.Sub (Fin (2 * F.radius8))) := SubmoduleModel.Sub.map_mono2 _ le_top
          _ = (((⊤ : A.M.Sub (Fin j)).map (multMatrix ((Polynomial.X : ℚ[X]) ^ (i - j)) j i) : A.M.Sub (Fin i)).map
                (multMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.radius8 - i)) i (2 * F.radius8)) : A.M.Sub (Fin (2 * F.radius8))) := by
              rw [SubmoduleModel.Sub.map_map2]
              erw [mult_X_pow_mul (2 * F.radius8 - i) (i - j) i j (2 * F.radius8) (by omega)]
              rw [show 2 * F.radius8 - i + (i - j) = 2 * F.radius8 - j by omega]
          _ ≤ _ := by
              refine SubmoduleModel.Sub.map_mono2 _ ?_
              rw [SubmoduleModel.Sub.map_le_iff_le_comap2, SubmoduleModel.Sub.comap_comap2]
              erw [trunc_mul_X_pow_eq_zero b (i - j) i j (by omega)]
              rw [SubmoduleModel.Sub.comap_zero2]
    have hK := comap_sup_map_of_injective (M := A.M)
      (comap_X_pow_bot2 (2 * F.radius8 - i) i (2 * F.radius8) (by omega))
      ((B i).jets (F.E.g v) (2 * F.radius8)) ((⊥ : A.M.Sub (Fin b)).comap2 (trunc ℚ b i))
    rw [jets_comap_X_pow (B i) hg hIndexEq12] at hK
    calc _ ≤ ((((B i).jets (F.E.g v) i ⊔ (⊥ : A.M.Sub (Fin b)).comap2 (trunc ℚ b i))).map
            (trunc ℚ b i) : A.M.Sub (Fin b)) :=
          SubmoduleModel.Sub.map_mono2 _ ((SubmoduleModel.Sub.comap_mono2 _ key).trans hK.le)
      _ ≤ _ := by
          rw [SubmoduleModel.Sub.map_sup2, (B i).map_trunc_jets hg hIndexLe6]
          exact sup_le le_rfl (((SubmoduleModel.Sub.map_le_iff_le_comap2 (B := ⊥)).2 le_rfl).trans bot_le)
  · rw [← (B i).map_trunc_jets hg hIndexLe6]
    refine SubmoduleModel.Sub.map_mono2 _ (SubmoduleModel.Sub.map_le_iff_le_comap2.1 ?_)
    unfold UniformNodeData.nodeJetSubspace sampledJetSpace
    exact le_iSup₂_of_le (f := fun j (_ : j ∈ sampledJetOrders F.radius8 b) =>
      (((B j).jets (F.E.g v) j).map (multMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.radius8 - j)) j (2 * F.radius8)) :
        A.M.Sub (Fin (2 * F.radius8)))) i hi le_rfl

open ShiftMatrices in
theorem dim_block_family_eq {b : ℕ} (hb : 1 ≤ b) (hBDvd : b ∣ 2 * F.radius8) {B : ℕ → SaturatedFamily A.M} (hB : Antitone B)
    (hfin : ∀ i, (B i).HasFiniteDegree) (v : Fin k) :
    FiniteRankModel.size2 (F.nodeJetSubspace b B v) = b * ∑ i ∈ sampledJetOrders F.radius8 b, (B i).growthRate := by
  have hg : (F.E.g v).det ≠ 0 := F.E.det v
  have hm : 2 * F.radius8 / b * b = 2 * F.radius8 := Nat.div_mul_cancel hBDvd
  have step : ∀ s, s ≤ 2 * F.radius8 / b →
      FiniteRankModel.size2 (F.nodeJetSubspace b B v ⊓ ((⊤ : A.M.Sub (Fin (s * b))).map
        (multMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.radius8 - s * b)) (s * b) (2 * F.radius8)) : A.M.Sub (Fin (2 * F.radius8))))
        = b * ∑ t ∈ Finset.Icc 1 s, (B (t * b)).growthRate := by
    intro s
    induction s with
    | zero =>
      intro _
      have hZeroCase : ∀ j, j = 0 →
          ((⊤ : A.M.Sub (Fin j)).map (multMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.radius8 - j)) j (2 * F.radius8)) :
            A.M.Sub (Fin (2 * F.radius8))) = ⊥ := by
        rintro j rfl
        have h0 : (⊤ : A.M.Sub (Fin 0)) = ⊥ := by
          ext x
          simp only [SubmoduleModel.Sub.val_top, SubmoduleModel.Sub.val_bot2, Submodule.mem_top, Submodule.mem_bot, true_iff]
          exact Subsingleton.elim _ _
        rw [h0, SubmoduleModel.Sub.map_bot2]
      rw [hZeroCase _ (Nat.zero_mul b), inf_bot_eq, FiniteRankModel.dim_bot]
      simp
    | succ s ih =>
      intro hs
      have e1 : (s + 1) * b = s * b + b := by ring
      have hi : (s + 1) * b ∈ sampledJetOrders F.radius8 b :=
        Finset.mem_image.2 ⟨s + 1, Finset.mem_Icc.2 ⟨by omega, hs⟩, rfl⟩
      obtain ⟨hIndexLe6, hIndexEq12⟩ := block_index_bounds hBDvd hi
      have hMulCase : ∀ j, j = s * b →
          F.nodeJetSubspace b B v ⊓ ((⊤ : A.M.Sub (Fin j)).map (multMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.radius8 - j)) j (2 * F.radius8)) :
            A.M.Sub (Fin (2 * F.radius8))) =
          F.nodeJetSubspace b B v ⊓ ((⊤ : A.M.Sub (Fin (s * b))).map
            (multMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.radius8 - s * b)) (s * b) (2 * F.radius8)) : A.M.Sub (Fin (2 * F.radius8))) := by
        rintro j rfl
        rfl
      have hC : F.nodeJetSubspace b B v ⊓ ((⊤ : A.M.Sub (Fin ((s + 1) * b))).map
            (multMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.radius8 - (s + 1) * b)) ((s + 1) * b) (2 * F.radius8)) :
              A.M.Sub (Fin (2 * F.radius8))) =
          (((F.nodeJetSubspace b B v).comap2 (multMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.radius8 - (s + 1) * b)) ((s + 1) * b) (2 * F.radius8)) :
            A.M.Sub (Fin ((s + 1) * b))).map
            (multMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.radius8 - (s + 1) * b)) ((s + 1) * b) (2 * F.radius8))) := by
        rw [SubmoduleModel.Sub.map_comap_eq2, inf_comm]
      have e2 : ((((F.nodeJetSubspace b B v).comap2
            (multMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.radius8 - (s + 1) * b)) ((s + 1) * b) (2 * F.radius8)) :
              A.M.Sub (Fin ((s + 1) * b))) ⊓ (⊥ : A.M.Sub (Fin b)).comap2 (trunc ℚ b ((s + 1) * b))).map
            (multMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.radius8 - (s + 1) * b)) ((s + 1) * b) (2 * F.radius8)) :
              A.M.Sub (Fin (2 * F.radius8))) =
          F.nodeJetSubspace b B v ⊓ ((⊤ : A.M.Sub (Fin (s * b))).map
            (multMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.radius8 - s * b)) (s * b) (2 * F.radius8)) : A.M.Sub (Fin (2 * F.radius8))) := by
        rw [comap_trunc_bot_eq_map b _ hIndexLe6, inf_comm, SubmoduleModel.Sub.map_inf_comap, SubmoduleModel.Sub.map_map2]
        erw [mult_X_pow_mul (2 * F.radius8 - (s + 1) * b) b ((s + 1) * b) ((s + 1) * b - b) (2 * F.radius8) (by omega)]
        rw [show 2 * F.radius8 - (s + 1) * b + b = 2 * F.radius8 - ((s + 1) * b - b) by omega, inf_comm]
        exact hMulCase _ (by omega)
      rw [hC, dim_map_X_pow _ _ _ (by omega), FiniteRankModel.dim_eq_map_add_ker (trunc ℚ b ((s + 1) * b)),
        F.block_family_comap_trunc hb hBDvd hB hfin v hi, (B _).val_jet hg b,
        ← dim_map_X_pow (M := A.M) (2 * F.radius8 - (s + 1) * b) ((s + 1) * b) (2 * F.radius8) (by omega) (_ ⊓ _),
        e2, ih (by omega), Finset.sum_Icc_succ_top (by omega : 1 ≤ s + 1)]
      ring
  have hTopCase : ∀ j, j = 2 * F.radius8 →
      F.nodeJetSubspace b B v ⊓ ((⊤ : A.M.Sub (Fin j)).map (multMatrix ((Polynomial.X : ℚ[X]) ^ (2 * F.radius8 - j)) j (2 * F.radius8)) :
        A.M.Sub (Fin (2 * F.radius8))) = F.nodeJetSubspace b B v := by
    rintro j rfl
    rw [Nat.sub_self]
    erw [mult_X_pow_zero_eq_one]
    rw [SubmoduleModel.Sub.map_one2, inf_top_eq]
  rw [← hTopCase _ hm, step _ le_rfl, sampledJetOrders,
    Finset.sum_image fun x _ y _ h => Nat.eq_of_mul_eq_mul_right hb h]

end UniformNodeData

end ZetaTheory.Probabilistic
