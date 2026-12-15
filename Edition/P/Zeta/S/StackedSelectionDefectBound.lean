/- Reading edition
Proves selection matrix and integer cast identities, then bounds the local map defect of a
stacked subspace after modifying one component by a p-adic valuation times a dimension
drop.
-/

module

public import P.Zeta.L.LocalDefectAndRelativeIndexLemmas

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic.InterpolationInjectivity

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel Matrix
open scoped ENNReal

variable {A : ArithmeticModel} {ι J κ : Type} [Fintype ι] [Fintype J] [Fintype κ] [DecidableEq ι] [DecidableEq J]

theorem selection_mul_transpose_eq_one (v : J) :
    selectionMatrix ℤ (fun i : ι => (i, v)) * (selectionMatrix ℤ (fun i : ι => (i, v)))ᵀ = 1 := by
  ext i i'
  rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (i, v)]
  · by_cases h : i = i' <;> simp [selectionMatrix, Matrix.transpose_apply, h]
  · intro b _ hb
    simp [selectionMatrix, Matrix.transpose_apply, hb]
  · simp

theorem int_matrix_cast_smul (c : ℤ) (t : Matrix κ ι ℤ) : intMatrixCast ℚ (c • t) = (c : ℚ) • intMatrixCast ℚ t := by
  ext i j
  simp [intMatrixCast, Matrix.map_apply, Matrix.smul_apply]

theorem intMatrixCast_selection2 {μ : Type} (f : μ → ι) : intMatrixCast ℚ (selectionMatrix ℤ f) = selectionMatrix ℚ f := by
  ext i j
  by_cases h : j = f i <;> simp [intMatrixCast, selectionMatrix, h]

theorem intMatrixCast_mul3 {μ : Type} (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    intMatrixCast ℚ (s * t) = intMatrixCast ℚ s * intMatrixCast ℚ t := by
  ext i j
  simp [intMatrixCast, Matrix.mul_apply]

theorem map_stack_smul_selection_le (c : ℤ) (v : J) (T : J → A.M.Sub ι) :
    (SubmoduleModel.Sub.stack T).map (intMatrixCast ℚ (c • selectionMatrix ℤ (fun i : ι => (i, v)))) ≤ T v := by
  rw [int_matrix_cast_smul, intMatrixCast_selection2, SubmoduleModel.Sub.le_iff_pointwise]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
  rw [arithmeticAction_smul_apply, arithmeticAction_selection_apply]
  exact (T v).1.smul_mem _ (SubmoduleModel.Sub.mem_pi2.1 hx v)

theorem map_component_le_stack (v : J) (T : J → A.M.Sub ι) :
    (T v).map (intMatrixCast ℚ (selectionMatrix ℤ (fun i : ι => (i, v)))ᵀ) ≤ SubmoduleModel.Sub.stack T := by
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
  refine SubmoduleModel.Sub.mem_pi2.2 fun j => ?_
  by_cases hj : j = v
  · subst hj
    convert hx using 1
    funext i
    rw [arithmeticAction_apply, Finset.sum_eq_single i]
    · simp [intMatrixCast, selectionMatrix, Matrix.transpose_apply, Matrix.map_apply]
    · intro b _ hb
      simp [intMatrixCast, selectionMatrix, Matrix.transpose_apply, Matrix.map_apply, Ne.symm hb]
    · simp
  · have h0 : (fun i => act2 A.M.W (intMatrixCast ℚ (selectionMatrix ℤ (fun i : ι => (i, v)))ᵀ) x (i, j)) = 0 := by
      funext i
      rw [arithmeticAction_apply]
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [intMatrixCast, selectionMatrix, Matrix.transpose_apply, Matrix.map_apply, hj]
    rw [h0]
    exact (T j).1.zero_mem

theorem map_stack_inf_comap_le (P : Matrix κ (ι × J) ℤ) (Q : Matrix ι κ ℤ) {c : ℤ} (hc : c ≠ 0) (v : J)
    (hQ : Q * P = c • selectionMatrix ℤ (fun i : ι => (i, v))) (T T' : J → A.M.Sub ι)
    (hoff : ∀ w, w ≠ v → T' w = T w) :
    (SubmoduleModel.Sub.stack T).map (intMatrixCast ℚ P) ⊓ (T' v).comap2 (intMatrixCast ℚ Q) ≤ (SubmoduleModel.Sub.stack T').map (intMatrixCast ℚ P) := by
  rw [SubmoduleModel.Sub.le_iff_pointwise]
  intro y hy
  rw [SubmoduleModel.Sub.val_inf, Submodule.mem_inf] at hy
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨x, hx, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy1
  refine SubmoduleModel.Sub.mem_map2.2 ⟨x, ?_, rfl⟩
  have h2 := SubmoduleModel.Sub.mem_comap2.1 hy2
  rw [← arithmeticAction_mul_apply, ← intMatrixCast_mul3, hQ, int_matrix_cast_smul, intMatrixCast_selection2, arithmeticAction_smul_apply, arithmeticAction_selection_apply] at h2
  have hcCastNeZero : (c : ℚ) ≠ 0 := Int.cast_ne_zero.2 hc
  have h3 : x ∘ (fun i : ι => (i, v)) ∈ (T' v).1 := by
    have h4 := (T' v).1.smul_mem ((c : ℚ)⁻¹) h2
    rwa [smul_smul, inv_mul_cancel₀ hcCastNeZero, one_smul] at h4
  refine SubmoduleModel.Sub.mem_pi2.2 fun j => ?_
  by_cases hj : j = v
  · subst hj
    exact h3
  · rw [hoff j hj]
    exact SubmoduleModel.Sub.mem_pi2.1 hx j

theorem mem_sup_iff_exists_add {R N : Type*} [Ring R] [AddCommGroup N] (inst : Module R N) {p q : Submodule R N}
    {x : N} : x ∈ p ⊔ q ↔ ∃ y ∈ p, ∃ z ∈ q, y + z = x :=
  Submodule.mem_sup

theorem sub_mem_of_mem {R N : Type*} [Ring R] [AddCommGroup N] (inst : Module R N) {p : Submodule R N} {x y : N}
    (hx : x ∈ p) (hy : y ∈ p) : x - y ∈ p :=
  p.sub_mem hx hy

theorem rel_mono_left (T : Closed2) {U U' V : T.Sub ι} (h : U ≤ U') : T.rel U V ≤ T.rel U' V := by
  have h1 := MeasuredSystem.rel_inf_le _ U' V U
  rwa [inf_eq_right.2 h, inf_comm, T.rel_refl] at h1

theorem rel_anti_right (T : Closed2) {U V V' : T.Sub ι} (h : V ≤ V') : T.rel U V' ≤ T.rel U V := by
  calc T.rel U V' ≤ T.rel U V + T.rel V V' := MeasuredSystem.rel_triangle _ _ _ _
    _ = T.rel U V := by rw [T.rel_eq_zero_of_le h, add_zero]

theorem localMapDefect_le_add_padic (ℓ : Nat.Primes) (P : Matrix κ (ι × J) ℤ) (Q : Matrix ι κ ℤ) {c : ℤ} (hc : c ≠ 0)
    (v : J) (hQ : Q * P = c • selectionMatrix ℤ (fun i : ι => (i, v))) (T T' : J → A.M.Sub ι)
    (hoff : ∀ w, w ≠ v → T' w = T w) (hle : T' v ≤ T v) :
    A.localMapDefect ℓ P (SubmoduleModel.Sub.stack T) ≤ A.localMapDefect ℓ P (SubmoduleModel.Sub.stack T') +
      ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (FiniteRankModel.size2 (T v) - FiniteRankModel.size2 (T' v))) := by
  classical
  have hStackLe : SubmoduleModel.Sub.stack T' ≤ SubmoduleModel.Sub.stack T := SubmoduleModel.Sub.pi_mono2 fun w => by
    by_cases hw : w = v
    · subst hw
      exact hle
    · rw [hoff w hw]
  set placeT := (A.pl ℓ).T with hCountBound
  set X := A.placeImage ℓ ((SubmoduleModel.Sub.stack T).map (intMatrixCast ℚ P)) with hX
  set X' := A.placeImage ℓ ((SubmoduleModel.Sub.stack T').map (intMatrixCast ℚ P)) with hX'
  set frobMap := (A.placeImage ℓ (SubmoduleModel.Sub.stack T)).map P with hB1
  set frobMapSub := (A.placeImage ℓ (SubmoduleModel.Sub.stack T')).map P with hEvalEq2
  set C := A.placeImage ℓ (T' v) with hC
  set frobLiftAt := A.placeImage ℓ (T v) with hTAux2
  set D := frobMap.map Q ⊔ C with hD
  have hLiftLeX : frobMap ≤ X := A.map_frobenius_lift2 ℓ P _
  have hMapLeLift : frobMapSub ≤ frobMap := SubmoduleModel.Sub.map_mono2 P ((A.placeImage ℓ).monotone hStackLe)
  have h2 : placeT.rel (frobMap ⊔ X') frobMap ≤ placeT.rel X' frobMapSub := by
    have e1 : placeT.rel (frobMap ⊔ X') frobMap = placeT.rel X' frobMap := by
      have h := placeT.rel_map (1 : Matrix κ κ ℤ) X' frobMap
      rw [SubmoduleModel.Sub.map_one2, SubmoduleModel.Sub.comap_one] at h
      rw [sup_comm]
      exact h
    rw [e1]
    exact rel_anti_right placeT hMapLeLift
  have hInfComapLe : X ⊓ D.comap2 Q ≤ frobMap ⊔ X' := by
    rw [SubmoduleModel.Sub.le_iff_pointwise]
    intro x hx
    rw [SubmoduleModel.Sub.val_inf] at hx
    obtain ⟨hxX, hxD⟩ := hx
    have hQxMemD := SubmoduleModel.Sub.mem_comap2.1 hxD
    rw [hD, SubmoduleModel.Sub.val_sup] at hQxMemD
    obtain ⟨y, hy, z, hz, hyz⟩ := (mem_sup_iff_exists_add _).1 hQxMemD
    obtain ⟨b, hb, rfl⟩ := SubmoduleModel.Sub.mem_map2.1 hy
    have hxb : x - b ∈ (X ⊓ C.comap2 Q).1 := by
      rw [SubmoduleModel.Sub.val_inf]
      refine ⟨sub_mem_of_mem _ hxX (SubmoduleModel.Sub.le_iff_pointwise.1 hLiftLeX hb), ?_⟩
      refine SubmoduleModel.Sub.mem_comap2.2 ?_
      rw [map_sub]
      convert hz using 1
      rw [← hyz]
      abel
    have hXC : X ⊓ C.comap2 Q ≤ X' := by
      rw [hX, hC, ← A.frobeniusLift_comap ℓ Q]
      exact (A.placeImage ℓ).monotone (map_stack_inf_comap_le P Q hc v hQ T T' hoff)
    rw [SubmoduleModel.Sub.val_sup]
    exact (mem_sup_iff_exists_add _).2 ⟨b, hb, x - b, SubmoduleModel.Sub.le_iff_pointwise.1 hXC hxb, by abel⟩
  have hCLeLift : C ≤ frobLiftAt := (A.placeImage ℓ).monotone hle
  have hMapXLe : X.map Q ≤ frobLiftAt := by
    refine (A.map_frobenius_lift2 ℓ Q _).trans ?_
    rw [SubmoduleModel.Sub.map_map2, ← intMatrixCast_mul3, hQ]
    exact (A.placeImage ℓ).monotone (map_stack_smul_selection_le c v T)
  have hMapQLeLift : frobMap.map Q ≤ frobLiftAt := by
    rw [hB1, SubmoduleModel.Sub.map_map2, hQ]
    exact (A.map_frobenius_lift2 ℓ _ _).trans ((A.placeImage ℓ).monotone (map_stack_smul_selection_le c v T))
  have hLiftMem : frobLiftAt ∈ placeT.C ι := (A.pure2 ℓ (T v)).1.1
  have hCMem : C ∈ placeT.C ι := (A.pure2 ℓ (T' v)).1.1
  have hE : placeT.scale2 (padicValInt ℓ c) frobLiftAt ≤ frobMap.map Q := by
    rw [← A.shiftOverlap ℓ frobLiftAt hLiftMem c hc]
    have hm : c • (1 : Matrix ι ι ℤ) = Q * (P * (selectionMatrix ℤ (fun i : ι => (i, v)))ᵀ) := by
      rw [← Matrix.mul_assoc, hQ, Matrix.smul_mul, selection_mul_transpose_eq_one]
    rw [hm, ← SubmoduleModel.Sub.map_map2, ← SubmoduleModel.Sub.map_map2]
    refine SubmoduleModel.Sub.map_mono2 Q (SubmoduleModel.Sub.map_mono2 P ?_)
    exact (A.map_frobenius_lift2 ℓ _ _).trans ((A.placeImage ℓ).monotone (map_component_le_stack v T))
  have h3 : placeT.rel X (frobMap ⊔ X') ≤ ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (FiniteRankModel.size2 (T v) - FiniteRankModel.size2 (T' v))) := by
    calc placeT.rel X (frobMap ⊔ X') ≤ placeT.rel X (X ⊓ D.comap2 Q) := rel_anti_right placeT hInfComapLe
      _ = placeT.rel X (D.comap2 Q) := placeT.rel_refl X _
      _ = placeT.rel (X.map Q ⊔ D) D := (placeT.rel_map Q X D).symm
      _ ≤ placeT.rel frobLiftAt D := rel_mono_left placeT (sup_le hMapXLe (sup_le hMapQLeLift hCLeLift))
      _ ≤ placeT.rel frobLiftAt (C ⊔ placeT.scale2 (padicValInt ℓ c) frobLiftAt) :=
          rel_anti_right placeT (by rw [sup_comm, hD]; exact sup_le_sup_right hE C)
      _ ≤ (padicValInt ℓ c : ℝ≥0∞) * placeT.rel frobLiftAt (C ⊔ placeT.scale2 1 frobLiftAt) := ZetaTheory.Probabilistic.rel_tensor_pow_le_mul placeT hCMem hLiftMem hCLeLift _
      _ = (padicValInt ℓ c : ℝ≥0∞) * ENNReal.ofReal (placeT.growthRate frobLiftAt - placeT.growthRate C) := by
          rw [ZetaTheory.Probabilistic.rel_tensor_one_eq_growth_diff placeT (A.pure2 ℓ (T' v)).1 (A.pure2 ℓ (T v)).1 hCLeLift]
      _ = ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (FiniteRankModel.size2 (T v) - FiniteRankModel.size2 (T' v))) := by
          rw [(A.pure2 ℓ (T v)).2, (A.pure2 ℓ (T' v)).2, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
  show placeT.rel X frobMap ≤ placeT.rel X' frobMapSub + _
  calc placeT.rel X frobMap ≤ placeT.rel X (frobMap ⊔ X') + placeT.rel (frobMap ⊔ X') frobMap := MeasuredSystem.rel_triangle _ _ _ _
    _ ≤ ENNReal.ofReal ((padicValInt ℓ c : ℝ) * (FiniteRankModel.size2 (T v) - FiniteRankModel.size2 (T' v))) + placeT.rel X' frobMapSub :=
        add_le_add h3 h2
    _ = _ := add_comm _ _

end ZetaTheory.Probabilistic.InterpolationInjectivity
