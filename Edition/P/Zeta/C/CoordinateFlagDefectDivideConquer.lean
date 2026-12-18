/- Reading edition
Defines block selection matrices for the imported prefix-vanishing subspaces, then
splits the flag defect over two coordinate blocks recursively to bound it by
2 · log 2 · m · |κ| · (⌈log2 m⌉ + 1). It also writes the flag defect as the degree minus
projected degrees plus torsion terms.
-/

module

public import P.Zeta.T.TorsionAndSuccessiveBlockVolumes
import P.Auxiliary.M.MatrixVolumeAndRowSupportBounds

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix

variable {A : ArithmeticModel} (d : DegreeTheory A) {κ : Type} [Fintype κ] [DecidableEq κ]

namespace CoordinateFlag

def firstBlockSelect (κ : Type) (a b : ℕ) : Matrix (Fin a × κ) (Fin (a + b) × κ) ℚ :=
  AuxiliaryTheory.selectionMatrix ℚ fun p : Fin a × κ => (Fin.castAdd b p.1, p.2)

def secondBlockSelect (κ : Type) (a b : ℕ) : Matrix (Fin b × κ) (Fin (a + b) × κ) ℚ :=
  AuxiliaryTheory.selectionMatrix ℚ fun p : Fin b × κ => (Fin.natAdd a p.1, p.2)

omit [Fintype κ] in
theorem coord_proj_eq_selection {m : ℕ} (j : Fin m) : blockProjection (κ := κ) j = AuxiliaryTheory.selectionMatrix ℚ fun k : κ => (j, k) := by
  ext k q
  simp only [blockProjection, AuxiliaryTheory.selectionMatrix, Matrix.of_apply]
  by_cases h : q = (j, k) <;> simp [h]

theorem mem_prefix_vanish_iff {m : ℕ} {G : A.M.Sub (Fin m × κ)} {j : ℕ} {x : Fin m × κ → A.M.W} :
    x ∈ (vanishingPrefix G j).1 ↔ x ∈ G.1 ∧ ∀ p : Fin m × κ, (p.1 : ℕ) < j → x p = 0 := by
  have key : ∀ p : Fin m × κ, AuxiliaryTheory.act2 A.M.W (Matrix.of fun p q : Fin m × κ =>
      if p = q ∧ (p.1 : ℕ) < j then (1 : ℚ) else 0) x p = if (p.1 : ℕ) < j then x p else 0 := by
    intro p
    rw [AuxiliaryTheory.arithmeticAction_apply, Finset.sum_eq_single p]
    · by_cases hp : (p.1 : ℕ) < j <;> simp [hp]
    · intro q _ hq
      simp [Ne.symm hq]
    · simp
  unfold vanishingPrefix
  rw [SubmoduleModel.Sub.val_inf, Submodule.mem_inf, SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.val_bot2, Submodule.mem_bot, funext_iff]
  refine and_congr Iff.rfl (forall_congr' fun p => ?_)
  rw [key, Pi.zero_apply]
  by_cases hp : (p.1 : ℕ) < j <;> simp [hp]

theorem prefix_vanish_generated {m : ℕ} {G : A.M.Sub (Fin m × κ)} (hG : A.Generated G) (j : ℕ) : A.Generated (vanishingPrefix G j) :=
  ArithmeticModel.generated_inf hG (ArithmeticModel.generated_comap _ ArithmeticModel.generated_bot)

theorem prefix_vanish_zero {m : ℕ} (G : A.M.Sub (Fin m × κ)) : vanishingPrefix G 0 = G := by
  refine SubmoduleModel.Sub.ext fun x => ?_
  rw [mem_prefix_vanish_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ hp => absurd hp (Nat.not_lt_zero _)⟩⟩

theorem prefix_vanish_full_eq_bot {m : ℕ} (G : A.M.Sub (Fin m × κ)) : vanishingPrefix G m = ⊥ := by
  refine SubmoduleModel.Sub.ext fun x => ?_
  rw [mem_prefix_vanish_iff, SubmoduleModel.Sub.val_bot2, Submodule.mem_bot]
  constructor
  · rintro ⟨-, h⟩
    funext p
    exact h p p.1.isLt
  · rintro rfl
    exact ⟨zero_mem _, fun _ _ => rfl⟩

theorem prefix_vanish_inf_proj_kernel {m : ℕ} (G : A.M.Sub (Fin m × κ)) (j : Fin m) :
    vanishingPrefix G j ⊓ SubmoduleModel.Sub.comap2 (blockProjection (κ := κ) j) ⊥ = vanishingPrefix G ((j : ℕ) + 1) := by
  refine SubmoduleModel.Sub.ext fun x => ?_
  rw [SubmoduleModel.Sub.val_inf, Submodule.mem_inf, mem_prefix_vanish_iff, mem_prefix_vanish_iff, coord_proj_eq_selection,
    SubmoduleModel.Sub.mem_comap_reindex, SubmoduleModel.Sub.val_bot2, Submodule.mem_bot]
  constructor
  · rintro ⟨⟨hx, h0⟩, h1⟩
    refine ⟨hx, fun p hp => ?_⟩
    rcases Nat.lt_or_ge (p.1 : ℕ) j with h | h
    · exact h0 p h
    · have e : p = (j, p.2) := Prod.ext (Fin.ext (show (p.1 : ℕ) = j by omega)) rfl
      rw [e]
      exact congrFun h1 p.2
  · rintro ⟨hx, h0⟩
    exact ⟨⟨hx, fun p hp => h0 p (by omega)⟩,
      funext fun k => h0 (j, k) (show (j : ℕ) < j + 1 by omega)⟩

theorem prefix_vanish_map_first_block {a b : ℕ} (G : A.M.Sub (Fin (a + b) × κ)) {j : ℕ} (hj : j ≤ a) :
    (vanishingPrefix G j).map (firstBlockSelect κ a b) = vanishingPrefix (G.map (firstBlockSelect κ a b)) j := by
  refine SubmoduleModel.Sub.ext fun y => ?_
  rw [firstBlockSelect, SubmoduleModel.Sub.mem_map_reindex, mem_prefix_vanish_iff, SubmoduleModel.Sub.mem_map_reindex]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_prefix_vanish_iff] at hx
    exact ⟨⟨x, hx.1, rfl⟩, fun p hp => hx.2 (Fin.castAdd b p.1, p.2) hp⟩
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    refine ⟨x, mem_prefix_vanish_iff.2 ⟨hx, fun p hp => ?_⟩, rfl⟩
    have hpa : (p.1 : ℕ) < a := lt_of_lt_of_le hp hj
    have e : (Fin.castAdd b (⟨p.1, hpa⟩ : Fin a), p.2) = p := Prod.ext (Fin.ext rfl) rfl
    rw [← e]
    exact h0 (⟨p.1, hpa⟩, p.2) hp

theorem prefix_vanish_map_second_block {a b : ℕ} (G : A.M.Sub (Fin (a + b) × κ)) (i : ℕ) :
    (vanishingPrefix G (a + i)).map (secondBlockSelect κ a b) = vanishingPrefix ((vanishingPrefix G a).map (secondBlockSelect κ a b)) i := by
  refine SubmoduleModel.Sub.ext fun y => ?_
  rw [secondBlockSelect, SubmoduleModel.Sub.mem_map_reindex, mem_prefix_vanish_iff, SubmoduleModel.Sub.mem_map_reindex]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_prefix_vanish_iff] at hx
    refine ⟨⟨x, mem_prefix_vanish_iff.2 ⟨hx.1, fun p hp => hx.2 p (by omega)⟩, rfl⟩, fun p hp => ?_⟩
    exact hx.2 (Fin.natAdd a p.1, p.2) (show a + (p.1 : ℕ) < a + i by omega)
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    rw [mem_prefix_vanish_iff] at hx
    refine ⟨x, mem_prefix_vanish_iff.2 ⟨hx.1, fun p hp => ?_⟩, rfl⟩
    by_cases ha : (p.1 : ℕ) < a
    · exact hx.2 p ha
    · have hlt := p.1.isLt
      have hpb : (p.1 : ℕ) - a < b := by omega
      have e : (Fin.natAdd a (⟨(p.1 : ℕ) - a, hpb⟩ : Fin b), p.2) = p :=
        Prod.ext (Fin.ext (show a + ((p.1 : ℕ) - a) = p.1 by omega)) rfl
      rw [← e]
      exact h0 (⟨(p.1 : ℕ) - a, hpb⟩, p.2) (show (p.1 : ℕ) - a < i by omega)

theorem rational_volume_selection_le {ι κ' : Type} [Fintype ι] [Fintype κ'] {S : A.M.Sub ι} (hS : A.Generated S)
    {f : κ' → ι} (hf : Function.Injective f) : d.rationalVolume S (AuxiliaryTheory.selectionMatrix ℚ f) ≤ Fintype.card ι * Real.log 2 := by
  classical
  let e : κ' ⊕ {i // i ∉ Set.range f} ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range f))
  have he : ∀ s k, e s = f k ↔ s = Sum.inl k := by
    intro s k
    rcases s with k' | ⟨c, hc⟩
    · have h : e (Sum.inl k') = f k' := rfl
      rw [h, hf.eq_iff]
      constructor
      · rintro rfl
        rfl
      · intro h'
        exact Sum.inl_injective h'
    · have h : e (Sum.inr ⟨c, hc⟩) = c := rfl
      rw [h]
      exact ⟨fun h' => (hc ⟨k, h'.symm⟩).elim, fun h' => nomatch h'⟩
  have hSelectionSubmatrix : (AuxiliaryTheory.selectionMatrix ℚ f).submatrix (Equiv.refl κ').symm e.symm.symm =
      intMatrixCast ℚ (projLeft κ' {i // i ∉ Set.range f}) := by
    ext k s
    simp only [Matrix.submatrix_apply, Equiv.symm_symm, Equiv.refl_symm, Equiv.refl_apply, AuxiliaryTheory.selectionMatrix,
      intMatrixCast, Matrix.map_apply, projLeft]
    by_cases h : s = Sum.inl k
    · have h' : e s = f k := (he s k).2 h
      subst h
      simp [h']
    · have h' : ¬ e s = f k := fun h' => h ((he s k).1 h')
      simp [h, h']
  have h1 := d.rationalVolume_reindex e.symm (Equiv.refl κ') hS (AuxiliaryTheory.selectionMatrix ℚ f)
  rw [hSelectionSubmatrix, d.rationalVolume_intMatrixCast (ArithmeticModel.generated_map (equivMatrix ℚ e.symm) hS)] at h1
  rw [← h1]
  have h2 := MatrixAndDegreeTheory.volume_block_map_le_card_log_two d (ArithmeticModel.generated_map (equivMatrix ℚ e.symm) hS)
  rwa [Fintype.card_congr e] at h2

theorem flag_defect_split_blocks {a b : ℕ} {G : A.M.Sub (Fin (a + b) × κ)} (hG : A.Generated G) :
    successiveBlockVolume d G = d.rationalVolume G (firstBlockSelect κ a b) + successiveBlockVolume d (G.map (firstBlockSelect κ a b)) +
      d.rationalVolume (vanishingPrefix G a) (secondBlockSelect κ a b) + successiveBlockVolume d ((vanishingPrefix G a).map (secondBlockSelect κ a b)) := by
  have hw := prefix_vanish_generated hG
  have h1 : ∀ j : Fin a, d.rationalVolume (vanishingPrefix G (Fin.castAdd b j : ℕ)) (blockProjection (κ := κ) (Fin.castAdd b j)) =
      d.rationalVolume (vanishingPrefix G j) (firstBlockSelect κ a b) - d.rationalVolume (vanishingPrefix G ((j : ℕ) + 1)) (firstBlockSelect κ a b) +
        d.rationalVolume (vanishingPrefix (G.map (firstBlockSelect κ a b)) j) (blockProjection (κ := κ) j) := by
    intro j
    have hm : blockProjection (κ := κ) (Fin.castAdd b j) = blockProjection (κ := κ) j * firstBlockSelect κ a b := by
      rw [coord_proj_eq_selection, coord_proj_eq_selection, firstBlockSelect, AuxiliaryTheory.selection_mul_selection]
      rfl
    have hk := prefix_vanish_inf_proj_kernel G (Fin.castAdd b j)
    simp only [Fin.val_castAdd] at hk ⊢
    have := d.rationalVolume_mul_add_kernel (hw j) (blockProjection (κ := κ) j) (firstBlockSelect κ a b)
    rw [← hm, hk, prefix_vanish_map_first_block G j.isLt.le] at this
    linarith
  have h2 : ∀ i : Fin b, d.rationalVolume (vanishingPrefix G (Fin.natAdd a i : ℕ)) (blockProjection (κ := κ) (Fin.natAdd a i)) =
      d.rationalVolume (vanishingPrefix G (a + i)) (secondBlockSelect κ a b) - d.rationalVolume (vanishingPrefix G (a + i + 1)) (secondBlockSelect κ a b) +
        d.rationalVolume (vanishingPrefix ((vanishingPrefix G a).map (secondBlockSelect κ a b)) i) (blockProjection (κ := κ) i) := by
    intro i
    have hm : blockProjection (κ := κ) (Fin.natAdd a i) = blockProjection (κ := κ) i * secondBlockSelect κ a b := by
      rw [coord_proj_eq_selection, coord_proj_eq_selection, secondBlockSelect, AuxiliaryTheory.selection_mul_selection]
      rfl
    have hk := prefix_vanish_inf_proj_kernel G (Fin.natAdd a i)
    simp only [Fin.val_natAdd] at hk ⊢
    have := d.rationalVolume_mul_add_kernel (hw (a + i)) (blockProjection (κ := κ) i) (secondBlockSelect κ a b)
    rw [← hm, hk, prefix_vanish_map_second_block G (i : ℕ)] at this
    linarith
  have t1 : ∑ j : Fin a, (d.rationalVolume (vanishingPrefix G j) (firstBlockSelect κ a b) -
      d.rationalVolume (vanishingPrefix G ((j : ℕ) + 1)) (firstBlockSelect κ a b)) = d.rationalVolume G (firstBlockSelect κ a b) := by
    have hu : ∑ j : Fin a, (d.rationalVolume (vanishingPrefix G j) (firstBlockSelect κ a b) -
        d.rationalVolume (vanishingPrefix G ((j : ℕ) + 1)) (firstBlockSelect κ a b)) = ∑ j ∈ Finset.range a,
          (d.rationalVolume (vanishingPrefix G j) (firstBlockSelect κ a b) - d.rationalVolume (vanishingPrefix G (j + 1)) (firstBlockSelect κ a b)) :=
      Fin.sum_univ_eq_sum_range (fun j => d.rationalVolume (vanishingPrefix G j) (firstBlockSelect κ a b) -
        d.rationalVolume (vanishingPrefix G (j + 1)) (firstBlockSelect κ a b)) a
    have h0 : d.rationalVolume (vanishingPrefix G a) (firstBlockSelect κ a b) = 0 :=
      d.rationalVolume_eq_zero_of_map_bot (hw a) (by rw [prefix_vanish_map_first_block G le_rfl, prefix_vanish_full_eq_bot])
    rw [hu, Finset.sum_range_sub', prefix_vanish_zero, h0, sub_zero]
  have t2 : ∑ i : Fin b, (d.rationalVolume (vanishingPrefix G (a + i)) (secondBlockSelect κ a b) -
      d.rationalVolume (vanishingPrefix G (a + i + 1)) (secondBlockSelect κ a b)) = d.rationalVolume (vanishingPrefix G a) (secondBlockSelect κ a b) := by
    have hu : ∑ i : Fin b, (d.rationalVolume (vanishingPrefix G (a + i)) (secondBlockSelect κ a b) -
        d.rationalVolume (vanishingPrefix G (a + i + 1)) (secondBlockSelect κ a b)) = ∑ i ∈ Finset.range b,
          (d.rationalVolume (vanishingPrefix G (a + i)) (secondBlockSelect κ a b) - d.rationalVolume (vanishingPrefix G (a + i + 1)) (secondBlockSelect κ a b)) :=
      Fin.sum_univ_eq_sum_range (fun i => d.rationalVolume (vanishingPrefix G (a + i)) (secondBlockSelect κ a b) -
        d.rationalVolume (vanishingPrefix G (a + i + 1)) (secondBlockSelect κ a b)) b
    have hs : ∑ i ∈ Finset.range b, (d.rationalVolume (vanishingPrefix G (a + i)) (secondBlockSelect κ a b) -
        d.rationalVolume (vanishingPrefix G (a + i + 1)) (secondBlockSelect κ a b)) =
          d.rationalVolume (vanishingPrefix G a) (secondBlockSelect κ a b) - d.rationalVolume (vanishingPrefix G (a + b)) (secondBlockSelect κ a b) :=
      Finset.sum_range_sub' (fun i => d.rationalVolume (vanishingPrefix G (a + i)) (secondBlockSelect κ a b)) b
    have h0 : d.rationalVolume (vanishingPrefix G (a + b)) (secondBlockSelect κ a b) = 0 := by
      rw [prefix_vanish_full_eq_bot]
      exact d.rationalVolume_eq_zero_of_map_bot ArithmeticModel.generated_bot (SubmoduleModel.Sub.map_bot2 _)
    rw [hu, hs, h0, sub_zero]
  unfold successiveBlockVolume
  rw [Fin.sum_univ_add]
  simp only [h1, h2, Finset.sum_add_distrib]
  linarith

theorem flag_defect_le_clog_bound : ∀ (m : ℕ) (G : A.M.Sub (Fin m × κ)), A.Generated G →
    successiveBlockVolume d G ≤ 2 * Real.log 2 * m * Fintype.card κ * (Nat.clog 2 m + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro G hG
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  rcases Nat.lt_or_ge m 2 with hm | hm
  · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · simp [successiveBlockVolume]
    · have h := rational_volume_selection_le d (prefix_vanish_generated          hG ((0 : Fin 1) : ℕ)) (f := fun k : κ => ((0 : Fin 1), k))
        (fun k k' h => (Prod.ext_iff.1 h).2)
      have hc : (Fintype.card (Fin 1 × κ) : ℝ) = Fintype.card κ := by simp
      rw [hc, ← coord_proj_eq_selection] at h
      simp only [successiveBlockVolume, Fin.sum_univ_one, Nat.cast_one, Nat.clog_one_right, Nat.cast_zero, zero_add,
        mul_one]
      nlinarith
  · obtain ⟨a, b, rfl, hba, ha, hb, hSplitBound⟩ : ∃ a b, m = a + b ∧ b ≤ a ∧ a < m ∧ b < m ∧
        Nat.clog 2 m = Nat.clog 2 a + 1 :=
      ⟨(m + 1) / 2, m - (m + 1) / 2, by omega, by omega, by omega, by omega,
        by rw [Nat.clog_of_one_lt (by norm_num) (by omega)]; congr 2⟩
    have hCardFinProd : ∀ n : ℕ, (Fintype.card (Fin n × κ) : ℝ) = n * Fintype.card κ := fun n => by
      simp [Fintype.card_prod]
    have hP : d.rationalVolume G (firstBlockSelect κ a b) ≤ ((a + b : ℕ) : ℝ) * Fintype.card κ * Real.log 2 := by
      have := rational_volume_selection_le d hG (f := fun p : Fin a × κ => (Fin.castAdd b p.1, p.2))
        (fun p q h => Prod.ext (Fin.ext (by simpa using congrArg Fin.val (Prod.ext_iff.1 h).1))
          (Prod.ext_iff.1 h).2)
      rwa [hCardFinProd] at this
    have hQ : d.rationalVolume (vanishingPrefix G a) (secondBlockSelect κ a b) ≤ ((a + b : ℕ) : ℝ) * Fintype.card κ * Real.log 2 := by
      have := rational_volume_selection_le d (prefix_vanish_generated hG a) (f := fun p : Fin b × κ => (Fin.natAdd a p.1, p.2))
        (fun p q h => Prod.ext (Fin.ext (by simpa using congrArg Fin.val (Prod.ext_iff.1 h).1))
          (Prod.ext_iff.1 h).2)
      rwa [hCardFinProd] at this
    have h1 := ih a ha (G.map (firstBlockSelect κ a b)) (ArithmeticModel.generated_map _ hG)
    have h2 := ih b hb ((vanishingPrefix G a).map (secondBlockSelect κ a b)) (ArithmeticModel.generated_map _ (prefix_vanish_generated hG a))
    have hClogBLeA : (Nat.clog 2 b : ℝ) ≤ Nat.clog 2 a := by exact_mod_cast Nat.clog_mono_right _ hba
    have hmono : 2 * Real.log 2 * (b : ℝ) * Fintype.card κ * ((Nat.clog 2 b : ℝ) + 1) ≤
        2 * Real.log 2 * (b : ℝ) * Fintype.card κ * ((Nat.clog 2 a : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL.le) (Nat.cast_nonneg _)) hK)
    rw [flag_defect_split_blocks d hG, hSplitBound]
    push_cast at hP hQ ⊢
    linarith

end CoordinateFlag

theorem flag_defect_eq_deg_sub_sum {m : ℕ} {G : A.M.Sub (Fin m × κ)} (hG : A.Generated G) :
    successiveBlockVolume d G = d.deg G - ∑ j : Fin m, d.deg ((vanishingPrefix G j).map (blockProjection (κ := κ) j) : A.M.Sub κ) +
      ∑ j : Fin m, tor d (vanishingPrefix G j) (blockProjection (κ := κ) j) := by
  have hk : ∀ j : Fin m, tor d (vanishingPrefix G j) (blockProjection (κ := κ) j) =
      d.rationalVolume (vanishingPrefix G j) (blockProjection (κ := κ) j) - d.deg (vanishingPrefix G j) +
        d.deg (vanishingPrefix G ((j : ℕ) + 1)) + d.deg ((vanishingPrefix G j).map (blockProjection (κ := κ) j) : A.M.Sub κ) := by
    intro j
    unfold tor
    rw [CoordinateFlag.prefix_vanish_inf_proj_kernel]
  have hDegreeTelescoping : ∑ j : Fin m, (d.deg (vanishingPrefix G j) - d.deg (vanishingPrefix G ((j : ℕ) + 1))) = d.deg G := by
    have hu : ∑ j : Fin m, (d.deg (vanishingPrefix G j) - d.deg (vanishingPrefix G ((j : ℕ) + 1))) =
        ∑ j ∈ Finset.range m, (d.deg (vanishingPrefix G j) - d.deg (vanishingPrefix G (j + 1))) :=
      Fin.sum_univ_eq_sum_range (fun j => d.deg (vanishingPrefix G j) - d.deg (vanishingPrefix G (j + 1))) m
    rw [hu, Finset.sum_range_sub', CoordinateFlag.prefix_vanish_zero, CoordinateFlag.prefix_vanish_full_eq_bot, d.deg_bot, sub_zero]
  simp only [hk, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hDegreeTelescoping ⊢
  unfold successiveBlockVolume
  linarith

theorem flag_defect_le_const_mul : ∃ C : ℝ, ∀ (A : ArithmeticModel) (d : DegreeTheory A) (κ : Type) [Fintype κ] [DecidableEq κ]
    (m : ℕ) (G : A.M.Sub (Fin m × κ)), A.Generated G →
      successiveBlockVolume d G ≤ C * m * Fintype.card κ * (Nat.clog 2 m + 1) :=
  ⟨2 * Real.log 2, fun _ d _ _ _ m G hG => CoordinateFlag.flag_defect_le_clog_bound d m G hG⟩

end ZetaTheory.Probabilistic
