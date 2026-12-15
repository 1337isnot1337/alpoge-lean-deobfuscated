/- Reading edition
Studies uniformly balanced words on finite binary configurations, estimates logarithmic
partition image sizes by entropy, and constructs product coordinates for monotone
partition chains.
-/

module

public import P.Auxiliary.P.PartitionPathsAndAdmissibleFunctionals
import P.Auxiliary.P.PartitionPathRenamingInvariance
import P.Auxiliary.B.BalancedWordImageEntropy
import P.Auxiliary.I.InvariantPartitionChainCoordinates
import P.Auxiliary.S.StepFunctionIntegralOnRay

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

abbrev BinaryAssignment (I : Finset BinaryIndex) : Type := (n : I) → Fin (SizedIndex.size (n : BinaryIndex))

def CMFieldProperties2 (I : Finset BinaryIndex) (j : ℕ) : Type :=
  {ω : Fin (2 ^ j) → BinaryAssignment I // ∀ a, #{i | ω i = a} * Fintype.card (BinaryAssignment I) = 2 ^ j}

instance (I : Finset BinaryIndex) (j : ℕ) : Fintype (CMFieldProperties2 I j) := inferInstanceAs (Fintype {_ω // _})
instance (I : Finset BinaryIndex) (j : ℕ) : DecidableEq (CMFieldProperties2 I j) := inferInstanceAs (DecidableEq {_ω // _})

abbrev ClassWord (I : Finset BinaryIndex) (j : ℕ) : Type := Fin (2 ^ j) → Finset (BinaryAssignment I)

variable {I J : Finset BinaryIndex} {j : ℕ}

open Classical in
def weightLevelSet (Y : CoordIndex BinaryIndex) (a : BinaryAssignment I) : Finset (BinaryAssignment I) := univ.filter fun b => Y (extend2 I a) (extend2 I b)

def CMFieldProperties2.component2 (Y : CoordIndex BinaryIndex) (ω : CMFieldProperties2 I j) : ClassWord I j := fun i => weightLevelSet Y (ω.1 i)

def logClassWordCount (Y : CoordIndex BinaryIndex) (I : Finset BinaryIndex) (j : ℕ) : ℝ :=
  Real.log #(univ.image (CMFieldProperties2.component2 Y : CMFieldProperties2 I j → ClassWord I j))

def logBalancedWordCount (I : Finset BinaryIndex) (j : ℕ) : ℝ := Real.log (Fintype.card (CMFieldProperties2 I j))

def dyadicScale (j : ℕ) : ℝ := √(2 / 2 ^ j)

def scaledPathLogCount (x : PartitionPath BinaryIndex) (I : Finset BinaryIndex) (j : ℕ) : ℝ := dyadicScale j / 2 * ∫ t in Set.Ioi (0 : ℝ), logClassWordCount (x t) I j

def IsBreakpointSet (x : PartitionPath BinaryIndex) (E : Finset ℝ) : Prop :=
  (∀ e ∈ E, 0 < e) ∧ ∀ s t, 0 < s → s ≤ t → (∀ e ∈ E, e < s ∨ t ≤ e) → x s = x t

theorem CMFieldProperties2.balanced_comp_perm_inv (g : Equiv.Perm (Fin (2 ^ j))) (ω : CMFieldProperties2 I j) (a : BinaryAssignment I) :
    #{i | ω.1 (g⁻¹ i) = a} * Fintype.card (BinaryAssignment I) = 2 ^ j := BalancedWords.IsBalanced.permute_positions ω.2 g⁻¹ a

instance : MulAction (Equiv.Perm (Fin (2 ^ j))) (CMFieldProperties2 I j) where
  smul g ω := ⟨fun i => ω.1 (g⁻¹ i), ω.balanced_comp_perm_inv g⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem CMFieldProperties2.smul_apply2 (g : Equiv.Perm (Fin (2 ^ j))) (ω : CMFieldProperties2 I j) (i) : (g • ω).1 i = ω.1 (g⁻¹ i) := rfl

theorem CMFieldProperties2.class_word_smul (Y : CoordIndex BinaryIndex) (g : Equiv.Perm (Fin (2 ^ j))) (ω : CMFieldProperties2 I j) :
    (g • ω).component2 Y = fun i => ω.component2 Y (g⁻¹ i) := rfl

theorem CMFieldProperties2.balanced_restrict (h : I ⊆ J) (ω : CMFieldProperties2 J j) (a : BinaryAssignment I) :
    #{i | (fun n : I => ω.1 i ⟨n, h n.2⟩) = a} * Fintype.card (BinaryAssignment I) = 2 ^ j :=
  BalancedWords.IsBalanced.map ω.2 (BalancedWords.is_balanced_restriction h fun n : BinaryIndex => Fin (SizedIndex.size n)) a

def CMFieldProperties2.upper_companion (h : I ⊆ J) (ω : CMFieldProperties2 J j) : CMFieldProperties2 I j := ⟨fun i n => ω.1 i ⟨n, h n.2⟩, ω.balanced_restrict h⟩

private theorem card_binary_assignment : Fintype.card (BinaryAssignment I) = 2 ^ #I := by
  rw [Fintype.card_pi, ← Fintype.card_coe, ← card_univ, ← prod_const]
  exact prod_congr rfl fun _ _ => Fintype.card_fin 2

private theorem card_positions_eq_mul (h : #I ≤ j) : Fintype.card (Fin (2 ^ j)) = 2 ^ (j - #I) * Fintype.card (BinaryAssignment I) := by
  rw [Fintype.card_fin, card_binary_assignment, ← pow_add, Nat.sub_add_cancel h]

private theorem extend_apply_subtype (a : BinaryAssignment I) (n : I) : extend2 I a n = a n := dite_eq_left n.2

private theorem extend_injective2 : Function.Injective (extend2 I : BinaryAssignment I → Config BinaryIndex) := fun a b e =>
  funext fun n => by rw [← extend_apply_subtype a, e, extend_apply_subtype]

private theorem class_eq_iff_extend_rel {Y : CoordIndex BinaryIndex} {a b : BinaryAssignment I} : weightLevelSet Y a = weightLevelSet Y b ↔ Y (extend2 I a) (extend2 I b) := by
  simp only [weightLevelSet, Finset.ext_iff, mem_filter, mem_univ, true_and]
  exact ⟨fun h => (h b).2 (Y.refl _), fun h c => ⟨Y.trans (Y.symm h), Y.trans h⟩⟩

private theorem CMFieldProperties2.class_word_eq_iff {Y : CoordIndex BinaryIndex} {ω ω' : CMFieldProperties2 I j} :
    ω.component2 Y = ω'.component2 Y ↔ ∀ i, Y (extend2 I (ω.1 i)) (extend2 I (ω'.1 i)) := by
  simp only [funext_iff, CMFieldProperties2.component2, class_eq_iff_extend_rel]

theorem CMFieldProperties2.nonempty_of_card_le2 (h : #I ≤ j) : Nonempty (CMFieldProperties2 I j) := by
  obtain ⟨ω, hω⟩ := BalancedWords.exists_balanced_word (card_positions_eq_mul h)
  exact ⟨ω, fun a => (hω a).trans (Fintype.card_fin _)⟩

instance : MulAction.IsPretransitive (Equiv.Perm (Fin (2 ^ j))) (CMFieldProperties2 I j) where
  exists_smul_eq ω ω' := by
    obtain ⟨σ, hσ⟩ := BalancedWords.IsBalanced.exists_perm_positions ω.2 ω'.2
    exact ⟨σ⁻¹, Subtype.ext (funext hσ)⟩

theorem exists_breakpoint_set {x : PartitionPath BinaryIndex} (hx : x.IsAdapted2) : ∃ E, IsBreakpointSet x E := by
  obtain ⟨I, hx⟩ := hx
  let b (Y : CoordIndex BinaryIndex) : ℝ := sSup {u | x u = Y}
  refine ⟨(hx.finite.toFinset.image b).filter (0 < ·), fun e he => (mem_filter.1 he).2, fun s t hs hst hE => ?_⟩
  by_contra hNonzero
  obtain ⟨ε, hε, hleft⟩ := hx.left t
  have hSubMemUpperBounds : t - ε ∈ upperBounds {u | x u = x s} := fun u hu => le_of_not_gt fun hlt => hNonzero <| by
    rcases le_total u t with hut | hut
    · exact hu.symm.trans (hleft u ⟨hlt, hut⟩)
    · exact le_antisymm (hx.mono hst) ((hx.mono hut).trans_eq hu)
  have h₁ : s ≤ b (x s) := le_csSup ⟨_, hSubMemUpperBounds⟩ rfl
  have h₂ : b (x s) ≤ t - ε := csSup_le ⟨s, rfl⟩ hSubMemUpperBounds
  rcases hE (b (x s)) (mem_filter.2 ⟨mem_image_of_mem _ (by simp), hs.trans_le h₁⟩) with h | h <;> linarith

theorem IsBreakpointSet.mono {x : PartitionPath BinaryIndex} {E E' : Finset ℝ} (h : IsBreakpointSet x E) (hE : E ⊆ E') (h' : ∀ e ∈ E', 0 < e) :
    IsBreakpointSet x E' :=
  ⟨h', fun s t hs hst he => h.2 s t hs hst fun e hx => he e (hE hx)⟩

theorem CMFieldProperties2.class_word_bot_injective : Function.Injective (CMFieldProperties2.component2 ⊥ : CMFieldProperties2 I j → ClassWord I j) :=
  fun _ _ e => Subtype.ext (funext fun i => extend_injective2 (CMFieldProperties2.class_word_eq_iff.1 e i))

theorem CMFieldProperties2.class_word_eq_of_le {Y Y' : CoordIndex BinaryIndex} (h : Y ≤ Y') {ω ω' : CMFieldProperties2 I j} (e : ω.component2 Y = ω'.component2 Y) :
    ω.component2 Y' = ω'.component2 Y' :=
  CMFieldProperties2.class_word_eq_iff.2 fun i => h (CMFieldProperties2.class_word_eq_iff.1 e i)

theorem CMFieldProperties2.class_word_eq_iff_restrict (h : I ⊆ J) {Y : CoordIndex BinaryIndex} (hY : Y.On2 I) (ω ω' : CMFieldProperties2 J j) :
    ω.component2 Y = ω'.component2 Y ↔ (ω.upper_companion h).component2 Y = (ω'.upper_companion h).component2 Y := by
  have hres (η : CMFieldProperties2 J j) (i) : Y (extend2 J (η.1 i)) (extend2 I ((η.upper_companion h).1 i)) :=
    hY (PartitionPathRenaming.agree_on_iff.2 fun n hn => (extend_apply_subtype _ ⟨n, h hn⟩).trans (extend_apply_subtype ((η.upper_companion h).1 i) ⟨n, hn⟩).symm)
  simp only [CMFieldProperties2.class_word_eq_iff]
  exact forall_congr' fun i => ⟨fun e => Y.trans (Y.symm (hres ω i)) (Y.trans e (hres ω' i)),
    fun e => Y.trans (hres ω i) (Y.trans e (Y.symm (hres ω' i)))⟩

theorem log_class_word_count_top : logClassWordCount ⊤ I j = 0 := by
  have h : #(univ.image (CMFieldProperties2.component2 ⊤ : CMFieldProperties2 I j → ClassWord I j)) ≤ 1 := by
    simp only [card_le_one, mem_image]
    rintro _ ⟨ω, -, rfl⟩ _ ⟨ω', -, rfl⟩
    exact CMFieldProperties2.class_word_eq_iff.2 fun _ => trivial
  rw [logClassWordCount]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h <;> simp [h]

theorem log_count_entropy_error_bound (I : Finset BinaryIndex) : ∃ C : ℝ, ∀ (Y : CoordIndex BinaryIndex) (j : ℕ), #I ≤ j →
    |logClassWordCount Y I j - 2 ^ j * partitionEntropy I Y| ≤ C * (j + 1) := by
  refine ⟨Fintype.card (BinaryAssignment I), fun Y j hj => ?_⟩
  have h := BalancedWords.abs_log_card_image_sub_entropy_le (by positivity) (card_positions_eq_mul hj) (weightLevelSet Y : BinaryAssignment I → Finset (BinaryAssignment I))
  have hLevelSetImage : (BalancedWords.cmFieldPropertiesProof (Fin (2 ^ j)) (BinaryAssignment I) (2 ^ j)).image (weightLevelSet Y ∘ ·) =
      univ.image (CMFieldProperties2.component2 Y : CMFieldProperties2 I j → ClassWord I j) := by
    ext z
    simp only [mem_image, BalancedWords.mem_balanced_words, mem_univ, true_and]
    exact ⟨fun ⟨ω, hω, e⟩ => ⟨⟨ω, hω⟩, e⟩, fun ⟨ω, e⟩ => ⟨ω.1, ω.2, e⟩⟩
  have hLevelSetFiber (a : BinaryAssignment I) : ({b | weightLevelSet Y b = weightLevelSet Y a} : Finset (BinaryAssignment I)) = weightLevelSet Y a := by
    ext b
    rw [mem_filter_univ, eq_comm, class_eq_iff_extend_rel]
    simp only [weightLevelSet, mem_filter, mem_univ, true_and]
  have hLogPowTwoLeJ : Real.log (2 ^ (j - #I) : ℕ) ≤ j := by
    rw [Nat.cast_pow, Real.log_pow]
    have h₂ : Real.log (2 : ℕ) ≤ 1 := (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by norm_num)
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) h₂).trans (Nat.cast_le.2 (Nat.sub_le _ _))
  rw [Fintype.card_fin, hLevelSetImage] at h
  simp only [hLevelSetFiber, Nat.cast_pow (α := ℝ) 2 j, Nat.cast_ofNat] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))

theorem scaled_path_log_count_eq_sum {x : PartitionPath BinaryIndex} (hx : x.IsAdapted2) {n : ℕ} (e : Fin (n + 1) → ℝ) (he : StrictMono e) (h0 : e 0 = 0)
    (hE : IsBreakpointSet x (univ.image fun α : Fin n => e α.succ)) (I : Finset BinaryIndex) (j : ℕ) :
    scaledPathLogCount x I j = dyadicScale j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * logClassWordCount (x (e α.succ)) I j := by
  obtain ⟨I', hx⟩ := hx
  have hpos (α) : 0 ≤ e α := h0 ▸ he.monotone (Fin.zero_le α)
  have hConstOnIoc (α : Fin n) (t) (ht : t ∈ Set.Ioc (e α.castSucc) (e α.succ)) : x t = x (e α.succ) := by
    refine hE.2 _ _ ((hpos _).trans_lt ht.1) ht.2 fun _ hβ => ?_
    obtain ⟨β, -, rfl⟩ := mem_image.1 hβ
    rcases lt_or_ge β α with h | h
    · exact .inl ((he.monotone (Fin.succ_le_castSucc_iff.2 h)).trans_lt ht.1)
    · exact .inr (he.monotone (Fin.succ_le_succ_iff.2 h))
  have htop (t) (ht : e (Fin.last n) < t) : x t = ⊤ := by
    obtain ⟨u, hu⟩ := hx.high
    rcases le_total u t with h | h
    · exact top_le_iff.1 (hu.ge.trans (hx.mono h))
    · refine (hE.2 _ _ ((hpos _).trans_lt ht) h fun _ hβ => ?_).trans hu
      obtain ⟨β, -, rfl⟩ := mem_image.1 hβ
      exact .inl ((he.monotone (Fin.le_last _)).trans_lt ht)
  rw [scaledPathLogCount, ← h0, (BalancedWords.integral_Ioi_of_step_function e he.monotone (fun α => logClassWordCount (x (e α.succ)) I j)
    (fun α t ht => by rw [hConstOnIoc α t ht]) fun t ht => by rw [htop t ht, log_class_word_count_top]).2]

theorem exists_partition_chain_coordinates (hj : #I ≤ j) {q : ℕ} (Y : Fin (q + 1) → CoordIndex BinaryIndex) (hY : Monotone Y) (h0 : Y 0 ≤ agreeOn I)
    (hq : Y (Fin.last q) = ⊤) :
    ∃ (n : Fin q → ℕ) (e : CMFieldProperties2 I j ≃ ∀ i, Fin (n i)),
      (∀ i, Real.log (n i) = logClassWordCount (Y i.castSucc) I j - logClassWordCount (Y i.succ) I j) ∧
      ∀ m ω ω', ω.component2 (Y m) = ω'.component2 (Y m) ↔ ∀ i : Fin q, m ≤ i.castSucc → e ω i = e ω' i := by
  have := CMFieldProperties2.nonempty_of_card_le2 hj
  have hinv (m) : BalancedWords.InvariantFibers (Equiv.Perm (Fin (2 ^ j))) (CMFieldProperties2.component2 (Y m) : CMFieldProperties2 I j → ClassWord I j) :=
    fun g ω ω' => by
      simp only [CMFieldProperties2.class_word_eq_iff, CMFieldProperties2.smul_apply2]
      exact g⁻¹.forall_congr fun _ => Iff.rfl
  have hinj : Function.Injective (CMFieldProperties2.component2 (Y 0) : CMFieldProperties2 I j → ClassWord I j) := fun ω ω' e =>
    Subtype.ext <| funext fun i => funext fun n => (extend_apply_subtype _ n).symm.trans <|
      (PartitionPathRenaming.agree_on_iff.1 (h0 (CMFieldProperties2.class_word_eq_iff.1 e i)) n n.2).trans (extend_apply_subtype _ n)
  obtain ⟨n, e, hn, he⟩ := BalancedWords.exists_partition_chain_coordinates (fun m => (CMFieldProperties2.component2 (Y m) : CMFieldProperties2 I j → ClassWord I j)) hinv
    (fun i _ _ => CMFieldProperties2.class_word_eq_of_le (hY Fin.castSucc_lt_succ.le)) hinj
    fun _ _ => CMFieldProperties2.class_word_eq_iff.2 fun _ => by rw [hq]; trivial
  refine ⟨n, e, fun i => ?_, he⟩
  have hpos (m) : #(univ.image (CMFieldProperties2.component2 (Y m) : CMFieldProperties2 I j → ClassWord I j)) ≠ 0 :=
    card_ne_zero.2 (univ_nonempty.image _)
  have hNiNeZero : n i ≠ 0 := left_ne_zero_of_mul (hn i ▸ hpos i.castSucc)
  rw [logClassWordCount, logClassWordCount, hn i, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 hNiNeZero) (Nat.cast_ne_zero.2 (hpos _)),
    add_sub_cancel_right]

private theorem exists_assignment_perm_of_renaming {g : Equiv.Perm (Config BinaryIndex)} (hg : Renaming g I) :
    ∃ τ : Equiv.Perm (BinaryAssignment I), ∀ a, extend2 I (τ a) = g (extend2 I a) := by
  let f (a : BinaryAssignment I) : BinaryAssignment I := fun n => g (extend2 I a) n
  have hf (a) : extend2 I (f a) = g (extend2 I a) := funext fun n => by
    by_cases hn : n ∈ I
    · exact extend_apply_subtype (f a) ⟨n, hn⟩
    · rw [PartitionPathRenaming.agree_off_iff.1 (hg.1 _) n hn, extend2, extend2, dite_eq_right hn, dite_eq_right hn]
  have hinj : Function.Injective f := fun a b e => extend_injective2 (g.injective (by rw [← hf, e, hf]))
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), hf⟩

theorem exists_word_equiv_of_renaming {g : Equiv.Perm (Config BinaryIndex)} (hg : Renaming g I) (j : ℕ) :
    ∃ e : CMFieldProperties2 I j ≃ CMFieldProperties2 I j, ∀ (Y : CoordIndex BinaryIndex) ω ω',
      (e ω).component2 (Y.move g) = (e ω').component2 (Y.move g) ↔ ω.component2 Y = ω'.component2 Y := by
  obtain ⟨τ, hτ⟩ := exists_assignment_perm_of_renaming hg
  let act (σ : Equiv.Perm (BinaryAssignment I)) (ω : CMFieldProperties2 I j) : CMFieldProperties2 I j := ⟨fun i => σ (ω.1 i), BalancedWords.IsBalanced.permute_symbols ω.2 σ⟩
  refine ⟨⟨act τ, act τ.symm, fun ω => Subtype.ext (funext fun i => τ.symm_apply_apply _),
    fun ω => Subtype.ext (funext fun i => τ.apply_symm_apply _)⟩, fun Y ω ω' => ?_⟩
  rw [CMFieldProperties2.class_word_eq_iff, CMFieldProperties2.class_word_eq_iff]
  refine forall_congr' fun i => ?_
  change (Y.move g) (extend2 I (τ (ω.1 i))) (extend2 I (τ (ω'.1 i))) ↔ _
  rw [hτ, hτ, PartitionPathRenaming.move_iff, g.symm_apply_apply, g.symm_apply_apply]

theorem renaming_mono {g : Equiv.Perm (Config BinaryIndex)} (hg : Renaming g I) (h : I ⊆ J) : Renaming g J :=
  PartitionPathRenaming.renaming_mono hg h

end AuxiliaryTheory.PlanarValuation
