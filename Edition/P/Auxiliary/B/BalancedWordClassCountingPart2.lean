/- Reading edition
Defines balanced words over binary assignments, their class words under a relation, and
logarithmic class-count integrals, proving permutation transitivity, restriction,
injectivity, breakpoint sets and a product decomposition along monotone relation chains.
-/

module

public import P.Auxiliary.P.PartitionPathsAndAdmissibleFunctionals
import P.Auxiliary.A.AgreementSetoidsAndRenamings
import P.Auxiliary.B.BalancedWordCountEstimatesPart2
import P.Auxiliary.I.InvariantFiberImageCounting
import P.Auxiliary.S.StepFunctionIntegralOnRayPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

abbrev BinaryAssignment (I : Finset BinaryIndex) : Type := (n : I) → Fin (SizedIndex.size (n : BinaryIndex))

def CMFieldProperties2 (I : Finset BinaryIndex) (j : ℕ) : Type :=
  {ω : Fin (2 ^ j) → BinaryAssignment I // ∀ a, #{i | ω i = a} * Fintype.card (BinaryAssignment I) = 2 ^ j}

instance (I : Finset BinaryIndex) (j : ℕ) : Fintype (CMFieldProperties2 I j) := inferInstanceAs (Fintype {_ω // _})
instance (I : Finset BinaryIndex) (j : ℕ) : DecidableEq (CMFieldProperties2 I j) :=
  inferInstanceAs (DecidableEq {_ω // _})

abbrev ClassWord (I : Finset BinaryIndex) (j : ℕ) : Type := Fin (2 ^ j) → Finset (BinaryAssignment I)

variable {I J : Finset BinaryIndex} {j : ℕ}

open Classical in
def weightLevelSet (Y : ConfigPartition BinaryIndex) (a : BinaryAssignment I) : Finset (BinaryAssignment I) :=
  univ.filter fun b => Y (extend2 I a) (extend2 I b)

def CMFieldProperties2.component2 (Y : ConfigPartition BinaryIndex) (ω : CMFieldProperties2 I j) : ClassWord I j := fun i => weightLevelSet Y (ω.1 i)

def logClassWordCount (Y : ConfigPartition BinaryIndex) (I : Finset BinaryIndex) (j : ℕ) : ℝ :=
  Real.log #(univ.image (CMFieldProperties2.component2 Y : CMFieldProperties2 I j → ClassWord I j))

def logBalancedWordCount (I : Finset BinaryIndex) (j : ℕ) : ℝ := Real.log (Fintype.card (CMFieldProperties2 I j))

def dyadicScale (j : ℕ) : ℝ := √(2 / 2 ^ j)

def scaledPathLogCount (x : PartitionPath BinaryIndex) (I : Finset BinaryIndex) (j : ℕ) : ℝ :=
  dyadicScale j / 2 * ∫ t in Set.Ioi (0 : ℝ), logClassWordCount (x t) I j

def IsBreakpointSet (x : PartitionPath BinaryIndex) (E : Finset ℝ) : Prop :=
  (∀ e ∈ E, 0 < e) ∧ ∀ s t, 0 < s → s ≤ t → (∀ e ∈ E, e < s ∨ t ≤ e) → x s = x t

theorem CMFieldProperties2.balanced_comp_perm_inv (g : Equiv.Perm (Fin (2 ^ j))) (ω : CMFieldProperties2 I j) (a : BinaryAssignment I) :
    #{i | ω.1 (g⁻¹ i) = a} * Fintype.card (BinaryAssignment I) = 2 ^ j :=
  BalancedWords.IsBalanced.permute_positions ω.2 g⁻¹ a

instance : MulAction (Equiv.Perm (Fin (2 ^ j))) (CMFieldProperties2 I j) where
  smul g ω := ⟨fun i => ω.1 (g⁻¹ i), ω.balanced_comp_perm_inv g⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem CMFieldProperties2.smul_apply2 (g : Equiv.Perm (Fin (2 ^ j))) (ω : CMFieldProperties2 I j) (i) :
    (g • ω).1 i = ω.1 (g⁻¹ i) := rfl

theorem CMFieldProperties2.class_word_smul (Y : ConfigPartition BinaryIndex) (g : Equiv.Perm (Fin (2 ^ j))) (ω : CMFieldProperties2 I j) :
    (g • ω).component2 Y = fun i => ω.component2 Y (g⁻¹ i) := rfl

theorem CMFieldProperties2.balanced_restrict (h : I ⊆ J) (ω : CMFieldProperties2 J j) (a : BinaryAssignment I) :
    #{i | (fun n : I => ω.1 i ⟨n, h n.2⟩) = a} * Fintype.card (BinaryAssignment I) = 2 ^ j :=
  BalancedWords.IsBalanced.map (A := BinaryAssignment J) (B := BinaryAssignment I) (r := fun b (n : I) => b ⟨n, h n.2⟩)
    ω.2 (BalancedWords.is_balanced_restriction (X := fun n : BinaryIndex => Fin (SizedIndex.size n)) h) a

def CMFieldProperties2.upper_companion (h : I ⊆ J) (ω : CMFieldProperties2 J j) : CMFieldProperties2 I j :=
  ⟨fun i n => ω.1 i ⟨n, h n.2⟩, ω.balanced_restrict h⟩

private theorem card_positions_eq_mul (h : #I ≤ j) :
    Fintype.card (Fin (2 ^ j)) = 2 ^ (j - #I) * Fintype.card (BinaryAssignment I) := by
  have : ∀ n : I, Fintype.card (Fin (SizedIndex.size (n : BinaryIndex))) = 2 := fun _ => Fintype.card_fin 2
  rw [Fintype.card_fin, Fintype.card_pi, Finset.prod_congr rfl fun n _ => this n, prod_const,
    card_univ, Fintype.card_coe, ← pow_add, Nat.sub_add_cancel h]

private theorem extend_apply_subtype (a : BinaryAssignment I) (n : I) : extend2 I a n = a n := by
  simp [extend2]

private theorem extend_injective2 : Function.Injective (extend2 I : BinaryAssignment I → Config BinaryIndex) :=
  fun a b h => funext fun n => by simpa [extend_apply_subtype] using congrFun h n

private theorem class_eq_iff_extend_rel {Y : ConfigPartition BinaryIndex} {a b : BinaryAssignment I} :
    weightLevelSet Y a = weightLevelSet Y b ↔ Y (extend2 I a) (extend2 I b) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hb : b ∈ weightLevelSet Y b := by simp [weightLevelSet]
    rw [← h] at hb
    simpa [weightLevelSet] using hb
  · ext c
    simp only [weightLevelSet, mem_filter, mem_univ, true_and]
    exact ⟨Y.trans' (Y.symm' h), Y.trans' h⟩

private theorem CMFieldProperties2.class_word_eq_iff {Y : ConfigPartition BinaryIndex} {ω ω' : CMFieldProperties2 I j} :
    ω.component2 Y = ω'.component2 Y ↔ ∀ i, Y (extend2 I (ω.1 i)) (extend2 I (ω'.1 i)) := by
  simp only [CMFieldProperties2.component2, funext_iff, class_eq_iff_extend_rel]

theorem CMFieldProperties2.nonempty_of_card_le2 (h : #I ≤ j) : Nonempty (CMFieldProperties2 I j) := by
  obtain ⟨ω, hω⟩ := BalancedWords.exists_balanced_word (card_positions_eq_mul h)
  exact ⟨⟨ω, fun a => (hω a).trans (Fintype.card_fin _)⟩⟩

instance : MulAction.IsPretransitive (Equiv.Perm (Fin (2 ^ j))) (CMFieldProperties2 I j) where
  exists_smul_eq ω ω' := by
    obtain ⟨σ, hσ⟩ := BalancedWords.IsBalanced.exists_perm_positions ω.2 ω'.2
    exact ⟨σ⁻¹, Subtype.ext (funext hσ)⟩

theorem exists_breakpoint_set {x : PartitionPath BinaryIndex} (hx : x.IsFinitelyAdapted) : ∃ E, IsBreakpointSet x E := by
  obtain ⟨I, hI⟩ := hx
  classical
  refine ⟨(hI.finite.toFinset.image fun Y => sSup {u | x u = Y}).filter (0 < ·),
    fun e he => (mem_filter.1 he).2, fun s t hs hst hE => by_contra fun hNotConclusion => ?_⟩
  obtain ⟨ε, hε, hc⟩ := hI.left t
  have hSameValueLeTSubEps : ∀ u, x u = x s → u ≤ t - ε := fun u hu => by
    by_contra hlt
    rcases le_or_gt u t with hut | htu
    · exact hNotConclusion (hu.symm.trans (hc u ⟨by linarith, hut⟩))
    · exact hNotConclusion (le_antisymm (hI.mono hst) ((hI.mono htu.le).trans hu.le))
  have h1 : s ≤ sSup {u | x u = x s} := le_csSup ⟨t - ε, hSameValueLeTSubEps⟩ rfl
  have h2 : sSup {u | x u = x s} ≤ t - ε := csSup_le ⟨s, rfl⟩ hSameValueLeTSubEps
  rcases hE _ (mem_filter.2 ⟨mem_image.2 ⟨x s, by simp, rfl⟩, hs.trans_le h1⟩) with h | h <;>
    linarith

theorem IsBreakpointSet.mono {x : PartitionPath BinaryIndex} {E E' : Finset ℝ} (h : IsBreakpointSet x E) (hE : E ⊆ E')
    (h' : ∀ e ∈ E', 0 < e) : IsBreakpointSet x E' :=
  ⟨h', fun s t hs hst hEdgeCondition => h.2 s t hs hst fun e he => hEdgeCondition e (hE he)⟩

theorem CMFieldProperties2.class_word_bot_injective : Function.Injective (CMFieldProperties2.component2 ⊥ : CMFieldProperties2 I j → ClassWord I j) :=
  fun _ _ h => Subtype.ext (funext fun i => extend_injective2 (CMFieldProperties2.class_word_eq_iff.1 h i))

theorem CMFieldProperties2.class_word_eq_of_le {Y Y' : ConfigPartition BinaryIndex} (h : Y ≤ Y') {ω ω' : CMFieldProperties2 I j}
    (e : ω.component2 Y = ω'.component2 Y) : ω.component2 Y' = ω'.component2 Y' :=
  CMFieldProperties2.class_word_eq_iff.2 fun i => h (CMFieldProperties2.class_word_eq_iff.1 e i)

theorem CMFieldProperties2.class_word_eq_iff_restrict (h : I ⊆ J) {Y : ConfigPartition BinaryIndex} (hY : Y.DependsOnlyOn I) (ω ω' : CMFieldProperties2 J j) :
    ω.component2 Y = ω'.component2 Y ↔ (ω.upper_companion h).component2 Y = (ω'.upper_companion h).component2 Y := by
  have k : ∀ b : BinaryAssignment J, Y (extend2 J b) (extend2 I fun n : I => b ⟨n, h n.2⟩) :=
    fun b => hY (PartitionPathRenaming.agree_on_iff.2 fun n hn => by simp [extend2, hn, h hn])
  simp only [CMFieldProperties2.class_word_eq_iff]
  exact forall_congr' fun i => ⟨fun e => Y.trans' (Y.symm' (k _)) (Y.trans' e (k _)),
    fun e => Y.trans' (k _) (Y.trans' e (Y.symm' (k _)))⟩

theorem log_class_word_count_top : logClassWordCount ⊤ I j = 0 := by
  have : #(univ.image (CMFieldProperties2.component2 ⊤ : CMFieldProperties2 I j → ClassWord I j)) ≤ 1 := card_le_one.2 (by
    simp only [mem_image, mem_univ, true_and]
    rintro _ ⟨ω, rfl⟩ _ ⟨ω', rfl⟩
    exact CMFieldProperties2.class_word_eq_iff.2 fun _ => trivial)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h <;> simp [logClassWordCount, h]

theorem log_count_entropy_error_bound (I : Finset BinaryIndex) : ∃ C : ℝ, ∀ (Y : ConfigPartition BinaryIndex) (j : ℕ), #I ≤ j →
    |logClassWordCount Y I j - 2 ^ j * partitionEntropy I Y| ≤ C * (j + 1) := by
  refine ⟨Fintype.card (BinaryAssignment I), fun Y j h => ?_⟩
  have key := BalancedWords.abs_log_card_image_sub_entropy_le (by positivity) (card_positions_eq_mul h) (weightLevelSet Y)
  have e2 : ∀ a : BinaryAssignment I, ({b | weightLevelSet Y b = weightLevelSet Y a} : Finset _) = weightLevelSet Y a := fun a => by
    ext b; rw [mem_filter, class_eq_iff_extend_rel]; simp [weightLevelSet, Y.comm']
  simp only [e2, Fintype.card_fin] at key
  have e1 : univ.image (CMFieldProperties2.component2 Y : CMFieldProperties2 I j → ClassWord I j) =
      (BalancedWords.cmFieldPropertiesProof _ _ (2 ^ j)).image (weightLevelSet Y ∘ ·) := by
    ext L
    simp only [mem_image, mem_univ, true_and, BalancedWords.mem_balanced_words]
    exact ⟨fun ⟨ω, h⟩ => ⟨ω.1, ω.2, h⟩, fun ⟨ω, hω, h⟩ => ⟨⟨ω, hω⟩, h⟩⟩
  have hl : Real.log ((2 ^ (j - #I) : ℕ) : ℝ) ≤ j := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    have := Real.log_two_lt_d9
    have : ((j - #I : ℕ) : ℝ) ≤ j := by exact_mod_cast Nat.sub_le j #I
    calc ((j - #I : ℕ) : ℝ) * Real.log 2 ≤ (j - #I : ℕ) * 1 :=
          mul_le_mul_of_nonneg_left (by norm_num at *; linarith) (Nat.cast_nonneg _)
      _ ≤ j := by linarith
  have hLogDensityExpectEq : partitionEntropy I Y = univ.expect fun a => -Real.log ((weightLevelSet Y a).dens : ℝ) := rfl
  rw [logClassWordCount, e1, hLogDensityExpectEq]
  rw [Nat.cast_pow, Nat.cast_ofNat] at key
  exact key.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem scaled_path_log_count_eq_sum {x : PartitionPath BinaryIndex} (hx : x.IsFinitelyAdapted) {n : ℕ} (e : Fin (n + 1) → ℝ)
    (he : StrictMono e) (h0 : e 0 = 0)
    (hE : IsBreakpointSet x (univ.image fun α : Fin n => e α.succ)) (I : Finset BinaryIndex) (j : ℕ) :
    scaledPathLogCount x I j =
      dyadicScale j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * logClassWordCount (x (e α.succ)) I j := by
  obtain ⟨I', hI⟩ := hx
  have hb : ∀ s t, 0 < s → s ≤ t → (∀ β : Fin n, e β.succ < s ∨ t ≤ e β.succ) → x s = x t :=
    fun s t hs hst h => hE.2 s t hs hst fun _ hu => by
      obtain ⟨β, -, rfl⟩ := mem_image.1 hu
      exact h β
  unfold scaledPathLogCount
  rw [← h0, (BalancedWords.integral_Ioi_of_step_function e he.monotone _ (fun α t ht => ?_)
    fun t ht => ?_).2]
  · have := he.monotone (Fin.zero_le α.castSucc)
    rw [hb t _ (by linarith [ht.1]) ht.2 fun β => ?_]
    rcases lt_or_ge β α with hβ | hβ
    · exact Or.inl ((he.monotone (Fin.succ_le_castSucc_iff.2 hβ)).trans_lt ht.1)
    · exact Or.inr (he.monotone (Fin.succ_le_succ_iff.2 hβ))
  · obtain ⟨t0, hHighWitness⟩ := hI.high
    have := he.monotone (Fin.zero_le (Fin.last n))
    rw [hb t (max t t0) (by linarith) (le_max_left _ _)
      fun β => Or.inl ((he.monotone (Fin.le_last _)).trans_lt ht),
      top_unique (hHighWitness.ge.trans (hI.mono (le_max_right _ _))), log_class_word_count_top]

theorem exists_partition_chain_coordinates (hj : #I ≤ j) {q : ℕ} (Y : Fin (q + 1) → ConfigPartition BinaryIndex) (hY : Monotone Y)
    (h0 : Y 0 ≤ agreeOn I) (hq : Y (Fin.last q) = ⊤) :
    ∃ (n : Fin q → ℕ) (e : CMFieldProperties2 I j ≃ ∀ i, Fin (n i)),
      (∀ i, Real.log (n i) = logClassWordCount (Y i.castSucc) I j - logClassWordCount (Y i.succ) I j) ∧
      ∀ m ω ω', ω.component2 (Y m) = ω'.component2 (Y m) ↔ ∀ i : Fin q, m ≤ i.castSucc → e ω i = e ω' i := by
  have := CMFieldProperties2.nonempty_of_card_le2 hj
  obtain ⟨n, e, hn, he⟩ := BalancedWords.exists_partition_chain_coordinates (X := CMFieldProperties2 I j)
    (G := Equiv.Perm (Fin (2 ^ j))) (fun m => CMFieldProperties2.component2 (Y m))
    (fun m g ω ω' => by
      show (g • ω).component2 (Y m) = (g • ω').component2 (Y m) ↔ ω.component2 (Y m) = ω'.component2 (Y m)
      rw [CMFieldProperties2.class_word_eq_iff, CMFieldProperties2.class_word_eq_iff]
      exact ⟨fun h i => by simpa [CMFieldProperties2.smul_apply2] using h (g i), fun h i => h _⟩)
    (fun _ _ _ => CMFieldProperties2.class_word_eq_of_le (hY Fin.castSucc_lt_succ.le))
    (fun ω ω' h => Subtype.ext (funext fun i => funext fun a => by
      simpa [extend_apply_subtype] using PartitionPathRenaming.agree_on_iff.1 (h0 (CMFieldProperties2.class_word_eq_iff.1 h i)) a a.2))
    (fun ω ω' => by rw [hq]; exact CMFieldProperties2.class_word_eq_iff.2 fun _ => trivial)
  refine ⟨n, e, fun i => ?_, he⟩
  have pos : ∀ m, 0 < #(univ.image (CMFieldProperties2.component2 (Y m) : CMFieldProperties2 I j → ClassWord I j)) :=
    fun _ => (univ_nonempty.image _).card_pos
  have h := hn i
  have hni : n i ≠ 0 := fun h' => (pos i.castSucc).ne' (by rw [h, h', zero_mul])
  rw [logClassWordCount, logClassWordCount, h, Nat.cast_mul, Real.log_mul (by exact_mod_cast hni)
    (by exact_mod_cast (pos _).ne'), add_sub_cancel_right]

private theorem exists_assignment_perm_of_renaming {g : Equiv.Perm (Config BinaryIndex)} (hg : Renaming g I) :
    ∃ τ : Equiv.Perm (BinaryAssignment I), ∀ a, extend2 I (τ a) = g (extend2 I a) := by
  have key : ∀ a : BinaryAssignment I, extend2 I (fun n : I => g (extend2 I a) n) = g (extend2 I a) :=
    fun a => funext fun n => by
      by_cases hn : n ∈ I
      · simp [extend2, hn]
      · simp [extend2, hn, PartitionPathRenaming.agree_off_iff.1 (hg.1 (extend2 I a)) n hn]
  have inj : Function.Injective fun a : BinaryAssignment I => fun n : I => g (extend2 I a) n :=
    fun a b h => extend_injective2 (g.injective (by
      rw [← key a, ← key b]; exact congrArg (extend2 I) h))
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj), key⟩

theorem exists_word_equiv_of_renaming {g : Equiv.Perm (Config BinaryIndex)} (hg : Renaming g I) (j : ℕ) :
    ∃ e : CMFieldProperties2 I j ≃ CMFieldProperties2 I j, ∀ (Y : ConfigPartition BinaryIndex) ω ω',
      (e ω).component2 (Y.move g) = (e ω').component2 (Y.move g) ↔ ω.component2 Y = ω'.component2 Y := by
  obtain ⟨τ, hτ⟩ := exists_assignment_perm_of_renaming hg
  let f (τ : Equiv.Perm (BinaryAssignment I)) (ω : CMFieldProperties2 I j) : CMFieldProperties2 I j :=
    ⟨fun i => τ (ω.1 i), BalancedWords.IsBalanced.permute_symbols ω.2 τ⟩
  let e : CMFieldProperties2 I j ≃ CMFieldProperties2 I j := ⟨f τ, f τ.symm,
    fun ω => Subtype.ext (funext fun _ => τ.symm_apply_apply _),
    fun ω => Subtype.ext (funext fun _ => τ.apply_symm_apply _)⟩
  have he : ∀ ω i, (e ω).1 i = τ (ω.1 i) := fun _ _ => rfl
  exact ⟨e, fun Y ω ω' => by
    simp only [CMFieldProperties2.class_word_eq_iff, he, hτ, PartitionPathRenaming.move_iff, Equiv.symm_apply_apply]⟩

theorem renaming_mono {g : Equiv.Perm (Config BinaryIndex)} (hg : Renaming g I) (h : I ⊆ J) :
    Renaming g J :=
  PartitionPathRenaming.renaming_mono hg h

end AuxiliaryTheory.PlanarValuation
