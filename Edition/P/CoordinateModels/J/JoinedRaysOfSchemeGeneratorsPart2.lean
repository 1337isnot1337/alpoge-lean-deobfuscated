/- Reading edition
Defines nonnegative combinations of scheme generators across levels and proves linearity,
cone membership, Gram formulas, mass identities, symmetry and comparison properties.
-/

module
public import P.CoordinateModels.W.WindowSchemeGeneratorConePart2
public import P.Auxiliary.F.FiniteBoxSumsAndGramPairings

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W}
namespace Scheme2
variable (S : Scheme2 D)

def joinedRays (γ : ℝ → ℝ≥0) (n : ℕ) (a : Fin n → ℝ≥0) : LevelFunction W n := fun E =>
  coneSum Finset.univ fun j : Fin n => a j • S.G γ n (j + 1) E

variable {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {E : SampleDomain → ZMod (p ^ n)}

theorem line_family_zero (γ : ℝ → ℝ≥0) (E : SampleDomain → ZMod (p ^ n)) : S.joinedRays γ n 0 E = 0 :=
  finsetBoxSum_zero fun _ _ => MetricCone.zero_smul' _

theorem line_family_smul (γ : ℝ → ℝ≥0) (t : ℝ≥0) (a : Fin n → ℝ≥0) (E : SampleDomain → ZMod (p ^ n)) :
    S.joinedRays γ n (t • a) E = t • S.joinedRays γ n a E := by
  rw [joinedRays, joinedRays, smul_box_sum]
  exact finsetBoxSum_congr fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_smul]

theorem cone_generators_stepLevel (hγ : isWindowWeight p γ) {j : ℕ} (hj : j ≤ n) (E : SampleDomain → ZMod (p ^ n)) :
    Cone (S.coneGenerators n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)

theorem cone_smul_stepLevel_succ (hγ : isWindowWeight p γ) (t : ℝ≥0) (j : Fin n) (E : SampleDomain → ZMod (p ^ n)) :
    Cone (S.coneGenerators n E) (t • S.G γ n (j + 1) E) :=
  .smul t (S.cone_generators_stepLevel hγ j.2 E)

theorem top_mem2 (E : SampleDomain → ZMod (p ^ n)) : Cone (S.coneGenerators n E) (partitionValue W E) :=
  .gen (.inr (.inr rfl))

variable [W.IsDense]

theorem line_family_mem_cone (hγ : isWindowWeight p γ) (hE : Uniform2 E) (a : Fin n → ℝ≥0) :
    Cone (S.coneGenerators n E) (S.joinedRays γ n a E) :=
  (S.generator_cone_flat_polar_fixed hE).1.finsetBoxSum_mem fun j _ => S.cone_smul_stepLevel_succ hγ (a j) j E

theorem line_family_add (hγ : isWindowWeight p γ) (hE : Uniform2 E) (a b : Fin n → ℝ≥0) :
    S.joinedRays γ n (a + b) E = S.joinedRays γ n a E ⊞₂ S.joinedRays γ n b E := by
  have flat := (S.generator_cone_flat_polar_fixed (n := n) hE).1
  have m := fun c j => S.cone_smul_stepLevel_succ hγ c j E
  rw [joinedRays, joinedRays, joinedRays, ← flat.finsetBoxSum_box (fun j _ => m (a j) j) fun j _ => m (b j) j]
  refine finsetBoxSum_congr fun j _ => flat.ext (m _ j) (flat.box _ (m _ j) _ (m _ j)) fun z hz => ?_
  rw [flat.add _ (m _ j) _ (m _ j) z hz, inner_smul_right2, inner_smul_right2, inner_smul_right2, Pi.add_apply,
    NNReal.coe_add, add_mul]

theorem line_family_single_support (hγ : isWindowWeight p γ) (hE : Uniform2 E) {a : Fin n → ℝ≥0} (j : Fin n)
    (ha : ∀ j' ≠ j, a j' = 0) : S.joinedRays γ n a E = a j • S.G γ n (j + 1) E :=
  (S.generator_cone_flat_polar_fixed hE).1.finsetBoxSum_eq_single (Finset.mem_univ j) (S.cone_smul_stepLevel_succ hγ _ j E) fun j' _ e => by
    rw [ha j' e, MetricCone.zero_smul']

theorem gram_line_family_line_family (hγ : isWindowWeight p γ) (hγ' : isWindowWeight p γ') (hE : Uniform2 E) (a b : Fin n → ℝ≥0) :
    pairing2 (S.joinedRays γ n a E) (S.joinedRays γ' n b E) =
      ∑ j : Fin n, ∑ j' : Fin n, (a j : ℝ) * ((min (j : ℕ) j' + 1) * logInner p γ γ') * b j' := by
  rw [joinedRays, joinedRays, (S.generator_cone_flat_polar_fixed hE).1.inner_cone_sum_cone_sum (fun j _ => S.cone_smul_stepLevel_succ hγ (a j) j E)
    fun j _ => S.cone_smul_stepLevel_succ hγ' (b j) j E]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [inner_smul_left2, inner_smul_right2, S.gram γ γ' n _ _ E hγ hγ' j.2 j'.2 hE, Nat.succ_min_succ]
  push_cast
  ring

theorem gram_line_family_partition (hγ : isWindowWeight p γ) (hE : Uniform2 E) (a : Fin n → ℝ≥0) :
    pairing2 (S.joinedRays γ n a E) (partitionValue W E) = EffectiveMixedShimuraModelForm.mass2 n (logIntegral p γ) a := by
  rw [inner_comm, joinedRays, (S.generator_cone_flat_polar_fixed hE).1.sum_inner_le_inner_finset_box_sum (S.top_mem2 E) fun j _ => S.cone_smul_stepLevel_succ hγ (a j) j E,
    EffectiveMixedShimuraModelForm.mass2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right2, S.gram_partition_generator hγ j.2 hE]
  push_cast
  ring

theorem line_family_symmetric (hγ : isWindowWeight p γ) (a : Fin n → ℝ≥0) : EquivariantPolarFamily (S.joinedRays γ n a) where
  eqv g E hE := by
    rw [joinedRays, joinedRays, smul_finset_box_sum]
    exact finsetBoxSum_congr fun j _ => ((S.up_symmetric hγ j.2).eqv.smul (a j)) g E hE
  outputNode E hE := ((S.generator_cone_flat_polar_fixed hE).2 _ (S.line_family_mem_cone hγ hE a)).1

theorem line_family_unit_invariant (hγ : isWindowWeight p γ) (a : Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : Uniform2 E) :
    S.joinedRays γ n a (fun ω => β * E ω) = S.joinedRays γ n a E := by
  simp only [joinedRays]
  exact finsetBoxSum_congr fun j _ => by rw [S.generator_unit_invariant hγ j.2 β hE]

private theorem add_add_add_comm_of_cone {E E' : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.coneGenerators n E) x) (hx' : Cone (S.coneGenerators n E) x') (hy : Cone (S.coneGenerators n E') y)
    (hy' : Cone (S.coneGenerators n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := nondegenerate_pair_iff.1 hE
  have c := (S.generator_cone_flat_polar_fixed h₁).2
  have c' := (S.generator_cone_flat_polar_fixed h₂).2
  exact (indep_product_formulas ind (c x hx).1 (c x' hx').1 (c _ (hx.box hx')).1 (c x hx).2 (c x' hx').2
    (c' y hy).2 (c' y' hy').2).2.2.symm

private theorem taggedSlot_add (hγ : isWindowWeight p γ) {χ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : DigitCombination.TaggedSlotIndex χ (S.joinedRays γ n a) (S.joinedRays γ n b))
    (s' : DigitCombination.TaggedSlotIndex χ (S.joinedRays γ n a') (S.joinedRays γ n b')) :
    DigitCombination.TaggedSlotIndex χ (S.joinedRays γ n (a + a')) (S.joinedRays γ n (b + b')) := fun E E' hE => by
  obtain ⟨h₁, h₂, -⟩ := nondegenerate_pair_iff.1 hE
  have hs := DigitCombination.nondegenerate_shear2 hE χ
  have h₃ := (nondegenerate_pair_iff.1 hs).1
  have m := fun {E : SampleDomain → ZMod (p ^ n)} (h : Uniform2 E) => S.line_family_mem_cone hγ h
  rw [S.line_family_add hγ h₃ a a', S.line_family_add hγ h₂ b b', S.line_family_add hγ h₁ a a',
    S.add_add_add_comm_of_cone hs (m h₃ a) (m h₃ a') (m h₂ b) (m h₂ b'),
    S.add_add_add_comm_of_cone hE (m h₁ a) (m h₁ a') (m h₂ b) (m h₂ b'),
    s E E' hE, s' E E' hE]

theorem line_family_shift_of_bounds (hγ : isWindowWeight p γ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0}
    (hab : ∀ m, EffectiveMixedShimuraModelForm.level2 a m ≤ EffectiveMixedShimuraModelForm.level2 b m) :
    DigitCombination.TaggedSlotIndex χ (S.joinedRays γ n a) (S.joinedRays γ n b) := by
  classical
  let P := fun (A B : Unit × Fin n → ℝ≥0) =>
    DigitCombination.TaggedSlotIndex χ (S.joinedRays γ n fun j => A ((), j)) (S.joinedRays γ n fun j => B ((), j))
  have one : ∀ (j : Fin n) (t : ℝ≥0) E, Uniform2 E →
      S.joinedRays γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E =
        t • S.G γ n (j + 1) E :=
    fun j t E hE => by
      rw [S.line_family_single_support hγ hE j fun k hk =>
          Pi.single_eq_of_ne (fun e => hk (congrArg Prod.snd e)) _,
        Pi.single_eq_same]
  exact DigitCombination.tail_dominance_induction (P := P) 0 (A := fun q => a q.2) (B := fun q => b q.2)
    (fun _ _ _ _ s s' => S.taggedSlot_add hγ s s')
    (fun B E E' _ => by
      change S.joinedRays γ n 0 _ ⊞₂ _ = S.joinedRays γ n 0 _ ⊞₂ _
      rw [S.line_family_zero, S.line_family_zero])
    (fun _ _ _ h => absurd h (Nat.not_lt_zero _))
    (fun _ j j' t h => by
      simpa using (((S.sh γ n (j + 1) (j' + 1) 0 hγ j.2 j'.2 (by simp; omega)).mul χ).smul t).congr
        (one j t) (one j' t))
    fun _ m => hab m

theorem line_family_le_smul_partition (hγ : isWindowWeight p γ) (le : ∀ μ, γ μ ≤ lam) (a : Fin n → ℝ≥0) :
    Le (S.joinedRays γ n a) fun E => (lam * ∑ j, a j) • partitionValue W E := by
  classical
  rcases n with _ | n
  · intro E E' _
    rw [Subsingleton.elim a 0, S.line_family_zero, S.line_family_zero]
  set c := ∑ j, a j
  let b : Fin (n + 1) → ℝ≥0 := Pi.single (Fin.last n) c
  have hab : ∀ m, EffectiveMixedShimuraModelForm.level2 a m ≤ EffectiveMixedShimuraModelForm.level2 b m := fun m => by
    unfold EffectiveMixedShimuraModelForm.level2
    rcases le_or_gt m n with hm | hm
    · rw [Finset.sum_eq_single (f := fun j : Fin (n + 1) => if m ≤ (j : ℕ) then b j else 0)
        (Fin.last n)
        (fun j _ hj => by simp [b, Pi.single_eq_of_ne hj]) (by simp)]
      simpa [b, hm] using Finset.sum_le_sum fun j _ => (by split_ifs <;> simp : _ ≤ a j)
    · exact (Finset.sum_eq_zero fun j _ => ite_eq_right_iff.2 fun h => absurd h (by omega)).trans_le
        zero_le
  have le₁ : Le (S.joinedRays γ (n + 1) a) fun E => c • S.G γ (n + 1) (n + 1) E :=
    DigitCombination.taggedSlot_one_iff_le.1 ((S.line_family_shift_of_bounds hγ 1 hab).congr (fun _ _ => rfl) fun E hE => by
      rw [S.line_family_single_support hγ hE (Fin.last n) fun j hj => Pi.single_eq_of_ne hj _]
      simp [b])
  have hScaledG : EquivariantPolarFamily fun E => c • S.G γ (n + 1) (n + 1) E :=
    ⟨(S.up_symmetric hγ le_rfl).eqv.smul c,
      fun E hE => ((S.generator_cone_flat_polar_fixed hE).2 _ (.smul c (S.cone_generators_stepLevel hγ le_rfl E))).1⟩
  have hz : (fun E : SampleDomain → ZMod (p ^ (n + 1)) => (lam * c) • partitionValue W E) = fun E => c • lam • partitionValue W E :=
    funext fun E => by rw [mul_comm, mul_smul]
  rw [hz]
  exact PrimeCoordinates.Le.trans (S.line_family_symmetric hγ a).eqv hScaledG ((partitionElement_equivariant.smul lam).smul c) le₁
    (DigitCombination.taggedSlot_one_iff_le.1 ((DigitCombination.taggedSlot_one_iff_le.2 (S.generator_le_smul_partition hγ le le_rfl)).smul c))

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem isAdmissibleWeight_low (hγ : isWindowWeight p γ) (j i : ℕ) : isAdmissibleWeight p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, isWindowWeight.topPath.1]

theorem exists_digit_sum_control_line_family (hγ : isWindowWeight p γ) (hE : Uniform2 E) (a : Fin n → ℝ≥0) :
    ∃ δ : ℕ → ℝ → ℝ≥0, (∀ i, isAdmissibleWeight p (δ i)) ∧
      ControlledApprox (prefixPartitionSum W n E) (S.joinedRays γ n a E) (weighted_digit_sum_mem D n δ E) := by
  let R := fun x y : W.M.F => ∃ j ≤ n, x = S.G γ n j E ∧ y = weighted_digit_sum_mem D n (low γ j) E
  obtain ⟨E', -, ind⟩ := exists_nondegenerate_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_representative_of_blocks ind.symm
  obtain ⟨hDigitSumsOpposite, -, -, hEvalPairingCancels, -⟩ := digit_sums_opposite_and_cancel (D := D) hE hB
  have G : ControlledSpanData (prefixPartitionSum W n E) (oppositeDigitSum W n B E) (DigitCombination.digitSumSet D E) R := by
    refine ⟨hDigitSumsOpposite, DigitCombination.digitSumSet_flat hE, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact hEvalPairingCancels δ hδ
    · rintro x y ⟨j, -, -, rfl⟩
      exact ⟨_, isAdmissibleWeight_low hγ j, rfl⟩
    · rintro x y ⟨j, hj, rfl, rfl⟩
      exact S.generator_controlled_by_digit_sum hγ hj hE
    · rintro x y x' y' ⟨j, hj, rfl, rfl⟩ ⟨j', hj', rfl, rfl⟩
      have term : ∀ i, ∫ μ, (low γ j i μ * low γ j' i μ : ℝ) ∂logMeasure p =
          if i < min j j' then logInner p γ γ else 0 := fun i => by
        by_cases h : i < j <;> by_cases h' : i < j' <;> simp [low, h, h', logInner, lt_min_iff]
      rw [(weighted_digit_sum_linear_and_gram (isAdmissibleWeight_low hγ j) (isAdmissibleWeight_low hγ j') 1 hE).2.2,
        D.measure_eq_canonical (by have := S.hScaledBound8; omega),
        Finset.sum_congr rfl fun i _ => term i,
        ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi =>
          ite_eq_right (Finset.mem_range.not.1 hi),
        Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.1 hi), Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, S.gram γ γ n j j' E hγ hγ hj hj' hE]
  have span : Span R (S.joinedRays γ n a E)
      (coneSum Finset.univ fun j : Fin n => a j • weighted_digit_sum_mem D n (low γ (j + 1)) E) :=
    Span.coneSum fun j _ => .smul _ (.gen ⟨j + 1, j.2, rfl, rfl⟩)
  obtain ⟨δ, hδ, e⟩ := G.combine_mem span
  exact ⟨δ, hδ, e ▸ G.controlledApprox span⟩

end Scheme2
end AuxiliaryTheory.CoordinateModels
