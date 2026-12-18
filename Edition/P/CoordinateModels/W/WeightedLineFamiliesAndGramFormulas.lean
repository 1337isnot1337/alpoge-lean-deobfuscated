/- Reading edition
Defines lineFamily ∑ a_j•S.G γ n (j+1) E. For dense W, window γ, uniform E gives Gram
formulas, equivariance, unit/shift laws, γ≤lam partition bounds, and digit control.
-/

module
public import P.CoordinateModels.S.SchemeGeneratorConesAndComplements
public import P.Auxiliary.F.FiniteSumsInFlatMetricSubcones

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {D : WeightedSupportSystem W}
namespace WindowWeightScheme
variable (S : WindowWeightScheme D)

def lineFamily (γ : ℝ → ℝ≥0) (n : ℕ) (a : Fin n → ℝ≥0) : LevelFunction W n := fun E =>
  coneSum Finset.univ fun j : Fin n => a j • S.G γ n (j + 1) E

variable {γ γ' : ℝ → ℝ≥0} {n : ℕ} {lam : ℝ≥0} {E : SampleDomain → ZMod (p ^ n)}

theorem line_family_zero (γ : ℝ → ℝ≥0) (E : SampleDomain → ZMod (p ^ n)) : S.lineFamily γ n 0 E = 0 :=
  finsetBoxSum_zero fun _ _ => MetricCone.zero_smul2 _

theorem line_family_smul (γ : ℝ → ℝ≥0) (t : ℝ≥0) (a : Fin n → ℝ≥0) (E : SampleDomain → ZMod (p ^ n)) :
    S.lineFamily γ n (t • a) E = t • S.lineFamily γ n a E := by
  rw [lineFamily, lineFamily, smul_finset_box_sum2]
  exact finsetBoxSum_congr fun j _ => mul_smul _ _ _

theorem cone_generators_stepLevel (hγ : isWindowWeight p γ) {j : ℕ} (hj : j ≤ n) (E : SampleDomain → ZMod (p ^ n)) : Cone (S.coneGenerators n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)

theorem cone_smul_stepLevel_succ (hγ : isWindowWeight p γ) (t : ℝ≥0) (j : Fin n) (E : SampleDomain → ZMod (p ^ n)) :
    Cone (S.coneGenerators n E) (t • S.G γ n (j + 1) E) := .smul t (S.cone_generators_stepLevel hγ j.2 E)

theorem partitionValue_mem_cone (E : SampleDomain → ZMod (p ^ n)) : Cone (S.coneGenerators n E) (partitionValue W E) := .gen (.inr (.inr rfl))

variable [W.IsDense]

theorem line_family_mem_cone (hγ : isWindowWeight p γ) (hE : Uniform2 E) (a : Fin n → ℝ≥0) : Cone (S.coneGenerators n E) (S.lineFamily γ n a E) :=
  (S.generator_cone_flat_polar_fixed hE).1.finsetBoxSum_mem fun j _ => S.cone_smul_stepLevel_succ hγ (a j) j E

theorem line_family_add (hγ : isWindowWeight p γ) (hE : Uniform2 E) (a b : Fin n → ℝ≥0) :
    S.lineFamily γ n (a + b) E = S.lineFamily γ n a E ⊞₂ S.lineFamily γ n b E := by
  rw [lineFamily, lineFamily, lineFamily, ← (S.generator_cone_flat_polar_fixed hE).1.finsetBoxSum_box (fun j _ => S.cone_smul_stepLevel_succ hγ (a j) j E)
    fun j _ => S.cone_smul_stepLevel_succ hγ (b j) j E]
  exact finsetBoxSum_congr fun j _ => (smul_box_smul_same _ _ _).symm

theorem line_family_single_support (hγ : isWindowWeight p γ) (hE : Uniform2 E) {a : Fin n → ℝ≥0} (j : Fin n) (ha : ∀ j' ≠ j, a j' = 0) :
    S.lineFamily γ n a E = a j • S.G γ n (j + 1) E :=
  (S.generator_cone_flat_polar_fixed hE).1.finsetBoxSum_eq_single (Finset.mem_univ j) (S.cone_smul_stepLevel_succ hγ (a j) j E) fun j' _ e => by
    rw [ha j' e, MetricCone.zero_smul2]

theorem gram_line_family_line_family (hγ : isWindowWeight p γ) (hγ' : isWindowWeight p γ') (hE : Uniform2 E) (a b : Fin n → ℝ≥0) :
    pairing2 (S.lineFamily γ n a E) (S.lineFamily γ' n b E) =
      ∑ j : Fin n, ∑ j' : Fin n, (a j : ℝ) * ((min (j : ℕ) j' + 1) * logInner p γ γ') * b j' := by
  rw [lineFamily, lineFamily, (S.generator_cone_flat_polar_fixed hE).1.inner_cone_sum_cone_sum (fun j _ => S.cone_smul_stepLevel_succ hγ (a j) j E)
    fun j _ => S.cone_smul_stepLevel_succ hγ' (b j) j E]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [inner_smul_left2, inner_smul_right2, S.gram γ γ' n _ _ E hγ hγ' j.2 j'.2 hE, Nat.succ_min_succ]
  push_cast
  ring

theorem gram_line_family_partition (hγ : isWindowWeight p γ) (hE : Uniform2 E) (a : Fin n → ℝ≥0) :
    pairing2 (S.lineFamily γ n a E) (partitionValue W E) = GrowthScaleModels.weightedLevelMass n (logIntegral p γ) a := by
  rw [inner_comm, lineFamily, (S.generator_cone_flat_polar_fixed hE).1.inner_finsetBoxSum_eq_sum (S.partitionValue_mem_cone E) fun j _ => S.cone_smul_stepLevel_succ hγ (a j) j E, GrowthScaleModels.weightedLevelMass]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right2, S.gram_partition_generator hγ j.2 hE]
  push_cast
  ring

theorem line_family_symmetric (hγ : isWindowWeight p γ) (a : Fin n → ℝ≥0) : EquivariantPolarFamily (S.lineFamily γ n a) where
  eqv g E hE := by
    rw [lineFamily, smul_finset_box_sum]
    exact finsetBoxSum_congr fun j _ => by rw [smul_comm, (S.up_symmetric hγ j.2).eqv g E hE]
  inFixedPolar E hE := ((S.generator_cone_flat_polar_fixed hE).2 _ (S.line_family_mem_cone hγ hE a)).1

theorem line_family_unit_invariant (hγ : isWindowWeight p γ) (a : Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : Uniform2 E) :
    S.lineFamily γ n a (fun ω => β * E ω) = S.lineFamily γ n a E :=
  finsetBoxSum_congr fun j _ => by rw [S.generator_unit_invariant hγ j.2 β hE]

private theorem add_add_add_comm_of_cone {E E' : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 (pair2 E E')) {x x' y y' : W.M.F}
    (hx : Cone (S.coneGenerators n E) x) (hx' : Cone (S.coneGenerators n E) x') (hy : Cone (S.coneGenerators n E') y)
    (hy' : Cone (S.coneGenerators n E') y') : (x ⊞₂ x') ⊞₂ (y ⊞₂ y') = (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') := by
  obtain ⟨h₁, h₂, ind⟩ := uniform_pair_iff.1 hE
  have sub := (S.generator_cone_flat_polar_fixed h₁).2
  have sub' := (S.generator_cone_flat_polar_fixed h₂).2
  exact (indep_product_formulas ind (sub _ hx).1 (sub _ hx').1 (sub _ (hx.box hx')).1 (sub _ hx).2 (sub _ hx').2
    (sub' _ hy).2 (sub' _ hy').2).2.2.symm

private theorem shearInvariant_add (hγ : isWindowWeight p γ) {χ : ZMod (p ^ n)} {a b a' b' : Fin n → ℝ≥0}
    (s : DigitCombination.ShearInvariant χ (S.lineFamily γ n a) (S.lineFamily γ n b)) (s' : DigitCombination.ShearInvariant χ (S.lineFamily γ n a') (S.lineFamily γ n b')) :
    DigitCombination.ShearInvariant χ (S.lineFamily γ n (a + a')) (S.lineFamily γ n (b + b')) := fun E E' hE => by
  have hChiAux := DigitCombination.nondegenerate_shear2 hE χ
  obtain ⟨h₁, h₂, -⟩ := uniform_pair_iff.1 hE
  have h₃ := (uniform_pair_iff.1 hChiAux).1
  have m := fun {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) => S.line_family_mem_cone hγ hE
  rw [S.line_family_add hγ h₃, S.line_family_add hγ h₁, S.line_family_add hγ h₂, S.add_add_add_comm_of_cone hChiAux (m h₃ _) (m h₃ _) (m h₂ _) (m h₂ _),
    S.add_add_add_comm_of_cone hE (m h₁ _) (m h₁ _) (m h₂ _) (m h₂ _), s E E' hE, s' E E' hE]

theorem line_family_shift_of_bounds (hγ : isWindowWeight p γ) (χ : ZMod (p ^ n)) {a b : Fin n → ℝ≥0} (hab : ∀ m, GrowthScaleModels.tailWeight a m ≤ GrowthScaleModels.tailWeight b m) :
    DigitCombination.ShearInvariant χ (S.lineFamily γ n a) (S.lineFamily γ n b) := by
  have single : ∀ (j : Fin n) t E, Uniform2 E →
      S.lineFamily γ n (fun k => (Pi.single ((), j) t : Unit × Fin n → ℝ≥0) ((), k)) E = t • S.G γ n (j + 1) E :=
    fun j t E hE => by rw [S.line_family_single_support hγ hE j fun _ e => by simp [e], Pi.single_eq_same]
  refine DigitCombination.tail_dominance_induction (ι := Unit) 0
    (P := fun A B => DigitCombination.ShearInvariant χ (S.lineFamily γ n fun k => A ((), k)) (S.lineFamily γ n fun k => B ((), k)))
    (fun A B A' B' s s' => S.shearInvariant_add hγ s s') (fun B E E' _ => ?_) (fun _ _ _ hj => absurd hj (Nat.not_lt_zero _))
    (fun _ j j' t hj => ?_) (A := fun q => a q.2) (B := fun q => b q.2) fun _ m => hab m
  · exact congrArg (· ⊞₂ _) ((S.line_family_zero γ _).trans (S.line_family_zero γ _).symm)
  · have gen := (S.sh γ n (j + 1) (j' + 1) 0 hγ j.2 j'.2 (by simpa using hj)).mul χ
    rw [Fin.val_zero, pow_zero, one_mul] at gen
    exact (gen.smul t).congr (single j t) (single j' t)

theorem line_family_le_smul_partition (hγ : isWindowWeight p γ) (le : ∀ μ, γ μ ≤ lam) (a : Fin n → ℝ≥0) :
    Le (S.lineFamily γ n a) fun E => (lam * ∑ j, a j) • partitionValue W E := by
  cases n with
  | zero => exact fun E E' _ => by simp [lineFamily]
  | succ m =>
    have top : DigitCombination.ShearInvariant 1 (S.lineFamily γ (m + 1) a) fun E => (∑ j, a j) • S.G γ (m + 1) (m + 1) E := by
      refine (S.line_family_shift_of_bounds hγ 1 (b := Pi.single (Fin.last m) (∑ j, a j)) fun k => ?_).congr (fun _ _ => rfl)
        fun E hE => by rw [S.line_family_single_support hγ hE (Fin.last m) fun _ e => by simp [e], Pi.single_eq_same, Fin.val_last]
      refine le_of_le_of_eq ?_ (Finset.sum_eq_single (Fin.last m) (fun j _ e => by simp [e]) (by simp)).symm
      rw [Pi.single_eq_same, Fin.val_last]
      split_ifs with hk
      · exact Finset.sum_le_sum fun j _ => by split_ifs <;> simp
      · exact (Finset.sum_eq_zero fun j _ => ite_eq_right fun h => hk (h.trans j.is_le)).le
    have hGAtSameLevel := S.up_symmetric hγ (le_refl (m + 1))
    have mid : EquivariantPolarFamily fun E => (∑ j, a j) • S.G γ (m + 1) (m + 1) E :=
      ⟨fun g E hE => by rw [smul_comm, hGAtSameLevel.eqv g E hE], fun E hE => (hGAtSameLevel.inFixedPolar E hE).smul _⟩
    have last := (S.generator_le_smul_partition hγ le (le_refl (m + 1))).smul (∑ j, a j)
    simp only [smul_smul, mul_comm (∑ j, a j)] at last
    exact (DigitCombination.shearInvariant_one_iff_le.1 top).trans (S.line_family_symmetric hγ a).eqv mid
      (fun g E hE => by rw [smul_comm, partitionElement_equivariant g E hE]) last

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem isAdmissibleWeight_low (hγ : isWindowWeight p γ) (j i : ℕ) : isAdmissibleWeight p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, DigitCombination.zero_weight_admissible]

include S in
private theorem gram_weightedDigitSum_low (hγ : isWindowWeight p γ) (hE : Uniform2 E) {j j' : ℕ} (hj : j ≤ n) :
    pairing2 (weightedDigitConeSum D n (low γ j) E) (weightedDigitConeSum D n (low γ j') E) = (min j j' : ℕ) * logInner p γ γ := by
  rw [(weighted_digit_sum_linear_and_gram (isAdmissibleWeight_low hγ j) (isAdmissibleWeight_low hγ j') 1 hE).2.2, D.measure_eq_canonical (le_trans (by norm_num) S.seven_le_prime),
    ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi => by
      rcases min_le_iff.1 (not_lt.1 (Finset.mem_range.not.1 hi)) with h | h <;> simp [low, h.not_gt],
    Finset.sum_congr rfl (g := fun _ => logInner p γ γ) fun i hi => by
      obtain ⟨h, h'⟩ := lt_min_iff.1 (Finset.mem_range.1 hi)
      simp [low, h, h', logInner]]
  simp

theorem exists_digit_sum_control_line_family (hγ : isWindowWeight p γ) (hE : Uniform2 E) (a : Fin n → ℝ≥0) :
    ∃ δ : ℕ → ℝ → ℝ≥0, (∀ i, isAdmissibleWeight p (δ i)) ∧ ControlledApprox (prefixPartitionSum W n E) (S.lineFamily γ n a E) (weightedDigitConeSum D n δ E) := by
  obtain ⟨E', -, ind⟩ := exists_uniform_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_representative_of_blocks ind.symm
  obtain ⟨hDigitSumsOpposite, -, -, hEvalPairingCancels, -⟩ := digit_sums_opposite_and_cancel (D := D) hE hB
  have G : ControlledSpanData (prefixPartitionSum W n E) (oppositeDigitSum W n B E) (DigitCombination.digitSumSet D E)
      fun x y => ∃ j ≤ n, x = S.G γ n j E ∧ y = weightedDigitConeSum D n (low γ j) E := by
    refine ⟨hDigitSumsOpposite, DigitCombination.digitSumSet_flat hE, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨δ, hδ, rfl⟩
      exact hEvalPairingCancels δ hδ
    · rintro _ _ ⟨j, -, -, rfl⟩
      exact ⟨_, isAdmissibleWeight_low hγ j, rfl⟩
    · rintro _ _ ⟨j, hj, rfl, rfl⟩
      exact S.generator_controlled_by_digit_sum hγ hj hE
    · rintro _ _ _ _ ⟨j, hj, rfl, rfl⟩ ⟨j', hj', rfl, rfl⟩
      rw [S.gram_weightedDigitSum_low hγ hE hj, S.gram γ γ n j j' E hγ hγ hj hj' hE]
  have span : Span _ (S.lineFamily γ n a E) _ :=
    Span.coneSum fun (j : Fin n) _ => .smul (a j) (.gen (S := fun x y =>
      ∃ j ≤ n, x = S.G γ n j E ∧ y = weightedDigitConeSum D n (low γ j) E) ⟨j + 1, j.2, rfl, rfl⟩)
  obtain ⟨δ, hδ, e⟩ := G.right_mem span
  exact ⟨δ, hδ, e ▸ G.controlledApprox span⟩

end WindowWeightScheme
end AuxiliaryTheory.CoordinateModels
