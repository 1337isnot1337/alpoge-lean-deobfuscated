/- Reading edition
Builds sheared Box pairs and ZMod splittings. Eventually in scaleFilter for 1 ≤ C₀,
wide ZMod lifts and BoxLaw variables admit uniform mod p^n approximations, and
split-scale sums have BoxLaw with approximate shears and independent mod p^n residues.
-/

module

public import P.PrimeCoordinates.A.AsymptoticScalesAndExceptionalPrimes
public import P.AdditionalResults.S.SevenModuleAggregateImport
import P.PrimeCoordinates.M.ModularDigitCouplingsAndCenteredShears

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone

variable {Γ Δ : Type}

def lift2 {q : ℕ} (X : SampleDomain → ZMod q) : SampleDomain → ℤ := fun ω => ((X ω).val : ℤ)
def project2 (m : ℕ) (V : SampleDomain → ℤ) : SampleDomain → ZMod m := fun ω => (V ω : ZMod m)
def shift2 {q : ℕ} (X : SampleDomain → ZMod q) (V : SampleDomain → ℤ) : SampleDomain → ZMod q := fun ω => X ω + (V ω : ZMod q)
def PrimePowerApproximation (s : Sc) {m : ℕ} [NeZero m] (E : SampleDomain → ZMod m) (V : SampleDomain → ℤ) : Prop :=
  Uniform2 E ∧ prob (fun ω => E ω ≠ project2 m V ω) ≤ s.J⁻¹ ^ 4
instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
instance (p : Nat.Primes) : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩
def HasUniformPrimePowerApproximations (s : Sc) (n C₀ : ℕ) (V : SampleDomain → ℤ) : Prop := Loc V ∧ ∀ p : PrimeInDyadicInterval C₀ s.J,
  ∃ E : SampleDomain → ZMod ((p.1 : ℕ) ^ n), Uniform2 E ∧ prob (fun ω => E ω ≠ project2 _ V ω) ≤ 2 * s.J⁻¹ ^ 5
open Classical in
def BoxLaw (J z : ℝ) (L : SampleDomain → ℤ) : Prop :=
  ∃ I, ConfigPartition.DependsOnlyOn (Setoid.ker L) I ∧ ∀ A : Set ℤ, |finiteProb I (fun ω => L ω ∈ A) -
    (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1)| ≤ J⁻¹ ^ 5
def centeredCoord (z : ℝ) (l : ℕ) : SampleDomain → ℤ := fun ω => lift2 (coord2 (2 * ⌊Real.exp z⌋₊ + 1) l) ω - ⌊Real.exp z⌋₊
def centeredCoordIndex (z : ℝ) (l : ℕ) : CoordSlot := digitIndex (2 * ⌊Real.exp z⌋₊ + 1) l

structure Box (q q' : ℕ) where
  firstIndex : ℕ
  secondIndex : ℕ
  ne : digitIndex q firstIndex ≠ digitIndex q' secondIndex
  g : ℕ → RenamingGroup
  g_add : ∀ v v', g (v + v') = g v * g v'
  reindex2 : ∀ v, Renaming (g v).1 {digitIndex q firstIndex, digitIndex q' secondIndex}
  hRenameShift : ∀ v : ℕ, rename2 (g v) (coord2 q firstIndex) = shift2 (coord2 q firstIndex) fun ω => v * lift2 (coord2 q' secondIndex) ω
  rename_invariant : ∀ v, rename2 (g v) (coord2 q' secondIndex) = coord2 q' secondIndex
namespace Box
variable {q q' : ℕ} (B : Box q q')
abbrev X : SampleDomain → ZMod q := coord2 q B.firstIndex
abbrev Y : SampleDomain → ZMod q' := coord2 q' B.secondIndex
abbrev I : Finset CoordSlot := {digitIndex q B.firstIndex, digitIndex q' B.secondIndex}
theorem uniform_coordinate_pair [NeZero q] [NeZero q'] (h : 2 ≤ q) (h' : 2 ≤ q') : Uniform2 (pair2 B.X B.Y) :=
  uniform_pair_iff.2 ⟨FiniteProbability.nondegenerate_coord h _, FiniteProbability.nondegenerate_coord h' _, FiniteProbability.indep_coord_of_digit_index_ne B.ne⟩
theorem pair_index_mutual_dependence (h : 2 ≤ q) (h' : 2 ≤ q') : determinedBy (pair2 B.X B.Y) (restrictTo B.I) ∧ determinedBy (restrictTo B.I) (pair2 B.X B.Y) := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero q' := ⟨by omega⟩
  refine ⟨fun ω ω' e => Prod.ext ?_ ?_, fun ω ω' e => funext fun ⟨n, hn⟩ => ?_⟩
  · exact congrArg (FiniteProbability.digitEquivZMod h _) (congrFun e ⟨digitIndex q B.firstIndex, by simp⟩)
  · exact congrArg (FiniteProbability.digitEquivZMod h' _) (congrFun e ⟨digitIndex q' B.secondIndex, by simp⟩)
  · rcases Finset.mem_insert.1 hn with rfl | hn
    · exact (FiniteProbability.digitEquivZMod h _).injective (congrArg Prod.fst e)
    · obtain rfl := Finset.mem_singleton.1 hn
      exact (FiniteProbability.digitEquivZMod h' _).injective (congrArg Prod.snd e)
end Box
set_option linter.unusedVariables false in
theorem exists_box_of_distinct_indices {q q' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') {firstIndex secondIndex : ℕ} (ne : digitIndex q firstIndex ≠ digitIndex q' secondIndex) :
    ∃ B : Box q q', B.firstIndex = firstIndex ∧ B.secondIndex = secondIndex :=
  have : NeZero q := ⟨by omega⟩
  ⟨⟨firstIndex, secondIndex, ne, fun v => FiniteProbability.shearRenaming h ne v, fun v v' => by rw [Nat.cast_add, FiniteProbability.shear_renaming_add],
    fun v => FiniteProbability.renaming_shear_perm h ne v, fun v => FiniteProbability.rename_shear_target h ne v,
    fun v => FiniteProbability.rename_shear_source h ne v⟩, rfl, rfl⟩
theorem exists_coord_index_outside (q : ℕ) (I : Finset CoordSlot) : ∃ l, digitIndex q l ∉ I := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (I.image Prod.snd)
  exact ⟨l, fun h => hl (Finset.mem_image_of_mem Prod.snd h)⟩
theorem coord_dependsOn_singleton (q l : ℕ) : DependsOn (coord2 q l) (({digitIndex q l} : Finset CoordSlot) : Set CoordSlot) :=
  FiniteProbability.coord_dependsOn_singleton q l
theorem exists_rename_coord_outside (q l : ℕ) (I : Finset CoordSlot) :
    ∃ (g : RenamingGroup) (l' : ℕ), digitIndex q l' ∉ I ∧ rename2 g (coord2 q l) = coord2 q l' := by
  obtain ⟨g, I', hd, τ, hg, -, hI, -⟩ := exists_involutive_swap_disjoint {digitIndex q l} I
  refine ⟨g, τ (q - 2) l, fun h => Finset.disjoint_left.1 hd ?_ (Finset.mem_union_right _ h), ?_⟩
  · exact hI ▸ Finset.mem_image_of_mem (permuteIndex τ) (Finset.mem_singleton_self (digitIndex q l))
  · rw [rename2, hg]
    rfl

theorem exists_independent_fresh_realization [Fintype Γ] {Z : SampleDomain → Δ} {V E₀ : SampleDomain → Γ} (hV : Loc V) (h₀ : Uniform2 E₀) (hi : Indep E₀ Z)
    (I : Finset CoordSlot) : ∃ (E : SampleDomain → Γ) (U : Finset CoordSlot), Disjoint I U ∧ Uniform2 E ∧ Indep E Z ∧
      prob (fun ω => E ω ≠ V ω) ≤ prob (fun ω => E₀ ω ≠ V ω) ∧ determinedBy E (pair2 (pair2 Z V) (restrictTo U)) :=
  FiniteProbability.exists_independent_fresh_realization hV h₀ hi I
theorem PrimePowerApproximation.rename2 {s : Sc} {m : ℕ} [NeZero m] {E : SampleDomain → ZMod m} {V : SampleDomain → ℤ} (h : PrimePowerApproximation s E V) (hV : Loc V) (g : RenamingGroup) :
    PrimePowerApproximation s (rename2 g E) (rename2 g V) :=
  ⟨h.1.rename2 g, (prob_rename g (FiniteProbability.loc_comp_binary h.1.1 hV fun e v => e ≠ (v : ZMod m))).trans_le h.2⟩
theorem shift_wraparound_prob_le {q : ℕ} [NeZero q] {X : SampleDomain → ZMod q} {V : SampleDomain → ℤ} (hX : Uniform2 X) (hi : Indep X V) {m : ℝ}
    (hm : ∀ ω, |(V ω : ℝ)| ≤ m) : prob (fun ω => lift2 (shift2 X V) ω ≠ lift2 X ω + V ω) ≤ m / q :=
  FiniteProbability.shift_wraparound_prob_le hX hi hm
theorem exists_div_mod_splitting {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : SampleDomain → ZMod q} {Z : SampleDomain → Δ} (hX : Uniform2 X)
    (hi : Indep X Z) : ∃ (E : SampleDomain → ZMod m) (Q : SampleDomain → Fin (q / m)), Uniform2 (pair2 E Q) ∧ Indep (pair2 E Q) Z ∧
      prob (fun ω => lift2 X ω ≠ lift2 E ω + m * (Q ω : ℕ)) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, hIndep, hτ⟩ := FiniteProbability.exists_digit_splitting (m := m) rfl hX hi
  exact ⟨E, fun ω => (FiniteProbability.finEquivZMod _).symm (K ω),
    hE.comp (uniform_fibers_equiv ((Equiv.refl _).prodCongr (FiniteProbability.finEquivZMod _).symm)),
    FiniteProbability.indep_of_determined_left hIndep fun _ _ e => congrArg (Prod.map id (FiniteProbability.finEquivZMod _).symm) e, hτ⟩
private theorem eventually_prime_power_scale_bound (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, s.J ^ 20 ≤ s.baseSizeBound n C₀ ∧
    ∀ p : PrimeInDyadicInterval C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.baseSizeBound n C₀ := by
  filter_upwards [eventually_size_and_log_bounds n h, eventually_le_J 1] with s hs hJGe
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by linarith [one_le_pow₀ (n := C₀) hJGe]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2, fun p => le_trans ?_ hs.2.2⟩
  push_cast
  gcongr
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
private theorem ratio_bound_of_mul_pow_le {J a q : ℝ} (hJGe : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q) (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have hJPowBound : (64 : ℝ) ≤ J ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hJGe 10)
  refine ⟨(le_mul_of_one_le_right ha (one_le_pow₀ (by linarith))).trans h, ?_⟩
  rw [inv_pow, ← mul_div_assoc, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
  calc 64 * a * J ^ 5 ≤ J ^ 10 * a * J ^ 5 := by gcongr
    _ = a * J ^ 15 := by ring
    _ ≤ q := h
private theorem eventually_shifted_lift_approx (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, ∀ (q : ℕ) [NeZero q] (X : SampleDomain → ZMod q)
    (c : ℤ), s.baseSizeBound n C₀ ≤ q → Uniform2 X → ∀ p : PrimeInDyadicInterval C₀ s.J, ∃ E : SampleDomain → ZMod ((p.1 : ℕ) ^ n), Uniform2 E ∧
      prob (fun ω => E ω ≠ project2 _ (fun ω => lift2 X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [eventually_prime_power_scale_bound n h, eventually_le_J 2] with s hs hJGe q _ X c hq hX p
  have hq' : (s.baseSizeBound n C₀ : ℝ) ≤ q := by exact_mod_cast hq
  have hPow15Le20 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨hm, hτ⟩ := ratio_bound_of_mul_pow_le hJGe (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (q := q)
    (le_trans (by gcongr) ((hs.2 p).trans hq')) (by exact_mod_cast NeZero.pos q)
  obtain ⟨E, hE, -, hEProp⟩ := FiniteProbability.exists_indep_mod_approx (Nat.cast_le.1 hm) hX (FiniteProbability.indep_const_unit hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (uniform_fibers_equiv (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (FiniteProbability.prob_not_le_of_imp hEProp fun ω e => by simp [project2, lift2, e]).trans ?_⟩
  linarith [(by positivity : 0 ≤ (((p.1 : ℕ) ^ n : ℕ) : ℝ) / q)]
theorem eventually_lift_hasUniformPrimePowerApproximations (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, ∀ (q : ℕ) [NeZero q] (X : SampleDomain → ZMod q),
    s.baseSizeBound n C₀ ≤ q → Uniform2 X → HasUniformPrimePowerApproximations s n C₀ (lift2 X) := by
  filter_upwards [eventually_shifted_lift_approx n h, eventually_le_J 0] with s hs hJGe q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (le_mul_of_one_le_left (by positivity) one_le_two)⟩
theorem HasUniformPrimePowerApproximations.hat : ∀ᶠ s : Sc in scaleFilter, ∀ {n C₀ : ℕ} {V : SampleDomain → ℤ}, HasUniformPrimePowerApproximations s n C₀ V → ∀ p : PrimeInDyadicInterval C₀ s.J,
    ∃ E : SampleDomain → ZMod ((p.1 : ℕ) ^ n), PrimePowerApproximation s E V := by
  filter_upwards [eventually_le_J 2] with s hJGe n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  refine ⟨E, hE, hτ.trans ?_⟩
  calc 2 * s.J⁻¹ ^ 5 ≤ s.J * s.J⁻¹ ^ 5 := by gcongr
    _ = s.J⁻¹ ^ 4 := by field_simp
theorem eventually_entropy_error_le (c : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.invLambdaPow c := by
  filter_upwards [eventually_mul_lambda_pow_le_J 3 (4 * c), eventually_le_J 1, eventually_le_lambda 1] with s hc hJGe hl τ N h0 hτ hN
  have hJNonneg : 0 < s.J := by linarith
  have hi : s.J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJGe
  have h32 : s.J⁻¹ ^ 3 ≤ s.J⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hi (by norm_num)
  have hH : Real.binEntropy τ ≤ 2 * s.J⁻¹ :=
    (FiniteProbability.bin_entropy_le_two_mul_sqrt h0 (hτ.trans (pow_le_one₀ (by positivity) hi))).trans
      (by gcongr; exact Real.sqrt_le_iff.2 ⟨by positivity, hτ.trans h32⟩)
  have hTauNLe : τ * N ≤ s.J⁻¹ :=
    calc τ * N ≤ τ * s.J := by gcongr
      _ ≤ s.J⁻¹ ^ 2 * s.J := by gcongr; exact hτ.trans h32
      _ = s.J⁻¹ := by field_simp
  have hsq : √(Real.binEntropy τ + τ * N) ≤ s.lam⁻¹ ^ (2 * c) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans (show _ ≤ 3 * s.J⁻¹ by linarith) ?_⟩
    rw [← pow_mul, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hJNonneg (by positivity), one_mul,
      show 2 * c * 2 = 4 * c by ring]
    exact hc
  calc s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.lam ^ c * s.lam⁻¹ ^ (2 * c) := by gcongr
    _ = s.invLambdaPow c := by rw [Sc.invLambdaPow, two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity)]; simp

theorem BoxLaw.isLocal {J z : ℝ} {L : SampleDomain → ℤ} (h : BoxLaw J z L) : Loc L :=
  let ⟨I, hI, _⟩ := h
  ⟨I, dependsOn_iff_kerOn.2 hI⟩
open Classical in
private theorem boxLaw_iff {J z : ℝ} {L : SampleDomain → ℤ} : BoxLaw J z L ↔ Loc L ∧ ∀ A : Set ℤ, |prob (fun ω => L ω ∈ A) -
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤ J⁻¹ ^ 5 := by
  have box : ∀ A : Set ℤ, (𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0) =
      (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1) := fun A => by
    have c : (Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊).card = 2 * ⌊Real.exp z⌋₊ + 1 := by
      rw [Int.card_Icc]; omega
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, c, ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    push_cast
    rfl
  have count : ∀ {I : Finset CoordSlot}, DependsOn L (I : Set CoordSlot) → ∀ A : Set ℤ,
      prob (fun ω => L ω ∈ A) = finiteProb I fun ω => L ω ∈ A := fun hI A => prob_eq_local fun _ _ e => by rw [hI e]
  simp only [box]
  exact ⟨fun ⟨I, hI, h⟩ => ⟨⟨I, dependsOn_iff_kerOn.2 hI⟩, fun A => count (dependsOn_iff_kerOn.2 hI) A ▸ h A⟩,
    fun ⟨⟨I, hI⟩, h⟩ => ⟨I, dependsOn_iff_kerOn.1 hI, fun A => count hI A ▸ h A⟩⟩
private theorem centered_modulus_ge_two {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using hz)
  omega
open Classical in
private theorem centeredCoord_prob_eq_average {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : prob (fun ω => centeredCoord z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := FiniteProbability.nondegenerate_coord (centered_modulus_ge_two hz) l
  refine (FiniteProbability.prob_eq_average_indicator hX fun x => (x.val : ℤ) + -⌊Real.exp z⌋₊ ∈ A).trans
    ((FiniteProbability.average_zmod_val_add_eq_Ico _ _ fun a => if a ∈ A then (1 : ℝ) else 0).trans (Finset.expect_congr ?_ fun _ _ => rfl))
  ext a
  rw [Finset.mem_Ico, Finset.mem_Icc]
  omega
private theorem loc_centeredCoord (z : ℝ) (l : ℕ) : Loc (centeredCoord z l) :=
  Loc.comp ⟨_, coord_dependsOn_singleton _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val : ℤ) - ⌊Real.exp z⌋₊
theorem centeredCoord_nearly_uniform {J z : ℝ} (hJGe : 0 ≤ J) (hz : 0 ≤ z) (l : ℕ) : BoxLaw J z (centeredCoord z l) :=
  boxLaw_iff.2 ⟨loc_centeredCoord z l, fun A => by rw [centeredCoord_prob_eq_average hz, sub_self, abs_zero]; positivity⟩
set_option linter.unusedVariables false in
theorem abs_centeredCoord_le_exp {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (ω : SampleDomain) : |(centeredCoord z l ω : ℝ)| ≤ Real.exp z := by
  have hlt := ZMod.val_lt (coord2 (2 * ⌊Real.exp z⌋₊ + 1) l ω)
  have hb : |centeredCoord z l ω| ≤ ⌊Real.exp z⌋₊ := by
    rw [centeredCoord, lift2, abs_le]
    omega
  exact le_trans (by exact_mod_cast hb) (Nat.floor_le (Real.exp_pos z).le)
theorem centeredCoord_dependsOn_singleton (z : ℝ) (l : ℕ) : DependsOn (centeredCoord z l) (({centeredCoordIndex z l} : Finset CoordSlot) : Set CoordSlot) :=
  fun _ _ e => by simp only [centeredCoord, lift2, coord_dependsOn_singleton _ l e]
theorem BoxLaw.eventually_uniform_prime_power_approx (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, ∀ (z : ℝ) (L : SampleDomain → ℤ),
    s.logSizeBound n C₀ ≤ z → BoxLaw s.J z L → HasUniformPrimePowerApproximations s n C₀ L := by
  filter_upwards [eventually_shifted_lift_approx n h, eventually_size_and_log_bounds n h, eventually_le_log 1] with s hs hD ht z L hz hL
  have hZNonneg : 0 ≤ z := by linarith [hD.1]
  refine ⟨hL.isLocal, fun p => ?_⟩
  have hq : s.baseSizeBound n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have : s.baseSizeBound n C₀ ≤ ⌊Real.exp z⌋₊ :=
      Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  obtain ⟨E, hE, hτ⟩ := hs _ _ ⌊Real.exp z⌋₊ hq (FiniteProbability.nondegenerate_coord (centered_modulus_ge_two hZNonneg) 0) p
  obtain ⟨I, hI, hI'⟩ := FiniteProbability.exists_common_support (loc_centeredCoord z 0) hL.isLocal
  obtain ⟨g, -, hg⟩ := exists_renaming_mismatch_le hI hI' (ε := s.J⁻¹ ^ 5) fun A => by
    rw [centeredCoord_prob_eq_average hZNonneg]
    exact (abs_sub_le_iff.1 ((boxLaw_iff.1 hL).2 A)).2
  replace hτ := (prob_rename g (FiniteProbability.loc_comp_binary hE.1 (loc_centeredCoord z 0) fun e v => e ≠ (v : ZMod _))).trans_le hτ
  refine ⟨rename2 g E, hE.rename2 g, le_trans (FiniteProbability.event_measure_le_add_of_imp_or fun ω h₁ h₂ => ?_) ((add_le_add hτ hg).trans_eq (by ring))⟩
  rw [project2, ← not_not.1 h₂]
  exact h₁
theorem BoxLaw.conj {J z : ℝ} {L L' : SampleDomain → ℤ} (h : BoxLaw J z L) (h' : BoxLaw J z L') :
    ∃ g : RenamingGroup, prob (fun ω => rename2 g L ω ≠ L' ω) ≤ 2 * J⁻¹ ^ 5 := by
  obtain ⟨I, hI, hI'⟩ := FiniteProbability.exists_common_support h.isLocal h'.isLocal
  obtain ⟨g, -, hg⟩ := exists_renaming_mismatch_le hI hI' (ε := 2 * J⁻¹ ^ 5) fun A => by
    linarith [abs_sub_le_iff.1 ((boxLaw_iff.1 h).2 A), abs_sub_le_iff.1 ((boxLaw_iff.1 h').2 A)]
  exact ⟨g, hg⟩
def halfExpFloor (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
theorem eventually_split_scale_coords (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, ∀ (z : ℝ) (l l' : ℕ), 30 * s.logSizeBound n C₀ ≤ z →
    centeredCoordIndex (z / 2 + s.logSizeBound n C₀) l ≠ centeredCoordIndex (z - Real.log (halfExpFloor z)) l' →
    let X := centeredCoord (z / 2 + s.logSizeBound n C₀) l
    let Y := centeredCoord (z - Real.log (halfExpFloor z)) l'
    let L := fun ω => X ω + halfExpFloor z * Y ω
    BoxLaw s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : RenamingGroup,
      prob (fun ω => rename2 g (pair2 X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : PrimeInDyadicInterval C₀ s.J, ∃ E : SampleDomain → ZMod ((p.1 : ℕ) ^ n), Uniform2 E ∧ Indep E L ∧
      prob (fun ω => E ω ≠ project2 _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [eventually_prime_power_scale_bound n h, eventually_le_J 2, eventually_scale_pos] with s hs hJGe hpos z l l' hz ne X Y L
  set D : ℝ := (s.baseSizeBound n C₀ : ℝ)
  have hMulPow15LeD : ∀ a : ℝ, a ≤ s.J ^ 5 → a * s.J ^ 15 ≤ D := fun a ha =>
    le_trans (by rw [show 20 = 5 + 15 from rfl, pow_add]; gcongr) hs.1
  have hJLePow : s.J ≤ s.J ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have hD : 2 ≤ D := (hJGe.trans (le_self_pow₀ (by linarith) (by norm_num))).trans hs.1
  have hD0 : 0 < D := by linarith
  have hExpEq : Real.exp (s.logSizeBound n C₀) = D := Real.exp_log hD0
  have hΔ : 0 ≤ s.logSizeBound n C₀ := Real.log_nonneg (by linarith)
  have hx : D ^ 2 ≤ Real.exp (z / 2) := by
    rw [← hExpEq, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hQ : 0 < halfExpFloor z := Nat.floor_pos.2 (Real.one_le_exp (by linarith))
  have hExpSq : Real.exp z = Real.exp (z / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨⟨hA, hB, hM₁, hM₂⟩, hk, e₁, e₂, e₃, e₄⟩ := FiniteProbability.floor_scale_parameter_bounds hD hx (A := ⌊Real.exp (z / 2 + s.logSizeBound n C₀)⌋₊)
    (B := ⌊Real.exp (z - Real.log (halfExpFloor z))⌋₊) (Q := halfExpFloor z) (M := ⌊Real.exp z⌋₊) (by rw [Real.exp_add, hExpEq]) rfl
    (by rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hQ), hExpSq]) (by rw [hExpSq]) rfl
  have : NeZero (halfExpFloor z) := ⟨hQ.ne'⟩
  have : NeZero ((2 * ⌊Real.exp (z / 2 + s.logSizeBound n C₀)⌋₊ + 1) / halfExpFloor z) := ⟨fun e => by
    rw [e, Nat.cast_zero] at hk
    linarith⟩
  have hXY := uniform_pair_iff.2 ⟨FiniteProbability.nondegenerate_coord (l := l) (by omega), FiniteProbability.nondegenerate_coord (l := l') (by omega),
    FiniteProbability.indep_coord_of_digit_index_ne ne⟩
  have small := (ratio_bound_of_mul_pow_le hJGe zero_le_one (hMulPow15LeD 1 (by linarith)) hD0).2
  have hSixDiv : 6 / D = 6 * (1 / D) := by ring
  have h0 : 0 ≤ 1 / D := by positivity
  refine ⟨boxLaw_iff.2 ⟨FiniteProbability.loc_comp_binary (loc_centeredCoord _ l) (loc_centeredCoord _ l') fun a b => a + halfExpFloor z * b, fun A =>
    (FiniteProbability.centered_sum_prob_sub_average_le rfl hXY hM₁ hM₂ A).trans (by linarith)⟩, fun v hvLe => ?_, fun p => ?_⟩
  · obtain ⟨g, hg⟩ := FiniteProbability.exists_approx_centered_shear_renaming hXY v
    refine ⟨g, hg.trans ?_⟩
    have hv' := (ratio_bound_of_mul_pow_le hJGe (abs_nonneg (v : ℝ)) (hMulPow15LeD _ (by linarith [hpos.2.2])) hD0).2
    calc _ ≤ |(v : ℝ)| * (2 / D) := by rw [mul_div_assoc]; gcongr
      _ = 2 * (|(v : ℝ)| / D) := by ring
      _ ≤ _ := by linarith [(by positivity : 0 ≤ |(v : ℝ)| / D)]
  ·
    have hm : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * 4 * s.J ^ 15 ≤ D := by
      refine le_trans ?_ (hs.2 p)
      rw [mul_assoc, show 20 = 5 + 15 from rfl, pow_add]
      gcongr
      exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hJGe 5)
    obtain ⟨hm₁, hm₂⟩ := ratio_bound_of_mul_pow_le hJGe (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (le_trans (by linarith) hk) (by linarith)
    obtain ⟨E, hE, hi, hτ⟩ := FiniteProbability.exists_indep_centered_residue rfl (Nat.cast_le.1 hm₁) hXY
    have hJNonneg : 0 ≤ s.J⁻¹ ^ 5 := by positivity
    exact ⟨E, hE, hi, hτ.trans (by linarith)⟩

end AuxiliaryTheory.PrimeCoordinates
