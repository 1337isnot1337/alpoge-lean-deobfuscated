/- Reading edition
Lifts residue variables to integers, defines shifted and reduced versions, and introduces
two-coordinate box data whose renaming group translates one coordinate by multiples of the
other while fixing it.
-/

module

public import P.PrimeCoordinates.S.ScaleFilterAndGoodPrimeBounds
public import P.Analytic.S.SevenModuleAggregateImport
import P.PrimeCoordinates.M.ModularDigitCouplingsAndShears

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
def SizeParams (s : Sc) (n C₀ : ℕ) (V : SampleDomain → ℤ) : Prop := Loc V ∧ ∀ p : PowerOfTwoConstraints C₀ s.J,
  ∃ E : SampleDomain → ZMod ((p.1 : ℕ) ^ n), Uniform2 E ∧ prob (fun ω => E ω ≠ project2 _ V ω) ≤ 2 * s.J⁻¹ ^ 5
open Classical in
def BoxLaw (J z : ℝ) (L : SampleDomain → ℤ) : Prop :=
  ∃ I, ConfigPartition.DependsOnlyOn (Setoid.ker L) I ∧ ∀ A : Set ℤ, |finiteProb I (fun ω => L ω ∈ A) -
    (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) /
      (2 * ⌊Real.exp z⌋ + 1)| ≤ J⁻¹ ^ 5
def centeredCoord (z : ℝ) (l : ℕ) : SampleDomain → ℤ :=
  fun ω => lift2 (coord2 (2 * ⌊Real.exp z⌋₊ + 1) l) ω - ⌊Real.exp z⌋₊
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
theorem exists_uniform_multiplier_of_lifts [NeZero q] [NeZero q'] (h : 2 ≤ q) (h' : 2 ≤ q') : Uniform2 (pair2 B.X B.Y) := by
  exact nondegenerate_pair_iff.2 ⟨FiniteProbability.nondegenerate_coord h _, FiniteProbability.nondegenerate_coord h' _, FiniteProbability.indep_coord_of_digit_index_ne B.ne⟩
theorem pair_index_mutual_dependence (h : 2 ≤ q) (h' : 2 ≤ q') :
    determinedBy (pair2 B.X B.Y) (restrictTo B.I) ∧ determinedBy (restrictTo B.I) (pair2 B.X B.Y) := by
  haveI : NeZero q := ⟨by omega⟩
  haveI : NeZero q' := ⟨by omega⟩
  refine ⟨fun ω ω' e => ?_, fun ω ω' e => funext fun ⟨n, hn⟩ => ?_⟩
  · exact Prod.ext
      (congrArg (fun x => (Fin.val x : ZMod q)) (congrFun e ⟨_, Finset.mem_insert_self _ _⟩))
      (congrArg (fun x => (Fin.val x : ZMod q'))
        (congrFun e ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))
  · rcases Finset.mem_insert.1 hn with rfl | hn
    · exact (FiniteProbability.initialNodeLabel h B.firstIndex).injective (congrArg Prod.fst e)
    · obtain rfl := Finset.mem_singleton.1 hn
      exact (FiniteProbability.initialNodeLabel h' B.secondIndex).injective (congrArg Prod.snd e)
end Box
set_option linter.unusedVariables false in
theorem exists_box_of_distinct_indices {q q' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') {firstIndex secondIndex : ℕ} (ne : digitIndex q firstIndex ≠ digitIndex q' secondIndex) :
    ∃ B : Box q q', B.firstIndex = firstIndex ∧ B.secondIndex = secondIndex := by
  haveI : NeZero q := ⟨by omega⟩
  exact ⟨⟨firstIndex, secondIndex, ne, fun v => FiniteProbability.shearRenaming h ne v,
    fun v v' => by rw [Nat.cast_add, FiniteProbability.shear_renaming_add], fun v => FiniteProbability.renaming_shear_perm h ne v,
    fun v => FiniteProbability.rename_shear_target h ne v, fun v => FiniteProbability.rename_shear_source h ne v⟩, rfl, rfl⟩
theorem exists_coord_index_outside (q : ℕ) (I : Finset CoordSlot) : ∃ l, digitIndex q l ∉ I := by
  exact (Infinite.exists_notMem_finset (I.image Prod.snd)).imp fun l hl h =>
    hl (Finset.mem_image_of_mem Prod.snd h)
theorem coord_dependsOn_singleton (q l : ℕ) :
    DependsOn (coord2 q l) (({digitIndex q l} : Finset CoordSlot) : Set CoordSlot) := by
  exact FiniteProbability.coord_dependsOn_singleton q l
theorem exists_rename_coord_outside (q l : ℕ) (I : Finset CoordSlot) :
    ∃ (g : RenamingGroup) (l' : ℕ), digitIndex q l' ∉ I ∧ rename2 g (coord2 q l) = coord2 q l' := by
  obtain ⟨g, I', hd, τ, hg, -, hI, -⟩ := exists_involutive_swap_disjoint {digitIndex q l} I
  have hm : permuteIndex τ (digitIndex q l) ∈ I' := hI ▸ Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)
  refine ⟨g, τ (q - 2) l, fun h => Finset.disjoint_left.1 hd hm (Finset.mem_union_right _ h),
    funext fun ω => ?_⟩
  show ((g.1.symm ω (digitIndex q l) : ℕ) : ZMod q) = _
  rw [hg]
  rfl
theorem exists_independent_fresh_realization [Fintype Γ] {Z : SampleDomain → Δ} {V E₀ : SampleDomain → Γ} (hV : Loc V) (h₀ : Uniform2 E₀)
    (hi : Indep E₀ Z)
    (I : Finset CoordSlot) : ∃ (E : SampleDomain → Γ) (U : Finset CoordSlot), Disjoint I U ∧ Uniform2 E ∧ Indep E Z ∧
      prob (fun ω => E ω ≠ V ω) ≤ prob (fun ω => E₀ ω ≠ V ω) ∧ determinedBy E (pair2 (pair2 Z V) (restrictTo U)) := by
  exact FiniteProbability.exists_independent_fresh_realization hV h₀ hi I
theorem PrimePowerApproximation.rename2 {s : Sc} {m : ℕ} [NeZero m] {E : SampleDomain → ZMod m} {V : SampleDomain → ℤ} (h : PrimePowerApproximation s E V)
    (hV : Loc V) (g : RenamingGroup) :
    PrimePowerApproximation s (rename2 g E) (rename2 g V) := by
  exact ⟨h.1.rename2 g, (prob_rename g (A := fun ω => E ω ≠ project2 m V ω)
    (FiniteProbability.loc_comp_binary h.1.1 (hV.comp _) Ne)).trans_le h.2⟩
theorem shift_wraparound_prob_le {q : ℕ} [NeZero q] {X : SampleDomain → ZMod q} {V : SampleDomain → ℤ} (hX : Uniform2 X) (hi : Indep X V)
    {m : ℝ}
    (hm : ∀ ω, |(V ω : ℝ)| ≤ m) : prob (fun ω => lift2 (shift2 X V) ω ≠ lift2 X ω + V ω) ≤ m / q := by
  exact FiniteProbability.shift_wraparound_prob_le hX hi hm
theorem exists_splitting_of_ker_le_range {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : SampleDomain → ZMod q} {Z : SampleDomain → Δ}
    (hX : Uniform2 X) (hi : Indep X Z) : ∃ (E : SampleDomain → ZMod m) (Q : SampleDomain → Fin (q / m)), Uniform2 (pair2 E Q) ∧
      Indep (pair2 E Q) Z ∧
      prob (fun ω => lift2 X ω ≠ lift2 E ω + m * (Q ω : ℕ)) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, hi', hτ⟩ := FiniteProbability.exists_pow_two_decay_bound (m := m) rfl hX hi
  let e := (Equiv.refl (ZMod m)).prodCongr (FiniteProbability.finEquivZMod (q / m)).symm
  exact ⟨E, fun ω => (FiniteProbability.finEquivZMod _).symm (K ω), hE.comp (uniform_fibers_equiv e),
    FiniteProbability.indep_of_determined_left hi' fun _ _ h => congrArg e h, hτ⟩
private theorem eventually_prime_power_scale_bound (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, s.J ^ 20 ≤ s.base_proof n C₀ ∧
    ∀ p : PowerOfTwoConstraints C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.base_proof n C₀ := by
  filter_upwards [eventually_size_and_log_bounds n h, eventually_le_J 1] with s hs hIndexJ
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by nlinarith [one_le_pow₀ (n := C₀) hIndexJ]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2,
    fun p => le_trans ?_ hs.2.2⟩
  gcongr
  push_cast
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
private theorem ratio_bound_of_mul_pow_le {J a q : ℝ} (hIndexJ : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q)
    (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have hJ5LeJ15 : 64 * J ^ 5 ≤ J ^ 15 := by
    nlinarith [pow_le_pow_left₀ (by norm_num) hIndexJ 10, pow_pos (by linarith : (0 : ℝ) < J) 5]
  refine ⟨by nlinarith [one_le_pow₀ (n := 15) (by linarith : (1 : ℝ) ≤ J)], ?_⟩
  rw [inv_pow, ← one_div, mul_div_assoc',
    div_le_div_iff₀ hq (pow_pos (show (0 : ℝ) < J by linarith) 5)]
  linarith [mul_le_mul_of_nonneg_left hJ5LeJ15 ha]
private theorem eventually_shifted_lift_approx (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, ∀ (q : ℕ) [NeZero q]
    (X : SampleDomain → ZMod q)
    (c : ℤ), s.base_proof n C₀ ≤ q → Uniform2 X → ∀ p : PowerOfTwoConstraints C₀ s.J, ∃ E : SampleDomain → ZMod ((p.1 : ℕ) ^ n), Uniform2 E ∧
      prob (fun ω => E ω ≠ project2 _ (fun ω => lift2 X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [eventually_prime_power_scale_bound n h, eventually_le_J 2] with s hb hIndexJ q _ X c hq hX p
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have m0 := Nat.cast_nonneg (α := ℝ) ((p.1 : ℕ) ^ n)
  have hm := ratio_bound_of_mul_pow_le hIndexJ m0 (q := q) ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith) (by norm_num)) m0).trans
      ((hb.2 p).trans (by exact_mod_cast hq))) hq'
  obtain ⟨E, hE, -, hτ⟩ := FiniteProbability.exists_subquotient_orderHom (m := (p.1 : ℕ) ^ n) (by exact_mod_cast hm.1) hX
    (FiniteProbability.indep_const_unit hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (uniform_fibers_equiv (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (FiniteProbability.prob_congr fun ω => ?_).trans_le (hτ.trans ?_)⟩
  · simp only [project2, lift2, Int.cast_sub, Int.cast_natCast, ne_eq, sub_left_inj]
  · linarith [div_nonneg m0 hq'.le]
theorem eventually_integerLift_sizeParams (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, ∀ (q : ℕ) [NeZero q]
    (X : SampleDomain → ZMod q),
    s.base_proof n C₀ ≤ q → Uniform2 X → SizeParams s n C₀ (lift2 X) := by
  filter_upwards [eventually_shifted_lift_approx n h, eventually_le_J 0] with s hs hIndexJ q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (by linarith [pow_nonneg (inv_nonneg.2 hIndexJ) 5])⟩
theorem SizeParams.hat : ∀ᶠ s : Sc in scaleFilter, ∀ {n C₀ : ℕ} {V : SampleDomain → ℤ}, SizeParams s n C₀ V → ∀ p : PowerOfTwoConstraints C₀ s.J,
    ∃ E : SampleDomain → ZMod ((p.1 : ℕ) ^ n), PrimePowerApproximation s E V := by
  filter_upwards [eventually_le_J 2] with s hIndexJ n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  exact ⟨E, hE, hτ.trans (by
    nlinarith [inv_anti₀ two_pos hIndexJ, pow_nonneg (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ s.J)) 4])⟩
theorem eventually_entropy_error_le (c : ℕ) : ∀ᶠ s : Sc in scaleFilter, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.invLambdaPow c := by
  filter_upwards [eventually_scale_pos, eventually_mul_lambda_pow_le_J 3 (c * (2 * 2))] with s ⟨h2, h3, h4⟩ hIndexJ τ N h0 hτ hN
  have hJPos : 0 < s.J := by linarith
  have hLamPowPos := pow_pos (by linarith : 0 < s.lam) c
  have i0 := inv_nonneg.2 hJPos.le
  have hJInvLe : s.J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hτ1 : τ ≤ s.J⁻¹ ^ 2 := hτ.trans (pow_le_pow_of_le_one i0 hJInvLe (by norm_num))
  have := FiniteProbability.bin_entropy_le_two_mul_sqrt h0 (hτ1.trans (pow_le_one₀ i0 hJInvLe))
  have := Real.sqrt_le_iff.2 ⟨i0, hτ1⟩
  have := mul_le_mul_of_nonneg_right hτ1 hJPos.le
  have : s.J⁻¹ ^ 2 * s.J = s.J⁻¹ := by rw [pow_two, mul_assoc, inv_mul_cancel₀ hJPos.ne', mul_one]
  have : 3 * s.J⁻¹ ≤ (s.invLambdaPow c ^ 2) ^ 2 := by
    rw [Sc.invLambdaPow, ← pow_mul, ← pow_mul, inv_pow, ← div_eq_mul_inv, div_le_iff₀ hJPos, inv_mul_eq_div,
      le_div_iff₀ (pow_pos (by linarith) _)]
    exact hIndexJ
  calc _ ≤ s.lam ^ c * s.invLambdaPow c ^ 2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2
        ⟨by positivity, by linarith [mul_le_mul_of_nonneg_left hN h0]⟩) hLamPowPos.le
    _ = s.invLambdaPow c := by rw [Sc.invLambdaPow, inv_pow, pow_two, ← mul_assoc, mul_inv_cancel₀ hLamPowPos.ne', one_mul]
theorem BoxLaw.compare_of_coordinate_dependence {J z : ℝ} {L : SampleDomain → ℤ} (h : BoxLaw J z L) : Loc L := by
  exact h.imp fun _ h => dependsOn_iff_kerOn.2 h.1
open Classical in
private theorem boxLaw_iff {J z : ℝ} {L : SampleDomain → ℤ} : BoxLaw J z L ↔ Loc L ∧
    ∀ A : Set ℤ, |prob (fun ω => L ω ∈ A) -
      𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤
        J⁻¹ ^ 5 := by
  have e : ∀ A : Set ℤ, (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) /
      (2 * ⌊Real.exp z⌋ + 1) = 𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊,
        if a ∈ A then (1 : ℝ) else 0 := fun A => by
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, Int.card_Icc,
      ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    congr 1
    norm_cast
    omega
  constructor
  · rintro ⟨I, hI, h⟩
    refine ⟨⟨I, dependsOn_iff_kerOn.2 hI⟩, fun A => ?_⟩
    rw [← e, prob_eq_local fun _ _ e' => congrArg (· ∈ A) (dependsOn_iff_kerOn.2 hI e')]
    exact h A
  · rintro ⟨⟨I, hI⟩, h⟩
    refine ⟨I, dependsOn_iff_kerOn.1 hI, fun A => ?_⟩
    rw [e, ← prob_eq_local fun _ _ e' => congrArg (· ∈ A) (hI e')]
    exact h A
private theorem centered_modulus_ge_two {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp hz)
  omega
open Classical in
private theorem centeredCoord_prob_eq_average {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : prob (fun ω => centeredCoord z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := FiniteProbability.nondegenerate_coord (centered_modulus_ge_two hz) l
  simp only [centeredCoord, lift2, sub_eq_add_neg]
  rw [FiniteProbability.prob_val_eq_card_div hX (FiniteProbability.indep_const_unit hX.1) (-⌊Real.exp z⌋₊) fun _ a => a ∈ A]
  refine Finset.expect_congr ?_ fun a _ => by by_cases ha : a ∈ A <;> simp [prob, ha]
  ext a
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  push_cast
  omega
private theorem loc_uniform (z : ℝ) (l : ℕ) : Loc (centeredCoord z l) := by
  exact Loc.comp ⟨_, FiniteProbability.coord_dependsOn_singleton _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) =>
    (x.val : ℤ) - ⌊Real.exp z⌋₊
theorem centeredCoord_nearly_uniform {J z : ℝ} (hIndexJ : 0 ≤ J) (hz : 0 ≤ z) (l : ℕ) : BoxLaw J z (centeredCoord z l) := by
  exact boxLaw_iff.2 ⟨loc_uniform z l, fun A => by
    rw [centeredCoord_prob_eq_average hz, sub_self, abs_zero]; exact pow_nonneg (inv_nonneg.2 hIndexJ) 5⟩
set_option linter.unusedVariables false in
theorem abs_centeredCoord_le_exp {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (ω : SampleDomain) : |(centeredCoord z l ω : ℝ)| ≤ Real.exp z := by
  have h₁ : ((coord2 (2 * ⌊Real.exp z⌋₊ + 1) l ω).val : ℝ) ≤ 2 * ⌊Real.exp z⌋₊ := by
    exact_mod_cast Nat.lt_succ_iff.1 (ZMod.val_lt _)
  have h₂ := Nat.floor_le (Real.exp_pos z).le
  simp only [centeredCoord, lift2, Int.cast_sub, Int.cast_natCast, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (coord2 (2 * ⌊Real.exp z⌋₊ + 1) l ω).val]
theorem centeredCoord_dependsOn_singleton (z : ℝ) (l : ℕ) :
    DependsOn (centeredCoord z l) (({centeredCoordIndex z l} : Finset CoordSlot) : Set CoordSlot) := by
  exact fun _ _ e => congrArg (fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val : ℤ) - ⌊Real.exp z⌋₊)
    (FiniteProbability.coord_dependsOn_singleton _ l e)
theorem BoxLaw.eventually_sizeParams_of_large_radius (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, ∀ (z : ℝ) (L : SampleDomain → ℤ),
    s.logSizeBound n C₀ ≤ z → BoxLaw s.J z L → SizeParams s n C₀ L := by
  filter_upwards [eventually_shifted_lift_approx n h] with s hs z L hz hL
  obtain ⟨hl, hL⟩ := boxLaw_iff.1 hL
  have z0 := (Real.log_natCast_nonneg _).trans hz
  have hq : s.base_proof n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have := Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  refine ⟨hl, fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs _ (coord2 _ 0) ⌊Real.exp z⌋₊ hq (FiniteProbability.nondegenerate_coord (centered_modulus_ge_two z0) 0) p
  exact (FiniteProbability.exists_fresh_conditional_samples (FiniteProbability.loc_const ()) (V := project2 ((p.1 : ℕ) ^ n) L)
    (hl.comp _) (τ := 2 * s.J⁻¹ ^ 5) fun A => by
      have a := hL {a | ((), (a : ZMod _)) ∈ A}
      have b := FiniteProbability.abs_prob_sub_le_prob_ne E (project2 _ (centeredCoord z 0)) fun c => ((), c) ∈ A
      rw [← centeredCoord_prob_eq_average z0 0] at a
      rw [FiniteProbability.prob_eq_average_of_indep_uniform hE (FiniteProbability.indep_const_unit hE.1) fun _ c => ((), c) ∈ A] at b
      simp only [project2, centeredCoord, Set.mem_setOf_eq] at a b hτ ⊢
      linarith [(abs_le.1 a).2, (abs_le.1 b).1]).imp fun _ h => ⟨h.1, h.2.2⟩
theorem BoxLaw.conj {J z : ℝ} {L L' : SampleDomain → ℤ} (h : BoxLaw J z L) (h' : BoxLaw J z L') :
    ∃ g : RenamingGroup, prob (fun ω => rename2 g L ω ≠ L' ω) ≤ 2 * J⁻¹ ^ 5 := by
  obtain ⟨hL, h₁⟩ := boxLaw_iff.1 h
  obtain ⟨hL', h₂⟩ := boxLaw_iff.1 h'
  exact (FiniteProbability.exists_renaming_of_joint_prob_bound (FiniteProbability.loc_const ()) hL' hL (τ := 2 * J⁻¹ ^ 5) fun A => by
    have a := h₁ {a | ((), a) ∈ A}
    have b := h₂ {a | ((), a) ∈ A}
    simp only [Set.mem_setOf_eq] at a b ⊢
    linarith [(abs_le.1 a).1, (abs_le.1 b).2]).imp fun _ h => h.2
def halfExpFloor (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
theorem eventually_split_scale_coords (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, ∀ (z : ℝ) (l l' : ℕ),
    30 * s.logSizeBound n C₀ ≤ z →
    centeredCoordIndex (z / 2 + s.logSizeBound n C₀) l ≠ centeredCoordIndex (z - Real.log (halfExpFloor z)) l' →
    let X := centeredCoord (z / 2 + s.logSizeBound n C₀) l
    let Y := centeredCoord (z - Real.log (halfExpFloor z)) l'
    let L := fun ω => X ω + halfExpFloor z * Y ω
    BoxLaw s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : RenamingGroup,
      prob (fun ω => rename2 g (pair2 X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : PowerOfTwoConstraints C₀ s.J, ∃ E : SampleDomain → ZMod ((p.1 : ℕ) ^ n), Uniform2 E ∧ Indep E L ∧
      prob (fun ω => E ω ≠ project2 _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [eventually_prime_power_scale_bound n h, eventually_size_and_log_bounds n h, eventually_scale_pos] with s hb hD ⟨t2, hTLeL, hLamPowLeJ2⟩ z l l' hz hNonzero
  intro X Y L
  have hTwoLeJ : (2 : ℝ) ≤ s.J := by linarith
  have hTwoLeJPow : (2 : ℝ) ≤ s.J ^ 20 := hTwoLeJ.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hJPowLe : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hBasePos : (0 : ℝ) < s.base_proof n C₀ := by linarith [hb.1]
  have hExpLogBase : Real.exp (s.logSizeBound n C₀) = s.base_proof n C₀ := Real.exp_log hBasePos
  have hx2 : Real.exp (z / 2) ^ 2 = Real.exp z := by rw [← Real.exp_nat_mul]; ring_nf
  have hBaseSqLeExpHalf : (s.base_proof n C₀ : ℝ) ^ 2 ≤ Real.exp (z / 2) := by
    rw [← hExpLogBase, ← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith [hD.1])
  have : NeZero (halfExpFloor z) := ⟨(Nat.floor_pos.2 (by nlinarith)).ne'⟩
  obtain ⟨k, hk⟩ : ∃ k, (2 * ⌊Real.exp (z / 2 + s.logSizeBound n C₀)⌋₊ + 1) / halfExpFloor z = k := ⟨_, rfl⟩
  obtain ⟨⟨A1, scaleFactor, h₁, h₂⟩, hScaleBound, f1, f2, hScaleLower, hScaleUpper⟩ := FiniteProbability.floor_scale_parameter_bounds (D := s.base_proof n C₀) (Q := halfExpFloor z)
    (B := ⌊Real.exp (z - Real.log (halfExpFloor z))⌋₊) (M := ⌊Real.exp z⌋₊) (by linarith [hb.1]) hBaseSqLeExpHalf
    (by rw [Real.exp_add, hExpLogBase]) rfl
    (by rw [Real.exp_sub, Real.exp_log (Nat.cast_pos.2 (NeZero.pos _)), hx2]) (by rw [hx2]) hk
  have : NeZero k := ⟨Nat.one_le_iff_ne_zero.1 ((Nat.one_le_cast (α := ℝ)).1 (by linarith [hb.1]))⟩
  have hu := nondegenerate_pair_iff.2
    ⟨FiniteProbability.nondegenerate_coord (by omega) l, FiniteProbability.nondegenerate_coord (by omega) l', FiniteProbability.indep_coord_of_digit_index_ne hNonzero⟩
  have s1 := (ratio_bound_of_mul_pow_le hTwoLeJ zero_le_one (q := s.base_proof n C₀) (by linarith [hb.1]) hBasePos).2
  have d0 : 0 ≤ 1 / (s.base_proof n C₀ : ℝ) := one_div_nonneg.2 hBasePos.le
  simp only [div_eq_mul_inv] at f1 f2 hScaleLower hScaleUpper s1 d0
  refine ⟨boxLaw_iff.2 ⟨FiniteProbability.loc_comp_binary (loc_uniform _ l) (loc_uniform _ l') fun a b => a + halfExpFloor z * b,
    fun S => (FiniteProbability.centered_sum_prob_sub_average_le hk hu h₁ h₂ S).trans ?_⟩, fun v hV2 => ?_, fun p => ?_⟩
  · simp only [div_eq_mul_inv]
    linarith
  · obtain ⟨g, hg⟩ := FiniteProbability.exists_approx_centered_shear_renaming hu v
    have s2 := (ratio_bound_of_mul_pow_le hTwoLeJ (by linarith : (0 : ℝ) ≤ s.J) (q := s.base_proof n C₀)
      (by nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ s.J) (by norm_num : 16 ≤ 20),
                hb.1]) hBasePos).2
    have := mul_le_mul (hV2.trans hLamPowLeJ2) hScaleUpper (by positivity) (by linarith)
    refine ⟨g, hg.trans ?_⟩
    simp only [div_eq_mul_inv, mul_assoc] at this s2 ⊢
    linarith
  · have m0 := Nat.cast_nonneg (α := ℝ) ((p.1 : ℕ) ^ n)
    have hBaseEstimate := (ratio_bound_of_mul_pow_le hTwoLeJ m0 (q := s.base_proof n C₀)
      (by nlinarith [hb.2 p, mul_le_mul_of_nonneg_left hJPowLe m0]) hBasePos).2
    obtain ⟨E, hE, hi, hτ⟩ := FiniteProbability.exists_indep_centered_residue hk
      ((Nat.cast_le (α := ℝ)).1 (by nlinarith [hb.2 p, mul_le_mul_of_nonneg_left hTwoLeJPow m0])) hu
    refine ⟨E, hE, hi, hτ.trans ?_⟩
    have := div_le_div_of_nonneg_left m0 (by linarith) hScaleBound
    rw [div_div_eq_mul_div] at this
    simp only [div_eq_mul_inv] at this hBaseEstimate ⊢
    linarith
end AuxiliaryTheory.PrimeCoordinates
