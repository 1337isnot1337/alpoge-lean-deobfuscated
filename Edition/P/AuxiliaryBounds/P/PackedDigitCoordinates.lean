/- Reading edition
Bounds packed digit values and coordinate lifts, realizes them by nondegenerate random
variables, and finds independent reductions that agree with them except on small
probability.
-/

module
public import P.AuxiliaryBounds.C.ClippedRampsAndIntegerDigitPair
import P.PrimeCoordinates.M.ModularDigitCouplingsAndShears
import P.PrimeCoordinates.I.IntegerLiftsAndBoxPairsOfDigits

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

private theorem coord_lift_bounds {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (o : SampleDomain) : 0 ≤ lift2 (coord2 q l) o ∧ lift2 (coord2 q l) o < q := by
  have : NeZero q := ⟨by omega⟩
  refine ⟨by simp only [lift2]; positivity, ?_⟩
  simp only [lift2]
  exact_mod_cast ZMod.val_lt _

private theorem packedDigitValue_bounds {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') (o : SampleDomain) :
    0 ≤ packedDigitValue H N' o ∧ packedDigitValue H N' o < H * N' := by
  obtain ⟨h1, h2⟩ := coord_lift_bounds hH 0 o
  obtain ⟨h3, h4⟩ := coord_lift_bounds hN 1 o
  simp only [packedDigitValue]
  constructor <;> nlinarith

theorem exists_nondegenerate_packed {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') [NeZero (H * N')] :
    ∃ X : SampleDomain → ZMod (H * N'), Uniform2 X ∧ lift2 X = packedDigitValue H N' := by
  have : NeZero H := ⟨by omega⟩
  have : NeZero N' := ⟨by omega⟩
  have hU : Uniform2 (pair2 (coord2 H 0) (coord2 N' 1)) :=
    nondegenerate_pair_iff.2 ⟨FiniteProbability.nondegenerate_coord hH 0, FiniteProbability.nondegenerate_coord hN 1, FiniteProbability.indep_coord_of_digit_index_ne (by intro h; have h2 := congrArg Prod.snd h; simp [digitIndex] at h2)⟩
  have hf : determinedBy (packedDigitValue H N') (pair2 (coord2 H 0) (coord2 N' 1)) := by
    intro o o' h
    simp only [Prod.mk.injEq] at h
    simp only [packedDigitValue, lift2, h.1, h.2]
  have hValCast : ∀ o, ((packedDigitValue H N' o : ZMod (H * N')).val : ℤ) = packedDigitValue H N' o := by
    intro o
    obtain ⟨h1, h2⟩ := packedDigitValue_bounds hH hN o
    rw [ZMod.val_intCast]
    exact Int.emod_eq_of_lt h1 (by exact_mod_cast h2)
  refine ⟨fun o => (packedDigitValue H N' o : ZMod (H * N')), ⟨(hU.1.of_determined hf).comp _, fun c => ?_⟩, ?_⟩
  · have e1 : prob (fun o => (packedDigitValue H N' o : ZMod (H * N')) = c) =
        prob (fun o => ((coord2 H 0 o).val : ℤ) + (H : ℤ) * ((coord2 N' 1 o).val : ℤ) + 0 = (c.val : ℤ)) := by
      refine Locality.prob_congr fun o => ?_
      constructor
      · intro h
        have := hValCast o
        rw [h] at this
        simp only [packedDigitValue, lift2] at this
        omega
      · intro h
        have h' : packedDigitValue H N' o = (c.val : ℤ) := by simp only [packedDigitValue, lift2]; omega
        rw [h']
        simp
    rw [e1, FiniteProbability.prob_digit_pair_eq_interval_average (Z := fun _ => ()) hU (FiniteProbability.indep_const_unit hU.1) 0 (fun _ a => a = (c.val : ℤ))]
    have e2 : ∀ a : ℤ, prob (fun _ : SampleDomain => a = (c.val : ℤ)) = if a = (c.val : ℤ) then 1 else 0 := by
      intro a
      split_ifs with h
      · exact Locality.prob_eq_one fun _ => h
      · exact Locality.prob_eq_zero fun _ => h
    simp only [e2]
    rw [Finset.expect_eq_sum_div_card, Finset.sum_ite_eq']
    have hc : (c.val : ℤ) ∈ Finset.Ico (0 : ℤ) (0 + (H : ℤ) * (N' : ℤ)) := by
      simp only [Finset.mem_Ico, zero_add]
      exact ⟨by positivity, by exact_mod_cast ZMod.val_lt c⟩
    rw [ite_cond_eq_true _ _ (eq_true hc), ZMod.card, Int.card_Ico]
    have ht : ((0 + (H : ℤ) * N') - 0).toNat = H * N' := by
      rw [zero_add, sub_zero, ← Nat.cast_mul, Int.toNat_natCast]
    rw [ht]
  · funext o
    exact hValCast o

theorem exists_rename_digit_shift {H N' : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N') :
    ∃ g : RenamingGroup, rename2 g (packedDigitValue H N') = (fun o => packedDigitValue H N' o + (H : ℤ) * digitDifference N' o) ∧
      rename2 g (digitDifference N') = fun o => -digitDifference N' o := by
  classical
  let τ : ℕ → Equiv.Perm ℕ := fun k => if k = N' - 2 then Equiv.swap 1 2 else 1
  have inv : ∀ n, permuteIndex τ (permuteIndex τ n) = n := by
    rintro ⟨a, b⟩
    by_cases h : a = N' - 2
    · (simp only [permuteIndex, τ, h, ↓reduceIte, Equiv.swap_apply_self]; try rfl)
    · (simp only [permuteIndex, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have fix : ∀ n ∉ ({digitIndex N' 1, digitIndex N' 2} : Finset CoordSlot), permuteIndex τ n = n := by
    rintro ⟨a, b⟩ hn
    by_cases h : a = N' - 2
    · subst h
      have h1 : b ≠ 1 := by rintro rfl; exact hn (Finset.mem_insert_self _ _)
      have h2 : b ≠ 2 := by
        rintro rfl; exact hn (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (simp only [permuteIndex, τ, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne h1 h2]; try rfl)
    · (simp only [permuteIndex, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  let g : RenamingGroup := ⟨permuteSample τ, ⟨_, Locality.renaming_of_involutive_permutation inv fix⟩⟩
  have hc : ∀ (q l : ℕ) (o : SampleDomain), rename2 g (coord2 q l) o = ((o (permuteIndex τ (digitIndex q l)) : ℕ) : ZMod q) := by
    intro q l o
    simp only [rename2, Function.comp, coord2, g]
    rw [Locality.permute_sample_symm_apply]
  have e1 : permuteIndex τ (digitIndex N' 1) = digitIndex N' 2 := by
    (simp only [permuteIndex, digitIndex, τ, ↓reduceIte, Equiv.swap_apply_left]; try rfl)
  have e2 : permuteIndex τ (digitIndex N' 2) = digitIndex N' 1 := by
    (simp only [permuteIndex, digitIndex, τ, ↓reduceIte, Equiv.swap_apply_right]; try rfl)
  have e0 : permuteIndex τ (digitIndex H 0) = digitIndex H 0 := by
    by_cases h : H - 2 = N' - 2
    · (simp only [permuteIndex, digitIndex, τ, h, ↓reduceIte, Equiv.swap_apply_of_ne_of_ne (by norm_num : (0 : ℕ) ≠ 1) (by norm_num : (0 : ℕ) ≠ 2)]; try rfl)
    · (simp only [permuteIndex, digitIndex, τ, h, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; try rfl)
  have h1 : ∀ o, lift2 (coord2 N' 1) (g.1.symm o) = lift2 (coord2 N' 2) o := by
    intro o
    show ((coord2 N' 1 (g.1.symm o)).val : ℤ) = ((coord2 N' 2 o).val : ℤ)
    have := hc N' 1 o
    rw [e1] at this
    rw [show coord2 N' 1 (g.1.symm o) = rename2 g (coord2 N' 1) o from rfl, this]
    rfl
  have h2 : ∀ o, lift2 (coord2 N' 2) (g.1.symm o) = lift2 (coord2 N' 1) o := by
    intro o
    show ((coord2 N' 2 (g.1.symm o)).val : ℤ) = ((coord2 N' 1 o).val : ℤ)
    have := hc N' 2 o
    rw [e2] at this
    rw [show coord2 N' 2 (g.1.symm o) = rename2 g (coord2 N' 2) o from rfl, this]
    rfl
  have h0 : ∀ o, lift2 (coord2 H 0) (g.1.symm o) = lift2 (coord2 H 0) o := by
    intro o
    show ((coord2 H 0 (g.1.symm o)).val : ℤ) = ((coord2 H 0 o).val : ℤ)
    have := hc H 0 o
    rw [e0] at this
    rw [show coord2 H 0 (g.1.symm o) = rename2 g (coord2 H 0) o from rfl, this]
    rfl
  refine ⟨g, ?_, ?_⟩
  · funext o
    simp only [rename2, Function.comp, packedDigitValue, digitDifference]
    rw [h0, h1]
    ring
  · funext o
    simp only [rename2, Function.comp, digitDifference]
    rw [h1, h2]
    ring

theorem exists_independent_reductions_close {H N' m : ℕ} [NeZero m] (hH : 2 ≤ H) (hN : 2 ≤ N') (hm : 1 ≤ m) (hmN : m ≤ N') :
    ∃ E₁ E₂ : SampleDomain → ZMod m, Uniform2 (pair2 E₁ E₂) ∧ Indep E₂ (pair2 (packedDigitValue H N') E₁) ∧
      prob (fun o => E₁ o ≠ project2 m (packedDigitValue H N') o) ≤ 2 * m / N' ∧
      prob (fun o => E₂ o ≠ project2 m (digitDifference N') o) ≤ 2 * m / N' := by
  classical
  have : NeZero H := ⟨by omega⟩
  have : NeZero N' := ⟨by omega⟩
  have : NeZero (H * N') := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have hNPos : (0 : ℝ) < N' := by exact_mod_cast (show 0 < N' by omega)
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hHN : (m : ℝ) / ((H * N' : ℕ) : ℝ) ≤ 2 * m / N' := by
    rw [Nat.cast_mul]
    have hOneLeH : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
    rw [div_le_div_iff₀ (by positivity) hNPos]
    have h1 := mul_le_mul_of_nonneg_left hOneLeH (mul_nonneg hm0 hNPos.le)
    nlinarith
  have hNN : (m : ℝ) / N' ≤ 2 * m / N' := by
    rw [div_le_div_iff_of_pos_right hNPos]
    linarith
  set W : SampleDomain → ZMod H × ZMod N' := pair2 (coord2 H 0) (coord2 N' 1) with hCast2
  let pairToInt : ZMod H × ZMod N' → ℤ := fun w => (w.1.val : ℤ) + (H : ℤ) * (w.2.val : ℤ)
  have hUW : packedDigitValue H N' = fun o => pairToInt (W o) := rfl
  have hW : DependsOn W ((({digitIndex H 0} ∪ {digitIndex N' 1} : Finset CoordSlot)) : Set CoordSlot) :=
    Locality.pair_dependsOn_support (FiniteProbability.coord_dependsOn_singleton H 0) (FiniteProbability.coord_dependsOn_singleton N' 1)
  have hDependsW : DependsOn (packedDigitValue H N') ((({digitIndex H 0} ∪ {digitIndex N' 1} : Finset CoordSlot)) : Set CoordSlot) := by
    rw [hUW]
    exact Locality.dependsOn_of_determined hW (Locality.determined_comp W pairToInt)
  set V : SampleDomain → ZMod m := project2 m (packedDigitValue H N') with hVDef
  have hDependsV : DependsOn V ((({digitIndex H 0} ∪ {digitIndex N' 1} : Finset CoordSlot)) : Set CoordSlot) :=
    Locality.dependsOn_of_determined hDependsW (Locality.determined_comp (packedDigitValue H N') (fun z : ℤ => (z : ZMod m)))
  have locV : Loc V := ⟨_, hDependsV⟩
  obtain ⟨X, hX, hXSpec⟩ := exists_nondegenerate_packed hH hN (H := H) (N' := N')
  have hIndep : Indep X (fun _ => ()) := FiniteProbability.indep_const_unit hX.1
  obtain ⟨E₀, hEZero, hEZeroLoc, hProbLe⟩ := FiniteProbability.exists_subquotient_orderHom (m := m) (le_trans hmN (Nat.le_mul_of_pos_left N' (by omega))) hX hIndep
  have hMismatchProb : prob (fun o => E₀ o ≠ V o) ≤ 2 * m / N' := by
    refine le_trans (le_of_eq (FiniteProbability.prob_congr fun o => ?_)) (le_trans hProbLe hHN)
    have : V o = (((X o).val : ℕ) : ZMod m) := by
      rw [hVDef]
      simp only [project2]
      rw [← hXSpec]
      simp only [lift2, Int.cast_natCast]
    rw [this]
  obtain ⟨E₁, U₁, hU₁, hWithin, -, hEOneApprox, hE1Spec⟩ :=
    FiniteProbability.exists_independent_fresh_realization (Z := fun _ : SampleDomain => ()) locV hEZero hEZeroLoc ({digitIndex N' 2} : Finset CoordSlot)
  have hconst : DependsOn (fun _ : SampleDomain => ()) (((∅ : Finset CoordSlot)) : Set CoordSlot) := fun _ _ _ => rfl
  have hDependsE1 : DependsOn E₁ (((∅ ∪ ({digitIndex H 0} ∪ {digitIndex N' 1}) ∪ U₁ : Finset CoordSlot)) : Set CoordSlot) :=
    Locality.dependsOn_of_determined
      (Locality.pair_dependsOn_support (Locality.pair_dependsOn_support hconst hDependsV) (Locality.restrict_dependsOn U₁))
      hE1Spec
  have hDependsPair : DependsOn (pair2 (pair2 (packedDigitValue H N') E₁) (coord2 N' 1))
      ((((({digitIndex H 0} ∪ {digitIndex N' 1}) ∪ (∅ ∪ ({digitIndex H 0} ∪ {digitIndex N' 1}) ∪ U₁)) ∪ {digitIndex N' 1} : Finset CoordSlot)) : Set CoordSlot) :=
    Locality.pair_dependsOn_support (Locality.pair_dependsOn_support hDependsW hDependsE1) (FiniteProbability.coord_dependsOn_singleton N' 1)
  have hIndexNe : digitIndex N' 2 ≠ digitIndex H 0 := by
    intro h; have := congrArg Prod.snd h; simp [digitIndex] at this
  have h21 : digitIndex N' 2 ≠ digitIndex N' 1 := by
    intro h; have := congrArg Prod.snd h; simp [digitIndex] at this
  have h2U : digitIndex N' 2 ∉ U₁ := Finset.disjoint_left.1 hU₁ (Finset.mem_singleton_self _)
  have hdis : Disjoint ({digitIndex N' 2} : Finset CoordSlot)
      ((({digitIndex H 0} ∪ {digitIndex N' 1}) ∪ (∅ ∪ ({digitIndex H 0} ∪ {digitIndex N' 1}) ∪ U₁)) ∪ {digitIndex N' 1}) := by
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty, false_or, not_or]
    exact ⟨⟨⟨hIndexNe, h21⟩, ⟨hIndexNe, h21⟩, h2U⟩, h21⟩
  have hind : Indep (coord2 N' 2) (pair2 (pair2 (packedDigitValue H N') E₁) (coord2 N' 1)) :=
    indep_of_disjoint_supports (FiniteProbability.coord_dependsOn_singleton N' 2) hDependsPair hdis
  obtain ⟨E', hEPrime, hEachNondeg, hEPrimeProb⟩ := FiniteProbability.exists_subquotient_orderHom (m := m) hmN (FiniteProbability.nondegenerate_coord hN 2) hind
  obtain ⟨shearedE, hShearSpec⟩ := Indep.shearMatrix hEPrime hEachNondeg (fun z => Equiv.subRight (((z.2.val : ℕ)) : ZMod m))
  refine ⟨E₁, _, nondegenerate_pair_iff.2 ⟨hWithin, shearedE, (FiniteProbability.indep_of_determined_right hShearSpec (Locality.fst_factors_through_pair _ _)).symm.mono
    (Locality.snd_factors_through_pair _ _) (Locality.factors_through_self _)⟩,
    FiniteProbability.indep_of_determined_right hShearSpec (Locality.fst_factors_through_pair _ _), le_trans hEOneApprox hMismatchProb, ?_⟩
  refine le_trans (FiniteProbability.prob_mono fun o h => ?_) (le_trans hEPrimeProb hNN)
  intro h'
  apply h
  simp only [Equiv.subRight_apply, project2, digitDifference, lift2, h']
  push_cast
  rfl

end ZeroEstimates
