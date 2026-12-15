/- Reading edition
Shows the zero signed monomial table yields decreasing profiles and establishes a graded
flag cone property for primes at least seven with nondegenerate coordinates.
-/

module
public import P.Zeta.W.WeightedPushedFamilyValuation
public import P.Zeta.S.ShellPointTriangularInvariance
public import P.ZeroEstimates.T.TwoProfileShearsAndAveraging
public import P.ZeroEstimates.D.DecreasingProfileClosureAndSizeBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.ShearedNodeEstimates.BoxNormLower

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

variable {w : ZeroEstimates.Setup2}

theorem zero_table_decreasing {r n : ℕ} : IsDecreasingTable n (0 : ProfileFamily r) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem graded_flag_cone_bound {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ))
    (n : ℕ) (a : Φ → ProfileFamily r) (ha : ∀ φ, IsDecreasingTable n (a φ)) (E : SampleDomain → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n))
    (hE : Uniform2 E) (v : IntegralProjectivePoint) :
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    norm2 ((w.core P).shiftIncrement (GradedFlag.nodeFrameSum (w := w) P n a E v)) ^ 2 = ∑ φ, tableGram (P : ℕ) n (a φ) (a φ) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  set S := w.sys P h7
  set Z : Φ → SampleDomain → Fin (r + 1) → ZMod ((P : ℕ) ^ n) := fun φ o l => E o (φ, l) with hZDef
  have hNondegSwap : Uniform2 fun o φ => Z φ o := by
    have := Locality.nondegenerate_comp_equiv hE (Equiv.curry Φ (Fin (r + 1)) (ZMod ((P : ℕ) ^ n)))
    exact this
  obtain ⟨hLocFamily, hIndepFamily⟩ := nondegenerate_family_iff.1 hNondegSwap
  let K : Φ → Set (w.core P).W'.M.F := fun φ => {y | ∃ b : ProfileFamily r, IsDecreasingTable n b ∧ y = nodeShellPoint S n b (Z φ) v}
  have h0 : ∀ φ, nodeShellPoint S n (0 : ProfileFamily r) (Z φ) v = 0 := by
    intro φ
    have h := windowTerm_smul S (zero_table_decreasing (r := r) (n := n)) (0 : ℝ≥0) (hLocFamily φ) v
    have h' : ((0 : ℝ≥0) • (0 : ProfileFamily r)) = 0 := by ext; simp
    rw [h'] at h
    rw [h]
    simp
  have hK : ∀ φ, IsBoxCone (K φ) := by
    intro φ
    refine ⟨⟨0, zero_table_decreasing, (h0 φ).symm⟩, ?_, ?_⟩
    · rintro c y ⟨b, hb, rfl⟩
      exact ⟨c • b, fun i => ZeroEstimates.NumberFieldResults.isDecreasingProfile_smul5 (hb i) c, (windowTerm_smul S hb c (hLocFamily φ) v).symm⟩
    · rintro y ⟨b, hb, rfl⟩ z ⟨b', hb', rfl⟩
      exact ⟨b + b', fun i => ZeroEstimates.Admissible7.isDecreasingProfile_add (hb i) (hb' i), (nodeShellPoint_add S hb hb' (hLocFamily φ) v).symm⟩
  have hN : ∀ φ, ∀ y ∈ K φ, InFixedPolar y ∧ Invariant2 (Z φ) y := by
    rintro φ y ⟨b, hb, rfl⟩
    exact ⟨nodeShellPoint_inFixedPolar S hb (hLocFamily φ) v, nodeShellPoint_fixedByStabilizer S hb (hLocFamily φ) v⟩
  have hind : Indep (fun o φ => Z φ o) fun _ => () := FiniteProbability.indep_const_unit (Loc.stack hIndepFamily.1)
  have hZeroFixed : Invariant2 (fun _ : SampleDomain => ()) (0 : (w.core P).W'.M.F) := fun g _ => action_zero g
  obtain ⟨-, hd, -, -⟩ := indep_sum_with_extra_factor (W := (w.core P).W') hIndepFamily hind hK hN
    (x := fun φ => nodeShellPoint S n (a φ) (Z φ) v) (x' := fun _ => 0)
    (fun φ => ⟨a φ, ha φ, rfl⟩) (fun φ => (hK φ).zero) hZeroFixed hZeroFixed
  have hSumZero : (coneSum Finset.univ fun _ : Φ => (0 : (w.core P).W'.M.F)) = 0 := by
    unfold coneSum
    generalize (Finset.univ : Finset Φ).toList = l
    induction l with
    | nil => rfl
    | cons x l ih => simp only [List.map_cons, List.foldr_cons, ih, box_zero]
  simp only [box_zero, hSumZero, dist_self] at hd
  have hT : GradedFlag.nodeFrameSum (w := w) P n a E v = coneSum Finset.univ fun φ => nodeShellPoint S n (a φ) (Z φ) v := by
    unfold GradedFlag.nodeFrameSum
    simp only [h7, ↓reduceDIte]
    rfl
  rw [← inner_self, ((w.core P).gram_norm_pushforward _ _).1, inner_self, hT]
  change dist _ 0 ^ 2 = _
  rw [hd]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  refine Finset.sum_congr rfl fun φ _ => ?_
  change norm2 _ ^ 2 = _
  rw [← inner_self]
  exact gram_nodeShellPoint_same S (ha φ) (ha φ) (hLocFamily φ) v

end ZetaTheory.SieveParams.ShearedNodeEstimates.BoxNormLower
