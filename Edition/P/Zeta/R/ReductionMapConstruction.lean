/- Reading edition
Defines the reduction map by choosing rational approximant families for each Galois
automorphism at the minimal admissible depth, and proves equivariance, polar, stabilizer
and path-approximation properties.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.Zeta.R.RationalApproximantRescaling
public import P.Zeta.P.ParameterBudgetArithmetic
public import P.ZeroEstimates.I.IndependentLiftUpdateGramBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.ReductionMapConstruction
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def RationalApproximantFamilyExists (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₁ cH : ℕ) : Prop :=
  ∀ (w : Setup2 L) (β : L ≃ₐ[ℚ] L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), w.HasWitnessAtScale cH sc g sc.T →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], IsDecreasingProfile sc.n a → g.IsBandConstant a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cH ≤ q → (q : ℝ) ≤ Real.exp sc.T →
      Nonempty (w.RationalApproximantFamily sc.ω β q sc.n a (sc.T ^ cH) (g.β * sc.T ^ cH) (sc.T ^ c₁)⁻¹ (sc.T ^ (4 * c₁ + 4))⁻¹
        (sc.T ^ c₁)⁻¹)

structure ApproximationScaleConditions (w : Setup2 L) (sc : InfiniteDepthScaling) (c cH c'' c' : ℕ) (B : ℝ) : Prop where
  hc : 1 ≤ c
  hundred_le_T : 100 ≤ sc.T
  scale_le_S : w.supportedSet ^ 10 ≤ sc.T
  thin : w.HasVanishingLift sc.ω ⌊sc.lo⌋₊ (sc.T ^ cH)⁻¹
  lowerBound4 : sc.lo = (⌊sc.lo⌋₊ : ℝ)
  tauLe : sc.Y ≤ 2 * sc.lo
  hOneLeB2 : 1 ≤ B
  hBPowLe : B ^ c' ≤ sc.lo
  hBTPowLe : (B * sc.T) ^ c' ≤ sc.ω.Λ
  eEq : sc.e = (sc.T ^ c)⁻¹
  τ_eq : sc.τ = (sc.T ^ c'')⁻¹
  hGEq17 : sc.G = B * sc.T ^ c''
  hCLe14 : 2 * cH + 5 * c + 50 ≤ c''
  hc' : 21 * (c'' + c) ≤ c'

section
variable {w : Setup2 L} {sc : InfiniteDepthScaling} {c cH c'' c' : ℕ} {B : ℝ}

theorem ApproximationScaleConditions.card_le_pow_two_of_fixed_squares (S : ApproximationScaleConditions w sc c cH c'' c' B) :
    (1 : ℝ) ≤ Fintype.card w.D ∧ (Fintype.card w.D : ℝ) ≤ w.supportedSet ∧ w.supportedSet ≤ sc.T := by
  have hOneLeCardD2 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hc1 : 1 ≤ w.supportedSet := hOneLeCardD2.trans hdc
  refine ⟨hOneLeCardD2, hdc, le_trans ?_ S.scale_le_S⟩
  calc w.supportedSet = w.supportedSet ^ 1 := (pow_one _).symm
    _ ≤ w.supportedSet ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)

theorem card_aut_eq_card_D (w : Setup2 L) : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
  rw [w.card_index_eq_finrank2, ← Nat.card_eq_fintype_card]
  exact IsGalois.card_aut_eq_finrank ℚ L

theorem exists_grid_point_of_shiftChain (S : ApproximationScaleConditions w sc c cH c'' c' B) {m : ℕ} {a : GaloisWeightFamily L} (ht : ShiftChainCondition w sc c B m a) :
    ∃ g : ExtendedGridPoint, w.HasWitnessAtScale cH (InfiniteDepthScaling.depth sc m) g (InfiniteDepthScaling.depth sc m).T ∧ g.β ≤ B ∧ g.β * sc.T ≤ B ∧
      GaloisWeightFamily.On2 g m a := by
  obtain ⟨-, -, g, ⟨⟨⟨-, hApplyAux⟩, hW⟩, -⟩, hWeights5, hProfile2⟩ := ht
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith [S.hundred_le_T]
  have hBetaPos := g.betaPos
  have hcHLeDoublePrime : cH ≤ c'' := by have := S.hCLe14; omega
  have hcHLePrime : cH ≤ c' := by have := S.hc'; have := S.hCLe14; omega
  have hBetaLeB2 : g.β ≤ B := le_trans (le_mul_of_one_le_right hBetaPos.le hOneLeT5) hWeights5
  have hBetaMulTNonneg : 0 ≤ g.β * sc.T := by positivity
  have hBetaTPowLeBPow : (g.β * sc.T) ^ cH ≤ B ^ c' :=
    (pow_le_pow_left₀ hBetaMulTNonneg hWeights5 cH).trans (pow_le_pow_right₀ S.hOneLeB2 hcHLePrime)
  have hTPowLeBeta : sc.T ^ c'' ≤ g.β := by
    rw [S.τ_eq] at hApplyAux
    have := (inv_le_inv₀ hBetaPos (by positivity)).1 hApplyAux
    simpa using this
  refine ⟨g, ⟨⟨hW.1, hW.2.1, (pow_le_pow_right₀ hOneLeT5 hcHLeDoublePrime).trans hTPowLeBeta, hBetaTPowLeBPow.trans S.hBPowLe,
    hBetaTPowLeBPow.trans ((pow_le_pow_left₀ (by linarith [S.hOneLeB2]) (le_mul_of_one_le_right (by linarith [S.hOneLeB2]) hOneLeT5) c').trans
      S.hBTPowLe), S.lowerBound4, S.thin.has_uniform_box_bound, S.tauLe⟩, S.thin, S.scale_le_S⟩, hBetaLeB2, hWeights5, hProfile2⟩

end

section
variable {w : Setup2 L} {sc : InfiniteDepthScaling} {c cH c'' c' : ℕ} {B : ℝ}

theorem nonempty_approximant_family {c₁ : ℕ} (hRegular30 : RationalApproximantFamilyExists L c₁ cH) (S : ApproximationScaleConditions w sc c cH c'' c' B) {m q : ℕ} [NeZero q]
    {a : GaloisWeightFamily L} (ht : ShiftChainCondition w sc c B m a) (hq : IsAdmissibleExtension w sc m q) (β : L ≃ₐ[ℚ] L) :
    Nonempty (w.RationalApproximantFamily sc.ω β q (InfiniteDepthScaling.depth sc m).n (a β) (sc.T ^ cH) (B * sc.T ^ cH) (sc.T ^ c₁)⁻¹
      (sc.T ^ (4 * c₁ + 4))⁻¹ (sc.T ^ c₁)⁻¹) := by
  obtain ⟨g, hW, hWeights5, hGBound6, hProfile2⟩ := exists_grid_point_of_shiftChain S ht
  have hn : (InfiniteDepthScaling.depth sc m).n = m := InfiniteDepthScaling.depth_n_of_bounds ht.1 ht.2.1
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith [S.hundred_le_T]
  have hQPos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hlo : (g.β * sc.T) ^ cH ≤ sc.lo := by
    have hcHLePrime : cH ≤ c' := by have := S.hc'; have := S.hCLe14; omega
    exact (pow_le_pow_left₀ (by positivity [g.betaPos]) hGBound6 cH).trans
      ((pow_le_pow_right₀ S.hOneLeB2 hcHLePrime).trans S.hBPowLe)
  have hDepthProductLeQ : sc.Y ^ (InfiniteDepthScaling.depth sc m).n * (g.β * (InfiniteDepthScaling.depth sc m).T) ^ cH ≤ q := by
    rw [hn]
    show sc.Y ^ m * (g.β * sc.T) ^ cH ≤ q
    rcases le_or_gt (sc.Y ^ m) 0 with hY | hY
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hY (by positivity [g.betaPos])) hQPos.le
    · exact le_trans (mul_le_mul_of_nonneg_left hlo hY.le) hq.1
  have hQLeExpDepthT : (q : ℝ) ≤ Real.exp (InfiniteDepthScaling.depth sc m).T := by
    show (q : ℝ) ≤ Real.exp sc.T
    have hLogQNonneg : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q))
    have hOneLeCardD2 := (ApproximationScaleConditions.card_le_pow_two_of_fixed_squares S).1
    have hLogQLeT : Real.log q ≤ sc.T := le_trans (le_mul_of_one_le_left hLogQNonneg hOneLeCardD2) hq.2
    calc (q : ℝ) = Real.exp (Real.log q) := (Real.exp_log hQPos).symm
      _ ≤ Real.exp sc.T := Real.exp_le_exp.2 hLogQLeT
  have hst : IsDecreasingProfile (InfiniteDepthScaling.depth sc m).n (a β) := by rw [hn]; exact (hProfile2 β).1
  obtain ⟨J⟩ := hRegular30 w β (InfiniteDepthScaling.depth sc m) g hW (a β) q hst (hProfile2 β).2.1 (hProfile2 β).2.2 hDepthProductLeQ hQLeExpDepthT
  obtain ⟨J', -⟩ := ZeroEstimates.Field.Quantitative2.Setup2.RationalApproximantFamily.mono w (R' := sc.T ^ cH) (B' := B * sc.T ^ cH)
    (e' := (sc.T ^ c₁)⁻¹) (τ' := (sc.T ^ (4 * c₁ + 4))⁻¹) (ε' := (sc.T ^ c₁)⁻¹) J le_rfl
    (mul_le_mul_of_nonneg_right hWeights5 (by positivity)) le_rfl le_rfl le_rfl
  exact ⟨J'⟩

def Good (w : Setup2 L) (sc : InfiniteDepthScaling) (c : ℕ) (B : ℝ) (a : GaloisWeightFamily L) (q : ℕ) : Prop :=
  ∃ m, ShiftChainCondition w sc c B m a ∧ IsAdmissibleExtension w sc m q

open Classical in
def jets {c₁ : ℕ} (hRegular30 : RationalApproximantFamilyExists L c₁ cH) (S : ApproximationScaleConditions w sc c cH c'' c' B) {a : GaloisWeightFamily L} {q : ℕ} [NeZero q]
    (h : Good w sc c B a q) (β : L ≃ₐ[ℚ] L) :
    w.RationalApproximantFamily sc.ω β q (InfiniteDepthScaling.depth sc (Nat.find h)).n (a β) (sc.T ^ cH) (B * sc.T ^ cH) (sc.T ^ c₁)⁻¹
      (sc.T ^ (4 * c₁ + 4))⁻¹ (sc.T ^ c₁)⁻¹ :=
  Classical.choice (nonempty_approximant_family hRegular30 S (Nat.find_spec h).1 (Nat.find_spec h).2 β)

open Classical in
def evalOrZero {c₁ : ℕ} (hRegular30 : RationalApproximantFamilyExists L c₁ cH) (S : ApproximationScaleConditions w sc c cH c'' c' B) (a : GaloisWeightFamily L) (q : ℕ) [NeZero q]
    (X : SampleDomain → ResidueVector w.D q) : w.W.M.F :=
  if h : Good w sc c B a q then coneSum Finset.univ fun β => if a β = 0 then 0 else (jets hRegular30 S h β).Y X else 0

open Classical in
theorem find_depth_le {a : GaloisWeightFamily L} {q m : ℕ} (h : Good w sc c B a q) (ht : ShiftChainCondition w sc c B m a) (hq : IsAdmissibleExtension w sc m q) :
    (InfiniteDepthScaling.depth sc (Nat.find h)).n ≤ (InfiniteDepthScaling.depth sc m).n := by
  classical
  have h0 := Nat.find_spec h
  rw [InfiniteDepthScaling.depth_n_of_bounds h0.1.1 h0.1.2.1, InfiniteDepthScaling.depth_n_of_bounds ht.1 ht.2.1]
  exact Nat.find_min' h ⟨ht, hq⟩

open Classical in
theorem decreasing_of_growth {a : GaloisWeightFamily L} {q : ℕ} (h : Good w sc c B a q) (β : L ≃ₐ[ℚ] L) :
    IsDecreasingProfile (InfiniteDepthScaling.depth sc (Nat.find h)).n (a β) := by
  classical
  have h0 := Nat.find_spec h
  rw [InfiniteDepthScaling.depth_n_of_bounds h0.1.1 h0.1.2.1]
  obtain ⟨-, -, g, -, -, hProfile2⟩ := h0.1
  exact (hProfile2 β).1

end

section
variable {w : Setup2 L} {sc : InfiniteDepthScaling} {c cH c'' c' : ℕ} {B : ℝ} (hRegular30 : RationalApproximantFamilyExists L (c + 10) cH)
  (S : ApproximationScaleConditions w sc c cH c'' c' B)

theorem is_growth_function_of_shift_chain {m q : ℕ} {a : GaloisWeightFamily L} (ht : ShiftChainCondition w sc c B m a) (hq : IsAdmissibleExtension w sc m q) : Good w sc c B a q :=
  ⟨m, ht, hq⟩

open Classical in
theorem eval_of_admissible {a : GaloisWeightFamily L} {q : ℕ} [NeZero q] (h : Good w sc c B a q) (X : SampleDomain → ResidueVector w.D q) :
    evalOrZero hRegular30 S a q X = coneSum Finset.univ fun β => if a β = 0 then 0 else (jets hRegular30 S h β).Y X := by
  simp only [evalOrZero, dif_pos h]

theorem reduce_eqv {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} (ht : ShiftChainCondition w sc c B m a) (hq : IsAdmissibleExtension w sc m q) :
    Eqv (evalOrZero hRegular30 S a q) := by
  classical
  have h := is_growth_function_of_shift_chain ht hq
  intro g E hE
  rw [eval_of_admissible hRegular30 S h, eval_of_admissible hRegular30 S h, AuxiliaryTheory.PrimeCoordinates.smul_finset_box_sum]
  congr 1
  funext β
  split_ifs
  · exact AuxiliaryTheory.PrimeCoordinates.action_zero g
  · exact (jets hRegular30 S h β).eqv g E hE

theorem reduce_inFixedPolar {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} (X : SampleDomain → ResidueVector w.D q) (ht : ShiftChainCondition w sc c B m a)
    (hq : IsAdmissibleExtension w sc m q) (hX : Uniform2 X) : InFixedPolar (evalOrZero hRegular30 S a q X) := by
  classical
  have h := is_growth_function_of_shift_chain ht hq
  rw [eval_of_admissible hRegular30 S h]
  refine ZeroEstimates.Field.Quantitative2.LowerBound.MainReduction11.in_fixed_polar_finset_box_sum w _ fun β _ => ?_
  split_ifs
  · haveI := w.isDense
    exact AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry.zero_inFixedPolar
  · exact (jets hRegular30 S h β).outputNode X hX

theorem reduce_fixedByStabilizer {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} (X : SampleDomain → ResidueVector w.D q) (ht : ShiftChainCondition w sc c B m a)
    (hq : IsAdmissibleExtension w sc m q) (hX : Uniform2 X) : Invariant2 X (evalOrZero hRegular30 S a q X) := by
  classical
  have h := is_growth_function_of_shift_chain ht hq
  rw [eval_of_admissible hRegular30 S h]
  refine ZeroEstimates.Field.Quantitative2.LowerBound.MainReduction11.fixed_by_stabilizer_finset_box_sum4 w _ fun β _ => ?_
  split_ifs
  · exact fun g _ => AuxiliaryTheory.PrimeCoordinates.action_zero g
  · exact (jets hRegular30 S h β).fix X hX

theorem reduce_pathApproximation {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} (X : SampleDomain → ResidueVector w.D q) (ht : ShiftChainCondition w sc c B m a)
    (hq : IsAdmissibleExtension w sc m q) (hX : Uniform2 X) : w.PathApproximation (evalOrZero hRegular30 S a q X) sc.G sc.G (sc.e / sc.T ^ 2) := by
  classical
  have h := is_growth_function_of_shift_chain ht hq
  rw [eval_of_admissible hRegular30 S h]
  obtain ⟨hOneLeCardD2, hdc, hDepthAux⟩ := S.card_le_pow_two_of_fixed_squares
  have hT := S.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  let x : (L ≃ₐ[ℚ] L) → w.W.M.F := fun β => if a β = 0 then 0 else (jets hRegular30 S h β).Y X
  have hx0 : ∀ β ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)), (x β).mean2 = 0 := fun β _ => by
    simp only [x]
    split_ifs
    · exact Filtration2.first_moment_eq_zero2
    · exact ZeroEstimates.Field.Quantitative2.Setup2.RationalApproximantFamily.mean2 w _ hX
  have hx : ∀ β ∈ (Finset.univ : Finset (L ≃ₐ[ℚ] L)),
      w.PathApproximation (x β) (sc.T ^ cH) (B * sc.T ^ cH) (sc.T ^ (c + 10))⁻¹ := fun β _ => by
    simp only [x]
    split_ifs
    · exact ApproximantRescaling.zero_approximation w (by positivity) (by have := S.hOneLeB2; positivity) (by positivity)
    · exact (jets hRegular30 S h β).approx X hX
  obtain ⟨hΛ, hR, hH, he⟩ := AbsPowBoundLemmas.scaled_degree_bounds (down2 := Fintype.card w.D) hT S.hOneLeB2 rfl hOneLeCardD2 hdc hDepthAux
    S.hCLe14 S.hc' S.hBTPowLe
  obtain ⟨h1, -⟩ := w.weighted_box_sum_path_approx (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (N := Fintype.card w.D)
    (by rw [Finset.card_univ, card_aut_eq_card_D]) w.one_le_card_index x (fun _ => 1) sc.ω S.thin.supported4 (e₁ := 1) hx0 hx
    (fun _ _ => le_rfl) (one_le_pow₀ hOneLeT5) (by have := S.hOneLeB2; positivity) (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT5)) one_pos rfl hΛ
  simp only [one_smul] at h1
  rw [S.hGEq17, S.eEq]
  exact ZeroEstimates.Field.Quantitative2.Setup2.PathApproximation.mono w h1 hR hH he

theorem eval_zero_profile (q : ℕ) [NeZero q] (X : SampleDomain → ResidueVector w.D q) : evalOrZero hRegular30 S (0 : GaloisWeightFamily L) q X = 0 := by
  classical
  unfold evalOrZero
  split_ifs with h
  · exact AuxiliaryTheory.PrimeCoordinates.DigitPartitions.finsetBoxSum_eq_zero fun β _ => if_pos rfl
  · rfl

end

end ZetaTheory.RealizationSystem.ReductionMapConstruction
