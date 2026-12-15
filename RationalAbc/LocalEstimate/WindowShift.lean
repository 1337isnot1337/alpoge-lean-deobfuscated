import RationalAbc.LocalEstimate.WindowLimit
import RationalAbc.LocalEstimate.BinomialPeriod
import RationalAbc.LocalEstimate.ColumnLoss
import RationalAbc.LocalEstimate.RelativeImages

/-!
# Bounding a finite binomial shift by the total column loss

For n < p^J and i in [p^q(p^J k − H − 1), p^q(p^J k − H)), periodicity
gives choose(i,p^q n) = choose(−H−1,n) in the field. The two end flags
control vectors outside the block. The third flag records the value
at one, so the diagonal error lemma applies to each attainable value.

Pick a column with small loss. Extending the estimate from attainable
values to the whole level costs at most this loss. The result leaves
only the total loss of the rounded triple to be compared with energy.

Reading edition of Alpöge–Anonymous–Claude, project 11.
-/

open scoped NNReal
open RationalAbcReading.LocalGeometry.LinearSystems
open SubmoduleModel Coordinates.GaussianGrid ValuedSpace LatticeFiltration
noncomputable section
namespace RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
open WeightWindow
variable {K : Type} [Field K] {M : ValuedSpace.{0} K}

open PeriodicBinomial
-- Project 11 · P.M53369 · lines 17–26
section Integer
variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem choose_window {q J k n i : ℕ} (hn : n < p ^ J) {H : ℤ}
    (h₁ : (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H - 1) ≤ (i : ℤ)) (h₂ : (i : ℤ) < (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H)) :
    ((i.choose (p ^ q * n) : ℕ) : K) = chooseWeight K (-1) (-1) n H := by
  have hq : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos q
  have hdiv : (i : ℤ) / (p ^ q : ℕ) = -1 * H + -1 + (p ^ J * k : ℕ) :=
    (Int.ediv_eq_iff_of_pos hq).2 ⟨by linarith, by linarith⟩
  rw [chooseWeight, ← choose_add_prime_pow_mul K p _ hn k, ← hdiv, ← int_choose_at_multiple, Ring.choose_natCast, Int.cast_natCast]

-- Project 11 · P.M53369 · lines 28–52
variable (T : IntegralTriple M) (G : IntegerResolution M) {boundary : ℤ → M.Sub Unit} {N : ℤ} {q J k n W : ℕ}

theorem diagonal_values (h₁ : ∀ i, G.below i ≤ boundary i) (h₂ : ∀ i, boundary i ≤ G.below (i + 1)) (hn : n < p ^ J)
    (hR : T.R = p ^ q * (p ^ J * k))
    (h₀ : ∀ H ∈ Finset.Ico (-N) N, T.x₀.step (((p ^ q : ℕ) * (H + 1) : ℤ)) ≤ G.atLeast (H + 1))
    (hInf : ∀ H ∈ Finset.Ico (-N) N, T.x'.step ((1 - ((p ^ q : ℕ) * H + W) : ℤ)) ≤ boundary H) {d : ℕ} (hd : d ≤ W)
    (l : ℤ) : (values T.A T.A' T.P (2 * T.R + d) l).mapEnd (G.diagonal (chooseWeight K (-1) (-1) n)) ≤
      T.P (l - (p ^ q * n : ℕ)) ⊔ errorSpace G boundary N := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨f, hf, hy⟩ := mem_values.1 (slot_mem.1 hy)
  obtain ⟨hf, hOne⟩ := mem_columns.1 hf
  have err : (G.diagonal (chooseWeight K (-1) (-1) n)).1 (∑ i, f i) - coefficientAtOne (p ^ q * n) f ∈ slotSubspace (errorSpace G boundary N) := by
    refine diagonal_error G h₁ h₂ fun H hH i => ?_
    have hRadius : (T.R : ℤ) = (p ^ q : ℕ) * (p ^ J * k : ℕ) := by exact_mod_cast hR
    rcases le_or_gt ((p ^ q : ℕ) * (H + 1) : ℤ) (T.R - i) with hi | hi
    · exact .inl (slot_mono ((T.x₀.anti (by exact_mod_cast hi)).trans (h₀ H hH)) (hf i).1)
    rcases le_or_gt (T.R - i + d : ℤ) ((p ^ q : ℕ) * H + W) with hi' | hi'
    · refine .inr (.inl (slot_mono ((T.x'.anti ?_).trans (hInf H hH)) (hf i).2))
      have : (1 - ((p ^ q : ℕ) * H + W) : ℤ) ≤ T.R - (2 * T.R + d - 1 - i : ℕ) := by have := i.2; omega
      exact_mod_cast this
    · have : (d : ℤ) ≤ W := by exact_mod_cast hd
      exact .inr (.inr (choose_window p hn (by linarith) (by linarith)))
  have := add_mem (slot_mono (le_sup_left (b := errorSpace G boundary N)) (hOne (p ^ q * n))) (slot_mono le_sup_right err)
  rwa [add_sub_cancel, hy] at this
end Integer

-- Project 11 · P.M53369 · lines 54–61
theorem rel_le_defect (f : M.toSubmoduleModel.endomorphismAlgebra) {Y P P' B : M.Sub Unit} (hY : Y ≤ P) (h : Y.mapEnd f ≤ P' ⊔ B) :
    ValuedLattice.rel (P.mapEnd f : M.Sub Unit) P' ≤ subspaceLength P - subspaceLength Y + subspaceLength B := by
  refine (ValuedLattice.rel_triangle (L := M.Sub Unit) _ (Y.mapEnd f) _).trans (add_le_add ?_ ?_)
  · rw [ValuedLattice.rel, inf_eq_right.2 (SubmoduleModel.Sub.mapEnd_mono f hY)]
    exact length_mapEnd_sub_le f hY
  · refine (ValuedLattice.rel_mono_left h _).trans ?_
    rw [ValuedLattice.rel_eq_val_sup_sub, sup_right_comm, sup_idem, val_eq_dim, val_eq_dim]
    linarith [length_sup_le P' B]

-- Project 11 · P.M53369 · lines 63–77
theorem step_clipRound_int (R : ℕ) (z : M.UnitFiltration) (m : ℤ) :
    (clipRound R z).step m = if m ≤ -R then ⊤ else if m ≤ R then z.step m else ⊥ := by
  rw [clipRound, LatticeFiltration.step_discretize, LatticeFiltration.step_truncate]
  simp only [sub_zero, div_one, Int.ceil_intCast, one_mul, zero_add, NNReal.coe_natCast]
  norm_cast

theorem clipRound_le {R : ℕ} (z : M.UnitFiltration) {m : ℤ} (h : -R < m) : (clipRound R z).step m ≤ z.step m := by
  rw [step_clipRound_int, ite_eq_right h.not_ge]
  split_ifs
  exacts [le_rfl, bot_le]

theorem le_clipRound {R : ℕ} (z : M.UnitFiltration) {m : ℤ} (h : m ≤ R) : z.step m ≤ (clipRound R z).step m := by
  rw [step_clipRound_int, ite_eq_left h]
  split_ifs
  exacts [le_top, le_rfl]

-- Project 11 · P.M53369 · lines 79–89, 109 are in WindowLimit.
-- Project 11 · P.M53369 · lines 90–107
namespace SampledTriple
variable (S : SampledTriple M)

theorem rounded_compl {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) (m : ℤ) :
    IsCompl ((clipRound R (Λ • S.L₀)).step m) ((clipRound R ((Λ • S.L').translate 1)).step (1 - m)) := by
  rw [show 1 - (m : ℝ) = (1 - m : ℤ) by push_cast; rfl, step_clipRound_int, step_clipRound_int]
  rcases le_or_gt m (-R) with h | h
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact isCompl_top_bot
  rcases le_or_gt m R with h' | h'
  · rw [ite_eq_right h.not_ge, ite_eq_left h', ite_eq_right (by omega), ite_eq_left (by omega), LatticeFiltration.step_translate,
      LatticeFiltration.step_smul_of_ne_zero hΛ, LatticeFiltration.step_smul_of_ne_zero hΛ, show (((1 - m : ℤ) : ℝ) - 1) / Λ = -(m / Λ) by push_cast; ring]
    exact S.compl _
  · rw [ite_eq_right h.not_ge, ite_eq_right h'.not_ge, ite_eq_left (by omega)]
    exact isCompl_bot_top

def rounded {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) : IntegralTriple M :=
  ⟨clipRound R (Λ • S.L₀), clipRound R ((Λ • S.L').translate 1), clipRound R (Λ • S.L₁), R, integral_clipRound _ _,
    integral_clipRound _ _, integral_clipRound _ _, S.rounded_compl hΛ R⟩

-- Project 11 · P.M53369 · lines 111–161
-- Keep the whole loss sum instead of bounding it by the moment difference
-- in the call to P.M17080 lines 186–191. This removes the query parameter.
variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem finite_bound (energy : ∀ Λ : ℝ≥0, Λ ≠ 0 → ℕ → ℝ)
    (bound : ∀ (Λ : ℝ≥0) (hΛ : Λ ≠ 0) (R : ℕ),
      (S.rounded hΛ R).lossSum ≤ energy Λ hΛ R) :
    S.FiniteWindowBound p energy := by
  intro Λ hΛ θ β q J k n W R N hQ hW posW hWq hn hR hN hβ
  have posΛ : (0 : ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hΛ)
  have nonnegθ : 0 ≤ θ := (mul_nonneg_iff_of_pos_left posΛ).1 (hW ▸ W.cast_nonneg)
  have leθ : θ ≤ S.h := le_of_mul_le_mul_left (by rw [← hW, ← hQ]; exact_mod_cast hWq) posΛ
  have posPow : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast posW.trans_le hWq
  have lePow : (W : ℤ) ≤ (p ^ q : ℕ) := by exact_mod_cast hWq
  obtain ⟨hβ₁, hβ₂⟩ := abs_le.1 (le_refl |⌊Λ * β⌋|)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = R - ⌊Λ * β⌋ := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  set T := S.rounded hΛ R with hT
  obtain ⟨a, ha, u, hu, hcol⟩ := T.small_column (bound Λ hΛ R) (s₀ := s₀) posW (show _ ≤ 4 * R by omega)
  set l : ℤ := T.R - (s₀ + a : ℕ) with hl
  have hl' : l = ⌊Λ * β⌋ - a := by rw [hl, Nat.cast_add, hs₀, show T.R = R from rfl]; ring
  have main := diagonal_values p T S.G (boundary := S.boundary θ) (N := N) (W := W)
    (fun i => (S.lt i).le.trans (S.L'.anti (by linarith)))
    (fun i => (S.L'.anti (by push_cast; linarith)).trans (S.lt (i + 1)).ge) hn hR
    (fun H hH => ?_) (fun H hH => ?_) (Nat.succ_le_of_lt hu) l
  · have low : S.L₁.step β ≤ T.P l := by
      refine le_trans ?_ (le_clipRound (Λ • S.L₁) (by omega))
      rw [LatticeFiltration.step_smul_of_ne_zero hΛ]
      refine S.L₁.anti ((div_le_iff₀' posΛ).2 (le_trans ?_ (Int.floor_le _)))
      exact_mod_cast (by omega : l ≤ ⌊Λ * β⌋)
    have high : T.P (l - (p ^ q * n : ℕ)) ≤ S.L₁.step (β - n * S.h - θ) := by
      refine (clipRound_le (Λ • S.L₁) (by omega)).trans ?_
      rw [LatticeFiltration.step_smul_of_ne_zero hΛ]
      refine S.L₁.anti ((le_div_iff₀' posΛ).2 ?_)
      have : ((⌊Λ * β⌋ + 1 - W : ℤ) : ℝ) ≤ l := by exact_mod_cast (by omega : ⌊Λ * β⌋ + 1 - W ≤ l)
      have := Int.lt_floor_add_one (Λ * β)
      rw [Int.cast_sub, Int.cast_natCast, Nat.cast_mul, hQ]
      push_cast at *
      linarith
    refine (ValuedLattice.rel_mono_left (SubmoduleModel.Sub.mapEnd_mono _ low) _).trans ((ValuedLattice.rel_anti_right _ high).trans
      ((rel_le_defect _ (values_le _ _) main).trans (add_le_add ?_ le_rfl)))
    exact (le_div_iff₀' (by positivity)).2 hcol
  · have hH := Finset.mem_Ico.1 hH
    refine (clipRound_le (Λ • S.L₀) (by nlinarith)).trans (le_of_eq ?_)
    rw [LatticeFiltration.step_smul_of_ne_zero hΛ, S.ge, Int.cast_mul, Int.cast_natCast, hQ]
    congr 1
    field_simp
  · have hH := Finset.mem_Ico.1 hH
    refine (clipRound_le _ (by nlinarith)).trans (le_of_eq ?_)
    rw [LatticeFiltration.step_translate, LatticeFiltration.step_smul_of_ne_zero hΛ, boundary, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, hQ, hW]
    congr 1
    field_simp
    simp

end SampledTriple

end RationalAbcReading.Preliminary.Exchange.ProjectiveInterpolation
