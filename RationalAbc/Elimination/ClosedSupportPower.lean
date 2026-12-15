import RationalAbc.Elimination.EliminationData
import RationalAbc.Elimination.CoordinateRemoval
import RationalAbc.Elimination.WeightedSimplexCount
import RationalAbc.Elimination.StrictRegularRepresentation

/-!
# An ideal-power estimate on a closed coordinate support

Project 11, P.M71548 and P.M00775. Original mathematics by Alpöge–Anonymous–Claude.
Take U to be the span of derivatives through weight c. Translating in the
complement of S puts each low-weight coefficient in the derivative ideal
at c + δ. The assumed determinant bound gives a nonzero element in a power
of this ideal. The exponent counts a closed simplex of lattice points.
The strict simplex inside it gives the lower bound needed to control
the product of the box widths by k! e^k times this exponent, where k is
the number of coordinates outside S.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary
open RationalAbcReading.Certificates
noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M00775 · line 85
def SupportPowerReduction : Prop := DeterminantIdealPower → TranslationOnComplement → ClosedSupportPowerBound

-- Project 11 · P.M71548 · lines 11–16
private theorem cast_weight {σ : Type} (w : σ → ℕ) (β : σ →₀ ℕ) :
    ((weight w β : ℕ) : ℝ) = weight (fun v => (w v : ℝ)) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, Nat.cast_add, ha, hb]
  | single v k => rw [weight_single, weight_single, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul]

-- Project 11 · P.M71548 · lines 18–23
private theorem natural_weight_mapDomain {σ φ : Type} (w : σ → ℕ) (f : φ → σ) (β : φ →₀ ℕ) :
    weight w (β.mapDomain f) = weight (w ∘ f) β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mapDomain_add, map_add, map_add, ha, hb]
  | single v k => rw [mapDomain_single, weight_single, weight_single, Function.comp_apply]

-- Project 11 · P.M71548 · lines 25–38
private theorem natural_weight_eq_scale_mul {p : ℕ} [Fact p.Prime] {r m : ℕ} (a : WittMultiIndex (constantDepth r (m + 1))) :
    ((weight (fun v : WittCoordIdx (constantDepth r (m + 1)) => p ^ v.1.2) a : ℕ) : ℝ) = (p : ℝ) ^ m * indexWeight p 1 a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add a b ha hb => rw [map_add, Nat.cast_add, ha, hb, indexWeight_add, mul_add]
  | single v k =>
    have hv : v.1.2 ≤ m := Nat.lt_succ_iff.1 v.2
    rw [weight_single, unitWeight_single, coordWeight, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
    show (k : ℝ) * (p : ℝ) ^ v.1.2 = (p : ℝ) ^ m * (k * ((p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ (m + 1)))
    rw [pow_succ, pow_succ, mul_div_mul_right _ _ hp]
    generalize v.1.2 = j at hv ⊢
    rw [← Nat.add_sub_cancel' hv, pow_add]
    field_simp

-- Project 11 · P.M71548 · lines 40–146
theorem power_bound_for_closed_support : SupportPowerReduction := by
  intro detBound hshift p _ K _ _ r m S Q c γ δ e hS hQ hδ hstep he hfound
  classical
  obtain ⟨τ, hτ, hcoeff⟩ := hshift p K r (m + 1) S hS
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  have hpPow : 0 < p ^ m := pow_pos hp0 m
  have hpRealPow : (0 : ℝ) < (p : ℝ) ^ m := by exact_mod_cast hpPow
  set w : WittCoordIdx (constantDepth r (m + 1)) → ℕ := fun v => p ^ v.1.2
  set f : {v // v ∉ S} ↪ WittCoordIdx (constantDepth r (m + 1)) := Function.Embedding.subtype (· ∉ S) with hf
  set ex : {v // v ∉ S} → ℕ := fun v => (γ + 1) * p ^ (m - v.1.1.2)
  set U : Submodule K (WittCoordinatePolynomial K (constantDepth r (m + 1))) :=
    Submodule.span K ((fun I => wittDerivative p K I Q) '' {I : WittMultiIndex (constantDepth r (m + 1)) | indexWeight p 1 I ≤ c})
  have hUideal : ∀ Q' ∈ U, Q' ∈ derivativeIdeal p c Q := fun Q' hQ' =>
    (Submodule.span_le (p := (derivativeIdeal p c Q).restrictScalars K)).2
      (by rintro _ ⟨I, hI, rfl⟩; exact derivative_mem hI Q) hQ'
  have hUweight : ∀ Q' ∈ U, Q' ∈ weightAtMost p (constantDepth r (m + 1)) K 1 γ := fun Q' hQ' =>
    (Submodule.span_le (p := weightAtMost p (constantDepth r (m + 1)) K 1 γ)).2 (by
      rintro _ ⟨I, -, rfl⟩ a ha
      have : indexWeight p 1 a ≤ γ - indexWeight p 1 I := derivative_weightAtMost I hQ ha
      show indexWeight p 1 a ≤ γ
      linarith [unitWeight_nonneg (p := p) I]) hQ'
  have hrange : (Set.range f)ᶜ = S := by
    ext v
    simp [hf]
  have hfd : EliminationData w f τ U ex (γ * p ^ m) ((γ + 1) * p ^ m) := by
    refine ⟨hτ, Submodule.fg_span ((finite_normalized_weight_sublevel (p := p) c).image _), fun Q' hQ' a ha => ?_, ?_, fun v => ?_, ?_⟩
    · have h1 : indexWeight p 1 a ≤ γ := hUweight Q' hQ' ha
      have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m : ℕ) : ℝ) := by
        rw [natural_weight_eq_scale_mul, Nat.cast_mul, Nat.cast_pow, mul_comm (γ : ℝ)]
        exact mul_le_mul_of_nonneg_left h1 hpRealPow.le
      exact_mod_cast h3
    · exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self γ) hpPow
    · have hv : v.1.1.2 ≤ m := Nat.lt_succ_iff.1 v.1.2
      show (γ + 1) * p ^ (m - v.1.1.2) * p ^ v.1.1.2 = (γ + 1) * p ^ m
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hv]
    · obtain ⟨R, hRideal, hR, hRS⟩ := hfound
      refine ⟨R, ?_, hR, by rwa [hrange]⟩
      refine (Ideal.span_le.2 ?_) hRideal
      rintro _ ⟨I, hI, rfl⟩
      exact Ideal.subset_span (Submodule.subset_span ⟨I, hI, rfl⟩)
  have hlt : δ * p ^ m < (γ + 1) * p ^ m := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_of_le hstep) hpPow
  have hcoeffIdeal : ∀ Q' ∈ U, ∀ β, weight (w ∘ f) β ≤ δ * p ^ m → (τ Q').coeff β ∈ derivativeIdeal p (c + δ) Q := by
    intro Q' hQ' β hβ
    rw [hcoeff]
    refine derivativeIdeal_mono ?_ Q (derivative_mem_derivativeIdeal (hUideal Q' hQ') _)
    have h2 : weight (w ∘ f) β = weight w (β.mapDomain Subtype.val) := (natural_weight_mapDomain w _ β).symm
    have h3 : ((weight (w ∘ f) β : ℕ) : ℝ) ≤ ((δ * p ^ m : ℕ) : ℝ) := by exact_mod_cast hβ
    rw [h2, natural_weight_eq_scale_mul, Nat.cast_mul, Nat.cast_pow, mul_comm (δ : ℝ)] at h3
    linarith [le_of_mul_le_mul_left h3 hpRealPow]
  obtain ⟨R, hR, hRS, hpower, hscaled⟩ :=
    detBound (WittCoordIdx (constantDepth r (m + 1))) {v // v ∉ S} K w f τ U ex _ _ (δ * p ^ m) (derivativeIdeal p (c + δ) Q) hfd hlt hcoeffIdeal
  set A : Set ({v // v ∉ S} →₀ ℕ) := {β | weight (w ∘ f) β ≤ δ * p ^ m} with hA
  set k := Fintype.card {v // v ∉ S}
  have hk : Sᶜ.ncard = k := by
    rw [← Nat.card_coe_set_eq]
    exact Nat.card_eq_fintype_card
  set wr : {v // v ∉ S} → ℝ := fun v => (((w ∘ f) v : ℕ) : ℝ) with hwr
  have hpos : ∀ v, 0 < wr v := fun v => by
    show (0 : ℝ) < ((p ^ v.1.1.2 : ℕ) : ℝ)
    exact_mod_cast pow_pos hp0 _
  set T : ℝ := ((δ * p ^ m : ℕ) : ℝ) with hscale
  have hT : 0 < T := by
    rw [hscale]
    exact_mod_cast Nat.mul_pos hδ hpPow
  have hset : A = {β | weight wr β ≤ T} := by
    ext β
    simp only [hA, Set.mem_ofPred_eq, hscale, hwr, ← cast_weight, Nat.cast_le]
  have hfin : A.Finite := hset ▸ finite_weight_sublevel hpos T
  have hsub : {β : {v // v ∉ S} →₀ ℕ | weight wr β < T} ⊆ A := fun β hβ => hset ▸ (le_of_lt hβ : weight wr β ≤ T)
  have hvolume := weighted_simplex_lower_bound hpos hT
  have hρ : (({β : {v // v ∉ S} →₀ ℕ | weight wr β < T}).ncard : ℝ) ≤ A.ncard := by
    exact_mod_cast Set.ncard_le_ncard hsub hfin
  have hP : 0 < ∏ v, wr v := Finset.prod_pos fun v _ => hpos v
  have hboxProd : ((∏ v, ex v : ℕ) : ℝ) * ∏ v, wr v = (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k := by
    have h : (∏ v, ex v) * ∏ v, (w ∘ f) v = ((γ + 1) * p ^ m) ^ k := by
      rw [← Finset.prod_mul_distrib]
      simp only [Function.comp_apply]
      rw [Finset.prod_congr rfl fun v _ => hfd.box v, Finset.prod_const, Finset.card_univ]
    simp only [hwr]
    rw [← Nat.cast_prod, ← Nat.cast_mul, h, Nat.cast_pow]
  have hsize : (((γ + 1) * p ^ m : ℕ) : ℝ) ≤ e * T := by
    have h : (γ + 1) * p ^ m ≤ e * (δ * p ^ m) := by
      calc (γ + 1) * p ^ m ≤ e * δ * p ^ m := Nat.mul_le_mul_right _ he
        _ = e * (δ * p ^ m) := by ring
    rw [hscale]
    exact_mod_cast h
  have h1 : T ^ k ≤ A.ncard * (k.factorial * ∏ v, wr v) := by
    rw [div_le_iff₀ (by positivity)] at hvolume
    exact hvolume.trans (mul_le_mul_of_nonneg_right hρ (by positivity))
  have hprod : ((∏ v, ex v : ℕ) : ℝ) ≤ k.factorial * e ^ k * A.ncard := by
    refine le_of_mul_le_mul_right ?_ hP
    rw [hboxProd]
    calc (((γ + 1) * p ^ m : ℕ) : ℝ) ^ k ≤ (e * T) ^ k := pow_le_pow_left₀ (by positivity) hsize k
      _ = e ^ k * T ^ k := mul_pow _ _ _
      _ ≤ e ^ k * (A.ncard * (k.factorial * ∏ v, wr v)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = k.factorial * e ^ k * A.ncard * ∏ v, wr v := by ring
  refine ⟨A.ncard, R, (Set.ncard_pos hfin).2 ⟨0, by simp [hA]⟩, hR, by rwa [hrange] at hRS, hpower, ?_⟩
  intro a ha
  have h3 : ((weight w a : ℕ) : ℝ) ≤ ((γ * p ^ m * ∏ v, ex v : ℕ) : ℝ) := by exact_mod_cast hscaled a ha
  rw [natural_weight_eq_scale_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow] at h3
  show indexWeight p 1 a ≤ ((γ * Sᶜ.ncard.factorial * e ^ Sᶜ.ncard * A.ncard : ℕ) : ℝ)
  rw [hk]
  push_cast
  refine le_of_mul_le_mul_left ?_ hpRealPow
  calc (p : ℝ) ^ m * indexWeight p 1 a ≤ γ * p ^ m * ((∏ v, ex v : ℕ) : ℝ) := h3
    _ ≤ γ * p ^ m * (k.factorial * e ^ k * A.ncard) := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (p : ℝ) ^ m * (γ * k.factorial * e ^ k * A.ncard) := by ring

end RationalAbcReading.Elimination
