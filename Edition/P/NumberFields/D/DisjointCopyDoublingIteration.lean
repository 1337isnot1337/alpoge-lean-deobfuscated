/- Reading edition
Defines a doubling step that pairs a state with a chosen renamed copy, then proves
inductively that geodesic, size, cardinality, error and Gram invariants survive each level
up to the depth bound.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart2
import P.Auxiliary.C.ConeGenerationAndReduction
import P.Auxiliary.C.CoordinateFiltrationsAndSupportBounds
import P.Auxiliary.B.BoxSumAdditivityOfStepFiltrations
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.F.FiltrationDiscretizationAndMetricBounds
import P.Auxiliary.B.BoundedStepFiltrationsIntegrals
import P.Auxiliary.F.FiltrationRelativeIntegralBounds
import P.Auxiliary.F.FiltrationBoxSumAndComposition
import P.Auxiliary.L.LatticeFiltrationOperations
import P.Auxiliary.M.MetricConeInnerProductsAndAddition
import P.Filtrations.U.UltralimitCenteredSubspaceIndicators
import P.PrimeCoordinates.B.BoundedDiscreteFiltrationGramExpansion
import P.Arithmetic.W.WittCoordinateLawAssemblyPart2
import P.Auxiliary.L.LocalLawsAndBoxCouplings

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation)

namespace DisjointCopySystem

structure admissibleDefect (A : LocalExpansionData) (n : ℕ) where
  V : Type
  R : Type
  instFintype2 : Fintype V
  instDecEq : DecidableEq V
  hNeTop : Fintype R
  instFintype8 : DecidableEq R
  Z : V → IntegerObservable
  z : V → ℝ
  w : R → V → A.CoordPolynomial
  a : R × Fin n → ℝ≥0
  y : A.M.F
  e : ℝ
  c : ℕ

attribute [local instance] admissibleDefect.instFintype2 admissibleDefect.instDecEq admissibleDefect.hNeTop admissibleDefect.instFintype8

variable {A : LocalExpansionData} {n : ℕ}

def IsDoublingWitness (K : ValueContext A n) (s : admissibleDefect A n) (p : finiteRenamingGroup × (s.V → IntegerObservable)) : Prop :=
  JointLawApproximation (Sum.elim s.Z p.2) (Sum.elim s.z s.z) 0 ∧
    K.WittRepresentable (Sum.elim s.Z p.2) (blockDiagWeights s.w s.w) (sumWeightVector s.a s.a) (s.y ⊞₂ p.1 • s.y)
      (2 * s.e + 1) 100 (2 * s.c + 1) ∧
    weightDist K.S (sumWeightVector s.a s.a) 0 = √2 * weightDist K.S s.a 0

open Classical in
def representativeOrZero (K : ValueContext A n) (s : admissibleDefect A n) : finiteRenamingGroup × (s.V → IntegerObservable) :=
  if h : ∃ p, IsDoublingWitness K s p then h.choose else (1, s.Z)

theorem chosen_doubling_witness_spec {K : ValueContext A n} {s : admissibleDefect A n} (h : ∃ p, IsDoublingWitness K s p) :
    IsDoublingWitness K s (representativeOrZero K s) := by
  unfold representativeOrZero
  split
  · next h' => exact h'.choose_spec
  · contradiction

def next (K : ValueContext A n) (s : admissibleDefect A n) : admissibleDefect A n where
  V := s.V ⊕ s.V
  R := s.R ⊕ s.R
  instFintype2 := inferInstance
  instDecEq := inferInstance
  hNeTop := inferInstance
  instFintype8 := inferInstance
  Z := Sum.elim s.Z (representativeOrZero K s).2
  z := Sum.elim s.z s.z
  w := blockDiagWeights s.w s.w
  a := sumWeightVector s.a s.a
  y := s.y ⊞₂ (representativeOrZero K s).1 • s.y
  e := 2 * s.e + 1
  c := 2 * s.c + 1

def scaledGermValuation (K : ValueContext A n) (s₀ : admissibleDefect A n) : ℕ → admissibleDefect A n
  | 0 => s₀
  | l + 1 => next K (scaledGermValuation K s₀ l)

structure DoublingInvariant (K : ValueContext A n) (N : ℕ) (g : ℝ) (l : ℕ) (s : admissibleDefect A n) : Prop where
  hCoordFamily : JointLawApproximation s.Z s.z 0
  size : ∀ α, K.hXAux ≤ s.z α
  card : Fintype.card s.V ≤ 2 ^ l * N
  rep : K.WittRepresentable s.Z s.w s.a s.y s.e 100 s.c
  err : s.e + 1 = 2 ^ l * (K.invLogPow 60 + 1)
  left_independent_input_proof : s.c + 1 = 2 ^ (l + 1)
  gram : weightDist K.S s.a 0 = √2 ^ l * g

theorem two_pow_succ_le_four_mul_pow {K : ValueContext A n} (hK : K.Admissible6) {l : ℕ} (hl : l ≤ K.j₀) :
    2 ^ (l + 1) ≤ 4 * K.Q ^ 42 := by
  have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
  rw [pow_succ]
  linarith [hK.depth.2.1]

theorem doubling_invariant_next {K : ValueContext A n} (hK : K.Admissible6) (hD : DisjointScaleTransfer) {N : ℕ} {g : ℝ} {l : ℕ}
    {s : admissibleDefect A n} (hl : l < K.j₀) (I : DoublingInvariant K N g l s) :
    DoublingInvariant K N g (l + 1) (next K s) := by
  have hc : 2 * s.c ≤ K.Q ^ 60 := by
    have h₁ : 2 ^ (l + 1 + 1) ≤ 4 * K.Q ^ 42 := two_pow_succ_le_four_mul_pow hK hl
    have h₂ := hK.hundred_mul_pow_le_pow_nat (i := 42) (j := 60) (by norm_num)
    have h₃ : 2 ^ (l + 1 + 1) = 2 * 2 ^ (l + 1) := by rw [pow_succ, mul_comm]
    linarith [I.left_independent_input_proof]
  obtain ⟨g', Z', hBaseRelation, hrep, hEstimate2⟩ := hD K hK s.Z s.z s.w s.a s.y s.e 100 s.c I.hCoordFamily I.rep hc
  obtain ⟨h₁, h₂, h₃⟩ := chosen_doubling_witness_spec ⟨(g', Z'), hBaseRelation, hrep, hEstimate2⟩
  refine ⟨h₁, ?_, ?_, h₂, ?_, ?_, ?_⟩
  · rintro (α | α) <;> exact I.size α
  · change Fintype.card (s.V ⊕ s.V) ≤ 2 ^ (l + 1) * N
    rw [Fintype.card_sum, pow_succ]
    linarith [I.card]
  · change 2 * s.e + 1 + 1 = 2 ^ (l + 1) * (K.invLogPow 60 + 1)
    rw [pow_succ]
    linear_combination 2 * I.err
  · change 2 * s.c + 1 + 1 = 2 ^ (l + 1 + 1)
    rw [pow_succ 2 (l + 1)]
    linarith [I.left_independent_input_proof]
  · change weightDist K.S (sumWeightVector s.a s.a) 0 = √2 ^ (l + 1) * g
    rw [h₃, I.gram, pow_succ]
    ring

theorem doubling_invariant_iterate {K : ValueContext A n} (hK : K.Admissible6) (hD : DisjointScaleTransfer) {N : ℕ} {g : ℝ} {s₀ : admissibleDefect A n}
    (h₀ : DoublingInvariant K N g 0 s₀) : ∀ l ≤ K.j₀, DoublingInvariant K N g l (scaledGermValuation K s₀ l)
  | 0, _ => h₀
  | l + 1, hl => doubling_invariant_next hK hD hl (doubling_invariant_iterate hK hD h₀ l (Nat.le_of_succ_le hl))

theorem scaled_bounds_and_centered_norm_le {K : ValueContext A n} (hK : K.Admissible6) (hM : ValueContextBounds) (hB : ProfileRenaming) (hR : representationMetricEstimates)
    {N : ℕ} (hN : N ≤ K.Q ^ 15 * 2 ^ K.r) {g : ℝ} {l : ℕ} {s : admissibleDefect A n} (hl : l ≤ K.j₀)
    (I : DoublingInvariant K N g l s) :
    K.HasScaledBounds (K.Q ^ 43) s.y ∧ norm2 s.y.center2 ≤ √2 ^ l * g + 2 ^ l * (2 * K.invLogPow 60) := by
  have h₄ := two_pow_succ_le_four_mul_pow hK hl
  have hIndepPair15 := hK.hundred_mul_pow_le_pow_nat (i := 42) (j := 43) (by norm_num)
  have hPairBound4 := hK.hundred_mul_pow_le_pow_nat (i := 42) (j := 59) (by norm_num)
  have hPairEstimate5 := hK.hundred_mul_pow_le_pow_nat (i := 57) (j := 60) (by norm_num)
  have hCount2 := I.left_independent_input_proof
  refine ⟨(hM K hK).mono s.c _ s.y I.rep.1 (by linarith), ?_⟩
  have hcard : Fintype.card s.V ≤ K.Q ^ 60 * 2 ^ K.r := by
    have h₁ : 2 ^ l ≤ 2 ^ K.j₀ := Nat.pow_le_pow_right (by norm_num) hl
    calc Fintype.card s.V ≤ 2 ^ l * N := I.card
      _ ≤ 2 ^ K.j₀ * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul h₁ hN
      _ ≤ 2 * K.Q ^ 42 * (K.Q ^ 15 * 2 ^ K.r) := Nat.mul_le_mul_right _ hK.depth.2.1
      _ = 2 * K.Q ^ 57 * 2 ^ K.r := by ring
      _ ≤ K.Q ^ 60 * 2 ^ K.r := Nat.mul_le_mul_right _ (by linarith [Nat.zero_le (K.Q ^ 57)])
  have hFrameCond := ((hB K hK).1 s.Z s.z 10 I.hCoordFamily I.size hcard (by norm_num)).1
  have hNormBound := (hR K hK s.Z s.w s.a s.a s.y s.y s.e s.e 100 100 s.c s.c hFrameCond I.rep I.rep
    (by norm_num) (by norm_num) (by linarith)).2.2.1
  have preliminary_input_proof := hK.one_le_invLogPow (i := 60) le_rfl
  have h2 : (0 : ℝ) ≤ 2 ^ l := by positivity
  have hmul := mul_le_mul_of_nonneg_left preliminary_input_proof h2
  have hSumLe := I.err
  rw [I.gram] at hNormBound
  linarith [(abs_sub_le_iff.1 hNormBound).1]

end DisjointCopySystem

open DisjointCopySystem in
theorem disjoint_copy_system_of_inputs : DisjointSupportSwaps := by
  intro hM _ hB hR hD A n K hK 𝒜 σ _ _ _ _ Z z w a y hBaseRelation hsize hcard hrep
  let s₀ : admissibleDefect A n := ⟨𝒜, σ, inferInstance, inferInstance, inferInstance, inferInstance,
    Z, z, w, a, y, K.invLogPow 60, 1⟩
  have h₀ : DoublingInvariant K (K.Q ^ 15 * 2 ^ K.r) (weightDist K.S a 0) 0 s₀ :=
    ⟨hBaseRelation, hsize, by simpa using hcard, hrep, by simp [s₀], by simp [s₀], by simp [s₀]⟩
  refine ⟨fun l => (scaledGermValuation K s₀ l).y, fun l => (representativeOrZero K (scaledGermValuation K s₀ l)).1, rfl, fun _ => rfl, ?_⟩
  intro l hl
  exact scaled_bounds_and_centered_norm_le hK hM hB hR le_rfl hl (doubling_invariant_iterate hK hD h₀ l hl)

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open ArithmeticCore.E.InfiniteDepthScaling (scaledCoordWeight map_mem2)
open ArithmeticCore.E (IntegerObservable IsAdapted renameFamily2)
open AuxiliaryTheory MetricCone

private theorem centered_sum_eq_sum_centered {L : Type*} [CompleteValuedLattice L] (u v : Filtration2 L) : u.center2 ⊞₂ v.center2 = (u ⊞₂ v).center2 := by
  rw [Filtration2.center2, Filtration2.center2, Filtration2.center2, Filtration2.box_translate_left, MetricCone.box_comm, Filtration2.box_translate_left, MetricCone.box_comm,
    Filtration2.translate_translate, Filtration2.degree_box, neg_add_rev]

private theorem quadratic_cross_term_bound {a v e s k δ : ℝ} (a0 : 0 ≤ a) (v0 : 0 ≤ v) (e0 : 0 ≤ e) (e1 : e ≤ 1)
    (hK6 : 0 ≤ k)
    (δ0 : 0 ≤ δ) (hVSpec3 : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s)) (hcs : s ≤ e * a) :
    -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have hMulSLe : k * s ≤ k * (e * a) := mul_le_mul_of_nonneg_left hcs hK6
  have h1 : v ^ 2 ≤ (a + k * e) ^ 2 := by nlinarith
  have hAddMulNonneg : 0 ≤ a + k * e := add_nonneg a0 (mul_nonneg hK6 e0)
  have h2 : v ≤ a + k * e := by nlinarith
  have hKELeK : k * e ≤ k := mul_le_of_le_one_right hK6 e1
  have hKSqESqLeKSq : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have hDeltaVLe : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]

theorem upper_length_reduction : upperLengthBoundStatement := by
  intro A C J δ X Y q Λ p x T R k hB hR hk hx hxR hT hΛ hp hIndexJ hδ hdist hb hX hY
  show (k : ℝ) * A.constrainedValue q p T ≤ X + Y + C * R * Real.log (2 * R) +
    J * (k * pairing2 (Filtration2.indicator2 T).center2 x.center2 + (k : ℝ) ^ 2 / 2 + δ * (2 * norm2 x.center2 + k))
  have hX' : -A.localFiltrationValue q Λ (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T) ≤ X := hX
  have hY' : A.localFiltrationValue q Λ x ≤ Y := hY
  have hLogMulDistLe : Real.log q * dist p Λ ≤ J * (norm2 x.center2 + δ) := hdist
  have hb' : Real.log q * (A.bracket2 q).b x Λ + J * norm2 x.center2 ^ 2 - δ * J * norm2 x.center2 ≤
      Real.log q * (A.bracket2 q).b x p := by
    rw [← inner_self]; exact hb
  have hI : A.isFiniteBasic ((k : ℝ≥0) • Filtration2.indicator2 T) := (LocalExpansionData.isFiniteBasic.indicator2 hT).smul _
  have hIR : LocalModels.IsIntegerStep ((k : ℝ≥0) • Filtration2.indicator2 T) R :=
    ((EffectiveMixedShimuraModelForm.BoxAdditivity.isIntegerStep_indicator T).smul k).mono (by simpa using hk)
  have hind : A.localFiltrationValue q p ((k : ℝ≥0) • Filtration2.indicator2 T) = -((k : ℝ) * A.constrainedValue q p T) := by
    rw [hB.ind q p T (k : ℝ≥0) hp, NNReal.coe_natCast]
  have hShiftedValueLe : A.localFiltrationValue q p (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T) ≤
      A.localFiltrationValue q p x + A.localFiltrationValue q p ((k : ℝ≥0) • Filtration2.indicator2 T) + C * R * Real.log (2 * R) :=
    hB.box q p x ((k : ℝ≥0) • Filtration2.indicator2 T) R hp hR hx hI hxR hIR
  have hlip : |A.localFiltrationValue q p (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T) - A.localFiltrationValue q Λ (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T)| ≤
      Real.log q * (norm2 (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T).center2 * dist p Λ) :=
    (hB.distBound2 q p Λ hp hΛ).2.1 _
  have hLipLower := (abs_le.1 hlip).1
  have hxp : A.localFiltrationValue q p x = A.localFiltrationValue q Λ x + Real.log q * ((A.bracket2 q).b x Λ - (A.bracket2 q).b x p) := by
    unfold LocalExpansionData.localFiltrationValue; ring
  have e1 : norm2 (Filtration2.indicator2 T).center2 ≤ 1 := by
    have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass2
    have bounded2 := (EffectiveMixedShimuraModelForm.BoxAdditivity.isIntegerStep_indicator (M := A.M) T).bounded2.norm_le_of_boundedBy
        (Nat.cast_nonneg _) hm.le
    exact (Filtration2.norm_truncation_le hm _).trans (by simpa using bounded2)
  have hV : (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T).center2 = x.center2 ⊞₂ (k : ℝ≥0) • (Filtration2.indicator2 T).center2 := by
    rw [← centered_sum_eq_sum_centered, Filtration2.truncation_smul]
  have hVSpec3 : norm2 (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T).center2 ^ 2 =
      norm2 x.center2 ^ 2 + (k : ℝ) ^ 2 * norm2 (Filtration2.indicator2 T).center2 ^ 2 + 2 *
              ((k : ℝ) * pairing2 (Filtration2.indicator2 T).center2 x.center2) := by
    rw [hV, normOf_box_sq, normOf_smul, inner_smul_right2, inner_comm x.center2, NNReal.coe_natCast, mul_pow]
  have hcs : pairing2 (Filtration2.indicator2 T).center2 x.center2 ≤ norm2 x.center2 * norm2 (Filtration2.indicator2 T).center2 :=
    (le_abs_self _).trans ((abs_inner_le_norm_mul_norm _ _).trans_eq (mul_comm _ _))
  set a := norm2 x.center2
  set v := norm2 (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T).center2
  set e := norm2 (Filtration2.indicator2 T).center2
  set s := pairing2 (Filtration2.indicator2 T).center2 x.center2
  have a0 : 0 ≤ a := normOf_nonneg _
  have v0 : 0 ≤ v := normOf_nonneg _
  have e0 : 0 ≤ e := normOf_nonneg _
  have hK6 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key := quadratic_cross_term_bound a0 v0 e0 e1 hK6 hδ hVSpec3 (by rw [mul_comm]; exact hcs)
  have hScaledKey := mul_le_mul_of_nonneg_left key hIndexJ
  have hScaledDistLe := mul_le_mul_of_nonneg_left hLogMulDistLe v0
  have hValueLe : A.localFiltrationValue q p x ≤ Y - J * a ^ 2 + δ * J * a := by linarith
  have hNegShiftedValueLe : -A.localFiltrationValue q p (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T) ≤ X + v * (J * (a + δ)) := by linarith
  have hCoeffVanish2 : (k : ℝ) * A.constrainedValue q p T ≤
      A.localFiltrationValue q p x - A.localFiltrationValue q p (x ⊞₂ (k : ℝ≥0) • Filtration2.indicator2 T) + C * R * Real.log (2 * R) := by
        linarith
  linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open ArithmeticCore.E.InfiniteDepthScaling (scaledCoordWeight map_mem2)
open ArithmeticCore.E (IntegerObservable IsAdapted renameFamily2)
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone

private theorem modular_action_indicator {A : LocalExpansionData} (g : finiteRenamingGroup) (T : A.M.Sub Unit) :
    A.toEquivariantModel.modularAction g (Filtration2.indicator2 T) = Filtration2.indicator2 (A.actOnSub g T) := by
  refine Filtration2.ext (funext fun a => ?_)
  rw [A.toEquivariantModel.actOn_step]
  simp only [Filtration2.step_indicator]
  split_ifs <;> simp [LocalExpansionData.actOnSub]

private theorem modular_action_centered {A : LocalExpansionData} (g : finiteRenamingGroup) (y : A.M.F) :
    A.toEquivariantModel.modularAction g y.center2 = (A.toEquivariantModel.modularAction g y).center2 := by
  show A.toEquivariantModel.modularAction g (y.translate2 (-y.mean2)) =
    (A.toEquivariantModel.modularAction g y).translate2 (-(A.toEquivariantModel.modularAction g y).mean2)
  rw [A.toEquivariantModel.actOn_shift, A.toEquivariantModel.degree_actOn]

private theorem act_on_sub_inv_cancel {A : LocalExpansionData} (g : finiteRenamingGroup) (S : A.M.Sub Unit) : A.actOnSub g (A.actOnSub g⁻¹ S) = S := by
  simp only [LocalExpansionData.actOnSub]
  rw [← A.act2.mul g g⁻¹ Unit S, mul_inv_cancel, A.act2.one]

theorem local_liouville_inequality_holds : localLiouvilleStatement := by
  intro A C J c coordValue eL eg q Λ p g x x' S K slotDegree hS hK hp hIndexJ hc hx' hU hL hg
  have hm : AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 := A.mass2
  have hSBasic : A.actOnSub g (A.actOnSub g⁻¹ S) = S := act_on_sub_inv_cancel g S
  have hGenerated10 : A.Generated (A.actOnSub g⁻¹ S) := hS.act2 g⁻¹
  have zilber_pink_of_orthogonal_to_both := (slotDegree.lines_mem_family q p S K hS hK).2
  have hSup5 := hU (S ⊔ K) (Or.inl rfl)
  have hInf2 := hU (S ⊓ K) (Or.inr rfl)
  have lK2 := hL K
  have hRestrict8 := hL (A.actOnSub g⁻¹ S)
  have hSlotP := (slotDegree.inv q g p).1 _ hGenerated10
  have hSlotLambda := (slotDegree.inv q g Λ).1 _ hGenerated10
  rw [hSBasic] at hSlotP hSlotLambda
  have hgp : (A.bracket2 q).volume3 (g • p) = 0 := by rw [(A.height_smul_origin_fixed q g p).1]; exact hp
  have t2 := (slotDegree.distBound2 q (g • p) p hgp hp).1 S
  have hUpper20 := (abs_le.1 t2).2
  have e1 : ∀ T : A.M.Sub Unit, pairing2 (Filtration2.indicator2 T).center2 x.center2 = pairing2 (Filtration2.indicator2 T) x - val T * x.mean2 :=
      fun T => by
    rw [Filtration2.inner_truncation hm, Filtration2.degree_indicator]
  have hGramCentered : pairing2 (Filtration2.indicator2 (A.actOnSub g⁻¹ S)).center2 x.center2 = pairing2 (Filtration2.indicator2 S) (g • x) - val S * x.mean2 := by
    rw [← A.toEquivariantModel.inner_actOn g, modular_action_centered, modular_action_centered, modular_action_indicator, hSBasic, Filtration2.inner_truncation hm,
        Filtration2.degree_indicator,
      A.toEquivariantModel.degree_actOn]
    rfl
  have hSupStep := Filtration2.gram_diff_le_of_inf_step_le (le_sup_right : K ≤ S ⊔ K) hc
  have hInfStep := Filtration2.le_gram_diff_of_le_step (inf_le_left : S ⊓ K ≤ S) hx'
  have n1 := inner_sub_le_norm_mul_dist (Filtration2.indicator2 S) x' x
  have hInfInnerDist := inner_sub_le_norm_mul_dist (Filtration2.indicator2 (S ⊓ K)) x x'
  have hActionInnerDist := inner_sub_le_norm_mul_dist (Filtration2.indicator2 S) x (g • x)
  have hIndicatorNormLeOne := AuxiliaryTheory.PrimeCoordinates.GenericFiberSampling.norm_from_zero_bool_indicator_le_one hm S
  have hInfIndicatorNormLeOne := AuxiliaryTheory.PrimeCoordinates.GenericFiberSampling.norm_from_zero_bool_indicator_le_one hm (S ⊓ K)
  have d1 : norm2 (Filtration2.indicator2 S) * dist x' x ≤ dist x x' := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg hIndicatorNormLeOne
  have d2 : norm2 (Filtration2.indicator2 (S ⊓ K)) * dist x x' ≤ dist x x' := mul_le_of_le_one_left dist_nonneg hInfIndicatorNormLeOne
  have d3 : norm2 (Filtration2.indicator2 S) * dist x (g • x) ≤ dist (g • x) x := by
    rw [dist_comm]; exact mul_le_of_le_one_left dist_nonneg hIndicatorNormLeOne
  have hValMomentSumEq : val (S ⊔ K) * x.mean2 + val (S ⊓ K) * x.mean2 = val S * x.mean2 + val K * x.mean2 := by
    rw [← add_mul, ← add_mul, ValuedLattice.val_sup_add_val_inf2]
  have hrel := ValuedLattice.rel_eq_val_sup_sub S K
  have hB : pairing2 (Filtration2.indicator2 (S ⊔ K)).center2 x.center2 + pairing2 (Filtration2.indicator2 (S ⊓ K)).center2 x.center2 - pairing2
      (Filtration2.indicator2 K).center2 x.center2 -
      pairing2 (Filtration2.indicator2 (A.actOnSub g⁻¹ S)).center2 x.center2 ≤
               c * ValuedLattice.rel S K + (dist (g • x) x + 2 * dist x x') := by
    rw [e1, e1, e1, hGramCentered, hrel]
    linarith
  have hJB := mul_le_mul_of_nonneg_left hB hIndexJ
  linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm
open ArithmeticCore.E (IntegerObservable JointLawApproximation HasEntropyCost)
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

private theorem isGeodesicProfile_of_hasEntropyCost {β : Type} [Fintype β] {V : β → IntegerObservable} {w : β → ℝ} {I : Finset CoordSlot}
    (h : HasEntropyCost V w I) : JointLawApproximation V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, total_variation_self])⟩

private theorem threshold_le_combined_weight {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n} (hK : K.Admissible6) {σ : Type} {z : σ → ℝ}
    (hz : ∀ α, K.hXAux ≤ z α) (l : σ × K.C) : K.hXAux ≤ K.shiftedHeight z l := by
  have hI : (l.2.card : ℝ) ≤ K.r := by
    exact_mod_cast (Finset.card_le_univ l.2).trans_eq (Fintype.card_fin _)
  have hoff : 0 ≤ freeCoordinateCost K.x l.2 :=
    mul_nonneg (mul_nonneg zero_le_two hK.xs2.2.2.2.2.2) (sub_nonneg.2 hI)
  exact (hz l.1).trans (le_add_of_nonneg_right hoff)

theorem bounded_product_expansion_exists : BoundedProductExpansionReduction := by
  intro initialInput hStepStage hBaseStage replicate2 A n ι _ _ K dep τ hDerivAux3 hKey6
  obtain ⟨box_approx_restrict, -, -, -, -, -, -, exists_disjoint_box_family, box_approx_extend_shifted_family, -⟩ := ArithmeticCore.E.witt_coordinate_laws
  have additionLawsExistIff := initialInput K dep τ hDerivAux3.num hKey6
  obtain ⟨hInj2, I₁, -, hYAux4⟩ := exists_disjoint_box_family (∅ : Finset CoordSlot) (K.shiftedHeight (budget K dep ∘ Sum.inl))
  obtain ⟨hZeroSum, I₂, hdisj, hFinrank⟩ := exists_disjoint_box_family I₁ (K.shiftedHeight (budget K dep ∘ Sum.inr))
  have hGeodesic := box_approx_extend_shifted_family hInj2 (K.shiftedHeight (budget K dep ∘ Sum.inl)) 0 0 hZeroSum (fun _ _ => 0)
    (K.shiftedHeight (budget K dep ∘ Sum.inr)) (fun _ => 0) I₁ I₂ hFinrank hdisj (by intro b x y h; rfl) hYAux4.1
    (isGeodesicProfile_of_hasEntropyCost hYAux4) (fun _ => le_rfl) (by simp [AuxiliaryTheory.PrimeCoordinates.prob])
  set Z : LayeredIndex K dep × K.C → IntegerObservable := Sum.elim hInj2 hZeroSum ∘ Equiv.sumProdDistrib _ _ _ with hDataZ
  have hBaseRelation : JointLawApproximation Z (K.shiftedHeight (budget K dep)) 0 := by
    have := box_approx_restrict _ _ _ hGeodesic (Equiv.sumProdDistrib (ChainLayerIndex K dep) (IsPlaneNorm dep) K.C).toEmbedding
    convert this using 1
    · funext l ω
      rcases l with ⟨x | x, c⟩ <;> simp [hDataZ]
    · funext l
      rcases l with ⟨x | x, c⟩ <;> rfl
    · simp
  have hLeftGeodesic : JointLawApproximation (Z ∘ Prod.map Sum.inl id) (K.shiftedHeight (budget K dep ∘ Sum.inl)) 0 :=
    box_approx_restrict _ _ _ hBaseRelation ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have hGeodesicFlip : JointLawApproximation (Z ∘ Prod.map (base_proof K dep τ) id) (K.shiftedHeight (budget K dep ∘ base_proof K dep τ)) 0 :=
    box_approx_restrict _ _ _ hBaseRelation ⟨Prod.map (base_proof K dep τ) id, additionLawsExistIff.three_injective.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := hStepStage K hDerivAux3 (Z ∘ Prod.map Sum.inl id) (budget K dep ∘ Sum.inl) (activeLayerWeight K dep τ)
    hLeftGeodesic (fun x => (additionLawsExistIff.size (.inl x)).1) additionLawsExistIff.card.2.1 additionLawsExistIff.sum.1
  obtain ⟨yp, hSubseq, hyp, -⟩ := hStepStage K hDerivAux3 Z (budget K dep) (action2 K dep τ) hBaseRelation
    (fun x => (additionLawsExistIff.size x).1) additionLawsExistIff.card.1 additionLawsExistIff.sum.2.1
  have hSize20 : ∀ α : IsPlaneNorm dep, K.Size2 (IndexIntegrality.int α) ((budget K dep ∘ base_proof K dep τ) α) := fun α => by
    rw [← additionLawsExistIff.kind.2 α]
    exact (additionLawsExistIff.size _).1
  choose Θ hΘ using fun ω => hStepStage K hDerivAux3 (Z ∘ Prod.map (base_proof K dep τ) id) (budget K dep ∘ base_proof K dep τ)
    (exceptionRateNNReal K dep τ ω) hGeodesicFlip hSize20 additionLawsExistIff.card.2.2 (additionLawsExistIff.sum.2.2 ω)
  have ha0 : ∀ x : LayeredIndex K dep × Fin n, x.1 ∉ Set.range Sum.inl → initialWeight2 K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have hInit : K.WittRepresentable Z (K.importedIteratedJumpAckermannBound _) (initialWeight2 K dep τ) y₀ (K.invLogPow 60) 100 1 :=
    hBaseStage K hDerivAux3.num Sum.inl Z _ _ _ _ _ _ hBaseRelation.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  have hcard : Fintype.card (LayeredIndex K dep × K.C) ≤ K.Q ^ 15 * 2 ^ K.r := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ additionLawsExistIff.card.1
  obtain ⟨U, h, hU⟩ := replicate2 K hDerivAux3.num Z (K.shiftedHeight (budget K dep)) (K.importedIteratedJumpAckermannBound _) (initialWeight2 K dep τ) y₀ hBaseRelation
    (threshold_le_combined_weight hDerivAux3.num fun x => (additionLawsExistIff.size x).2) hcard hInit
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    hDisjoint7 := hdisj
    split2 := fun x c => hYAux4.1 (x, c)
    compat3 := fun x c => hFinrank.1 (x, c)
    hCoordFamily := hBaseRelation
    geodesicProfile := hGeodesicFlip
    hInitial2 := hy₀
    initial2 := hInit
    valid4 := ⟨hSubseq, hyp⟩
    nonneg3 := fun ω => (hΘ ω).2.1
    extend4 := fun ω => hBaseStage K hDerivAux3.num (base_proof K dep τ) Z _ _ _ _ _ _ hBaseRelation.1 additionLawsExistIff.three_injective
      additionLawsExistIff.kind.2 (additionLawsExistIff.extendSpec ω).1 (additionLawsExistIff.extendSpec ω).2 (hΘ ω).2.1
    replicate2 := hU }⟩

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end
