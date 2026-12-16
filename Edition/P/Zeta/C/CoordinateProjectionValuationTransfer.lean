/- Reading edition
Transfers a local product expansion to the retained coordinate block of a split
coordinate type. The error scales by the square root of the ratio of total to retained
coordinates. No valuation domination is stated. The names Uniform2, pair2, comap2 and
le_mono_error2 are archive names for the uniformity, pairing, pullback and error
monotonicity steps.
-/

module

public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.Zeta.P.PathApproximationStability
import P.Zeta.A.ActionComparisonCalculus
import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
import P.PrimeCoordinates.A.ApproximateShiftInvarianceOrder
import P.PrimeCoordinates.C.ClosedSubconeAndFixedProjectionEstimates
import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds
import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence
import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
import P.ZeroEstimates.B.BoxSumsOverFlatSubcones

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

section Lemmas

variable {w : ZeroEstimates.Setup2} {σ : Type} [Fintype σ] [DecidableEq σ] {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ']
  [Fintype σ''] [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ)

omit [Fintype σ] [DecidableEq σ] in
private theorem exists_nondegenerate_right_extension {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : SampleDomain → Box fun a : σ' => q (d (Sum.inl a))} (hX : Uniform2 X) :
    ∃ U : SampleDomain → Box (fun b : σ'' => q (d (Sum.inr b))), Uniform2 (pair2 X U) := by
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  obtain ⟨U, hU, hind⟩ := exists_nondegenerate_indep (Box fun b : σ'' => q (d (Sum.inr b))) hX.1
  exact ⟨U, nondegenerate_pair_iff.2 ⟨hX, hU, hind.symm⟩⟩

private theorem controlled_approx_left_projection {q : σ → ℕ} [∀ α, NeZero (q α)] {y y' : StructuralData w (Box q)} {e : ℝ}
    (h : ControlledApprox y y' e) : ControlledApprox (projectLeftFamily d y) (projectLeftFamily d y') e := by
  intro X hX
  obtain ⟨U, hU⟩ := exists_nondegenerate_right_extension d hX
  have hV : Uniform2 fun o => mergeSplitBox d (pair2 X U o) := nondegenerate_comp_balanced (merge_split_box_balanced d) _ hU
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  show dist ((push _).Y X) ((push _).Y X) ≤ e
  rw [push_apply_of_nondegenerate_pair _ X U hU, push_apply_of_nondegenerate_pair _ X U hU]
  exact (ForwardStep.dist_stabilizerProj_le _ _ _).trans (h _ hV)

private theorem left_projection_stack_eval {q : σ → ℕ} [∀ α, NeZero (q α)] (F : ∀ α, StructuralData w (ZMod (q α)))
    (X : SampleDomain → Box fun a : σ' => q (d (Sum.inl a))) (hX : Uniform2 X) :
    (projectLeftFamily d (StructuralData.stack F)).Y X = (StructuralData.stack fun a => F (d (Sum.inl a))).Y X := by
  obtain ⟨U, hU⟩ := exists_nondegenerate_right_extension d hX
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  have hPairNondeg := nondegenerate_pair_iff.1 hU
  set V : SampleDomain → Box q := fun o => mergeSplitBox d (pair2 X U o) with hVDef
  have hV : Uniform2 V := nondegenerate_comp_balanced (merge_split_box_balanced d) _ hU
  obtain ⟨hCoordNondeg, hFamilyIndep⟩ := nondegenerate_family_iff.1 (show Uniform2 fun ω α => V ω α from hV)
  have hLeftCoordEqX : ∀ a, (fun o => V o (d (Sum.inl a))) = fun o => X o a := by
    intro a; funext o; simp [hVDef, mergeSplitBox, pair2]
  have hRightCoordEqU : ∀ b, (fun o => V o (d (Sum.inr b))) = fun o => U o b := by
    intro b; funext o; simp [hVDef, mergeSplitBox, pair2]
  set x : σ → w.A.M.F := fun α => (F α).Y fun o => V o α with hxDef
  have hPolarAndFixed : ∀ α, InFixedPolar (x α) ∧ Invariant2 (fun o => V o α) (x α) := fun α =>
    ⟨polar_of_mean_zero_of_dimensionProduct w.A.prod ((F α).mean _ (hCoordNondeg α)), (F α).fix _ (hCoordNondeg α)⟩
  obtain ⟨K, hK, hxK, hKN⟩ := exists_flatSubcone_of_indep hFamilyIndep hPolarAndFixed
  let eK : σ' ↪ σ := ⟨fun a => d (Sum.inl a), fun a b h => Sum.inl_injective (d.injective h)⟩
  let rightEmbedding : σ'' ↪ σ := ⟨fun b => d (Sum.inr b), fun a b h => Sum.inr_injective (d.injective h)⟩
  have huniv : (Finset.univ : Finset σ) = Finset.univ.map eK ∪ Finset.univ.map rightEmbedding := by
    ext α
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_map, true_and, true_iff]
    obtain ⟨i, rfl⟩ := d.surjective α
    rcases i with a | b
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨b, rfl⟩
  have hdisj : Disjoint (Finset.univ.map eK) (Finset.univ.map rightEmbedding) := by
    rw [Finset.disjoint_left]
    intro α ha hb
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at ha hb
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, hb⟩ := hb
    exact Sum.inr_ne_inl (d.injective hb)
  have hsplit : coneSum Finset.univ x =
      coneSum Finset.univ (fun a => x (d (Sum.inl a))) ⊞₂ coneSum Finset.univ (fun b => x (d (Sum.inr b))) := by
    rw [huniv, boxSum_union hK hdisj (fun i _ => hxK i), boxSum_map hK eK _ (fun i _ => hxK i),
      boxSum_map hK rightEmbedding _ (fun i _ => hxK i)]
    rfl
  have hA : ∀ a, x (d (Sum.inl a)) = (F (d (Sum.inl a))).Y fun o => X o a := by
    intro a; simp only [hxDef]; rw [hLeftCoordEqX a]
  have hB : ∀ b, x (d (Sum.inr b)) = (F (d (Sum.inr b))).Y fun o => U o b := by
    intro b; simp only [hxDef]; rw [hRightCoordEqU b]
  have hLeftSumFixed : Invariant2 X (coneSum Finset.univ fun a => x (d (Sum.inl a))) := by
    refine (stabilizer_fixed_closed_subcone X).1.coneSum fun a _ => ?_
    have hu : Uniform2 fun o => X o a := by have := hCoordNondeg (d (Sum.inl a)); rwa [hLeftCoordEqX a] at this
    rw [hA a]
    exact Invariant2.mono ((F _).fix _ hu) (fun ω ω' he => by simp only [he])
  have hRightSumFixed : Invariant2 U (coneSum Finset.univ fun b => x (d (Sum.inr b))) := by
    refine (stabilizer_fixed_closed_subcone U).1.coneSum fun b _ => ?_
    have hu : Uniform2 fun o => U o b := by have := hCoordNondeg (d (Sum.inr b)); rwa [hRightCoordEqU b] at this
    rw [hB b]
    exact Invariant2.mono ((F _).fix _ hu) (fun ω ω' he => by simp only [he])
  have hNB : InFixedPolar (coneSum Finset.univ fun b => x (d (Sum.inr b))) :=
    hKN _ (boxSum_mem hK _ fun b _ => hxK _)
  have hYEqBoxSum : (projectLeftFamily d (StructuralData.stack F)).Y X = stabilizerProj X (coneSum Finset.univ x) := by
    show (push _).Y X = _
    rw [push_apply_of_nondegenerate_pair _ X U hU]
    rfl
  rw [hYEqBoxSum, hsplit, box_comm, proj_box_eq_of_indep hPairNondeg.2.2.symm (fun ω ω' he => he) hNB hRightSumFixed hLeftSumFixed,
    TowerApproximation.stabilizer_proj_eq_of_fixed hLeftSumFixed]
  show _ = coneSum Finset.univ _
  exact finsetBoxSum_congr fun a _ => hA a

private theorem le_left_projection_stack {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] (F : ∀ α, StructuralData w (ZMod (Q α)))
    {y : StructuralData w (Box q)} {δ : ℝ} (h : Le liftAdd (StructuralData.stack F) y δ) :
    Le liftAdd (StructuralData.stack fun a => F (d (Sum.inl a))) (projectLeftFamily d y) δ := by
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  have : Nonempty (Box fun b : σ'' => Q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  let boxEquiv : (Box fun a : σ' => Q (d (Sum.inl a))) × (Box fun b : σ'' => Q (d (Sum.inr b))) ≃ Box Q :=
    { toFun := mergeSplitBox d
      invFun := fun V => (fun a => V (d (Sum.inl a)), fun b => V (d (Sum.inr b)))
      left_inv := fun p => by
        ext a
        · simp [mergeSplitBox]
        · simp [mergeSplitBox]
      right_inv := fun V => by
        funext α
        obtain ⟨i, rfl⟩ := d.surjective α
        rcases i with a | b <;> simp [mergeSplitBox] }
  have h1 := le_comap_right h (merge_split_box_balanced d (q := q))
  have h2 := le_comap_equiv_left h1 boxEquiv
  have hb : ∀ r : Box fun a : σ' => q (d (Sum.inl a)),
      Function.Bijective fun a : Box (fun a : σ' => Q (d (Sum.inl a))) => liftAdd a r := by
    intro r
    refine ⟨fun a b hab => ?_, fun c => ⟨fun α => c α - ((r α).val : ZMod _), ?_⟩⟩
    · funext α
      have := congrFun hab α
      simpa [liftAdd] using this
    · funext α
      simp [liftAdd]
  have h3 := le_push_both (actPair := liftAdd) hb (fun p r => by
    funext a
    simp [boxEquiv, mergeSplitBox, liftAdd]) h2
  have hn : ControlledApprox (push (comap2 boxEquiv (TransferCertificate.uniform_fibers_equiv boxEquiv) (StructuralData.stack F))) (StructuralData.stack fun a => F (d (Sum.inl a))) 0 := by
    intro X hX
    rw [show (push (comap2 boxEquiv (TransferCertificate.uniform_fibers_equiv boxEquiv) (StructuralData.stack F))).Y X = (projectLeftFamily d (StructuralData.stack F)).Y X from rfl,
      left_projection_stack_eval d F X hX, dist_self]
  have h4 := le_of_close_left h3 hn
  rw [mul_zero, add_zero] at h4
  exact h4

private theorem le_left_projection_of_all_extensions {sc : InfiniteDepthScaling} {p : σ → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {y : StructuralData w (Box q)} {δ : ℝ} (Q : σ → ℕ) [∀ α, NeZero (Q α)]
    (hRightNonempty : ∀ b, Nonempty (w.VanishingWeights sc (Q (d (Sum.inr b))) (p (d (Sum.inr b)))))
    (hA : ∀ J : ∀ α, w.VanishingWeights sc (Q α) (p α), Le liftAdd (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) y δ)
    (leftModulus : σ' → ℕ) [∀ a, NeZero (leftModulus a)] (hQ : ∀ a, Q (d (Sum.inl a)) = leftModulus a)
    (J' : ∀ a, w.VanishingWeights sc (leftModulus a) (p (d (Sum.inl a)))) :
    Le liftAdd (StructuralData.stack fun a => (J' a).toRationalApproximantFamily.toStructuralData) (projectLeftFamily d y) δ := by
  obtain rfl : (fun a => Q (d (Sum.inl a))) = leftModulus := funext hQ
  let G : ∀ i : σ' ⊕ σ'', w.VanishingWeights sc (Q (d i)) (p (d i)) := fun i => match i with
    | Sum.inl a => J' a
    | Sum.inr b => Classical.choice (hRightNonempty b)
  let J := Equiv.piCongrLeft (fun α => w.VanishingWeights sc (Q α) (p α)) d G
  have hJLeft : ∀ a, J (d (Sum.inl a)) = J' a := fun a => Equiv.piCongrLeft_apply_apply _ _ _ _
  have h := le_left_projection_stack d (fun α => (J α).toRationalApproximantFamily.toStructuralData) (hA J)
  simp only [hJLeft] at h
  exact h

private theorem exists_nat_mul_pow_le_log_mem_interval {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) {q : ℕ} (hq : 0 < q) {lo U : ℝ}
    (hLogQLeU2 : Real.log q + 30 * Real.log T ≤ U) (hlo : lo + 30 * Real.log T ≤ U) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * T ^ 10 ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ U := by
  have hTPos4 : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  have hQRealPos : (0 : ℝ) < q := by exact_mod_cast hq
  have hOneLeQ : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hTPos4]
    have : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have h3 : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    exact le_trans this (le_trans (by norm_num : (3 : ℝ) ≤ 10) (h3.trans hT))
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hOneLeQ
  have haq : (q : ℝ) * T ^ 10 = Real.exp (Real.log q + 10 * Real.log T) := by
    rw [Real.exp_add, Real.exp_log hQRealPos, show (10 : ℝ) * Real.log T = ((10 : ℕ) : ℝ) * Real.log T by norm_num,
      Real.exp_nat_mul, Real.exp_log hTPos4]
  have hTwoLeExpTwentyLogT : (2 : ℝ) ≤ Real.exp (20 * Real.log T) := by
    have := Real.add_one_le_exp (20 * Real.log T)
    linarith
  have hTwoLeExpThirtyLogT : (2 : ℝ) ≤ Real.exp (30 * Real.log T) := by
    have := Real.add_one_le_exp (30 * Real.log T)
    linarith
  set M : ℝ := max ((q : ℝ) * T ^ 10) (Real.exp lo) with hM
  have hMPos : 0 < M := lt_of_lt_of_le (Real.exp_pos lo) (le_max_right _ _)
  have hQPowAddOneLeExpU : (q : ℝ) * T ^ 10 + 1 ≤ Real.exp U := by
    have h1 : (1 : ℝ) ≤ (q : ℝ) * T ^ 10 := by
      have : (1 : ℝ) ≤ T ^ 10 := one_le_pow₀ (le_trans (by norm_num : (1 : ℝ) ≤ 10) ((le_self_pow₀ (by norm_num) (by norm_num)).trans hT))
      nlinarith
    have h2 : (q : ℝ) * T ^ 10 * Real.exp (20 * Real.log T) ≤ Real.exp U := by
      rw [haq, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    nlinarith
  have hb1 : Real.exp lo + 1 ≤ Real.exp U := by
    have h1 : Real.exp lo ≤ Real.exp (U - 30 * Real.log T) := Real.exp_le_exp.2 (by linarith)
    have h2 : (1 : ℝ) ≤ Real.exp (U - 30 * Real.log T) := Real.one_le_exp (by linarith)
    have h3 : Real.exp (U - 30 * Real.log T) * Real.exp (30 * Real.log T) = Real.exp U := by
      rw [← Real.exp_add]; ring_nf
    nlinarith
  have hM1 : M + 1 ≤ Real.exp U := by
    rcases max_cases ((q : ℝ) * T ^ 10) (Real.exp lo) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [hM, h] <;> assumption
  refine ⟨⌈M⌉₊, Nat.ceil_pos.2 hMPos, (le_max_left _ _).trans (Nat.le_ceil M), ?_, ?_⟩
  · have hc : Real.exp lo ≤ (⌈M⌉₊ : ℝ) := (le_max_right _ _).trans (Nat.le_ceil M)
    rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos lo) hc)]
    exact hc
  · have hc0 : (0 : ℝ) < ⌈M⌉₊ := by exact_mod_cast Nat.ceil_pos.2 hMPos
    rw [Real.log_le_iff_le_exp hc0]
    exact (Nat.ceil_lt_add_one hMPos.le).le.trans hM1

omit [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] in
private theorem exists_moduli_extending_prescribed_values {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) {q : σ → ℕ} [∀ α, NeZero (q α)] {lo U : ℝ}
    (hLogQLeU2 : ∀ α, Real.log (q α) + 30 * Real.log T ≤ U) (hlo : lo + 30 * Real.log T ≤ U) (leftModulus : σ' → ℕ)
    (hProdNeZero3 : ∀ a, 0 < leftModulus a)
    (hLeftBounds : ∀ a, (q (d (Sum.inl a)) : ℝ) * T ^ 10 ≤ leftModulus a ∧ lo ≤ Real.log (leftModulus a) ∧ Real.log (leftModulus a) ≤ U) :
    ∃ Q : σ → ℕ, (∀ α, 0 < Q α) ∧ (∀ a, Q (d (Sum.inl a)) = leftModulus a) ∧
      ∀ α, (q α : ℝ) * T ^ 10 ≤ Q α ∧ lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U := by
  choose rightModulus hQAux using fun b : σ'' =>
    exists_nat_mul_pow_le_log_mem_interval hT (Nat.pos_of_neZero (q (d (Sum.inr b)))) (hLogQLeU2 (d (Sum.inr b))) hlo
  refine ⟨fun α => Sum.elim leftModulus rightModulus (d.symm α), fun α => ?_, fun a => by simp, fun α => ?_⟩
  · obtain ⟨i, rfl⟩ := d.surjective α
    rcases i with a | b
    · simpa using hProdNeZero3 a
    · simpa using (hQAux b).1
  · obtain ⟨i, rfl⟩ := d.surjective α
    rcases i with a | b
    · simpa using hLeftBounds a
    · simpa using (hQAux b).2

private theorem mul_sqrt_le_rescaled_add_error {a b e : ℝ} (_ha : 0 ≤ a) (hb : 0 < b) (he : 0 ≤ e) (x : ℝ) :
    x * Real.sqrt a ≤ (x * Real.sqrt (a / b) + e) * Real.sqrt b := by
  have hSqrtBPos : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have h : Real.sqrt (a / b) * Real.sqrt b = Real.sqrt a := by
    rw [Real.sqrt_div' a hb.le, div_mul_cancel₀ _ hSqrtBPos.ne']
  have : (x * Real.sqrt (a / b) + e) * Real.sqrt b = x * Real.sqrt a + e * Real.sqrt b := by
    rw [add_mul, mul_assoc, h]
  rw [this]
  have : 0 ≤ e * Real.sqrt b := mul_nonneg he hSqrtBPos.le
  linarith

end Lemmas

theorem exists_left_projection_transfer : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → WeightSystem} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ deltaR : ℝ}
    {σ' σ'' : Type} [Fintype σ'] [DecidableEq σ'] [Fintype σ''] [DecidableEq σ''] (d : σ' ⊕ σ'' ≃ σ),
    PrimePowerApproximation.isAdmissible2 sc → sc.e ≤ (sc.T ^ c)⁻¹ → HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).withinBounds m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → TransferCertificate.ApproxRegime S S₁ deltaR → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    0 < Fintype.card σ' →
    ∀ s : HasLocalProductExpansion w sc h η P q D R o ε,
      ∃ s' : HasLocalProductExpansion w sc h η (fun a => P (d (Sum.inl a))) (fun a => q (d (Sum.inl a))) (D + S₁ ^ 6 * Real.log S)
          (R + deltaR) (o + 2 * deltaR) (ε * Real.sqrt (Fintype.card σ / Fintype.card σ') + o₁ sc),
        s'.y = projectLeftFamily d s.y ∧ ∀ δ : ℝ, PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η P) s.y lo U δ →
          PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η fun a => P (d (Sum.inl a))) s'.y lo (U - 10 * Real.log sc.T)
            (δ * Real.sqrt (Fintype.card σ / Fintype.card σ') + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ deltaR σ' σ'' _ _ _ _ d hT _ hSup hP _ _ _ _ hr hR _
    hD hLogQLeU2 hLoLePrime _ _ hσ' s
  have hlo : lo + 30 * Real.log sc.T ≤ U := by simpa using hLoLePrime
  have : Nonempty (Box fun b : σ'' => q (d (Sum.inr b))) := ⟨fun _ => 0⟩
  have hTPos4 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have hL : 0 ≤ Real.log sc.T :=
    Real.log_nonneg (le_trans (one_le_pow₀ (by norm_num)) hT.1)
  have ho : 0 ≤ o₁ sc := Real.rpow_nonneg hTPos4.le _
  have hCardSigmaPrimePos : (0 : ℝ) < Fintype.card σ' := by exact_mod_cast hσ'
  have hCardSigmaNonneg : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hS₁ : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) hr.hBase3
  have hS : (0 : ℝ) ≤ S := le_trans (by norm_num) hr.hHundredLe7
  refine ⟨⟨fun a => s.ζ (d (Sum.inl a)), fun a => s.good (d (Sum.inl a)), projectLeftFamily d s.y, ?_, ?_⟩, rfl, ?_⟩
  · have hR' : R ≤ S₁ := by linarith
    have hD' : D ≤ S / 10 ^ 9 :=
      hD.trans (div_le_div_of_nonneg_left hS (by norm_num) (by norm_num))
    exact pathApprox_push hr hR' hD' (pathApprox_comap _ s.rat)
  · intro X hX
    have h1 := controlled_approx_left_projection d s.controlled_approx_of_same_point X hX
    rw [left_projection_stack_eval d (fun α => (s.ζ α).toStructuralData) X hX] at h1
    exact h1.trans (mul_sqrt_le_rescaled_add_error hCardSigmaNonneg hCardSigmaPrimePos ho ε)
  · intro δ hA Q' _ hQ' hLeftLogBounds J'
    obtain ⟨Q, hQNonneg, hLeftBounds, hQ⟩ := exists_moduli_extending_prescribed_values d hT.1 hLogQLeU2 hlo Q' (fun a => Nat.pos_of_neZero (Q' a))
      (fun a => ⟨hQ' a, (hLeftLogBounds a).1, (hLeftLogBounds a).2.trans (by linarith)⟩)
    have : ∀ α, NeZero (Q α) := fun α => ⟨(hQNonneg α).ne'⟩
    have hRightNonempty : ∀ b, Nonempty (w.VanishingWeights sc (Q (d (Sum.inr b))) (boundedStepFamily h η P (d (Sum.inr b)))) := fun b =>
      (hSup _ (hP (d (Sum.inr b)))).1 _ (hQ _).2.1 ((hQ _).2.2.trans (by linarith))
    have hA' : ∀ J : ∀ α, w.VanishingWeights sc (Q α) (boundedStepFamily h η P α),
        Le liftAdd (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) s.y (δ * Real.sqrt (Fintype.card σ)) :=
      fun J => hA Q (fun α => (hQ α).1) (fun α => (hQ α).2) J
    exact le_mono_error2 (le_left_projection_of_all_extensions d Q hRightNonempty hA' Q' hLeftBounds J') (mul_sqrt_le_rescaled_add_error hCardSigmaNonneg hCardSigmaPrimePos ho δ)

end ZetaTheory.WeightedStepFiberCompatibility
