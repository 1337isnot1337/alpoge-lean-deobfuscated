/- Reading edition
Develops forward step tools, including weight splitting, box parameter monotonicity, a
budget summation inequality, input copying maps, and a box construction for flagged
consistency products under linear approach bounds.
-/

module
public import P.Auxiliary.T.TwoStageTransferFromNextLevel
public import P.Auxiliary.F.FamilySizeWithAdviceClosure
public import P.Auxiliary.P.ProductWeightCutsAndKernelRestrictionPart2
import P.Auxiliary.B.BoxTensorLayoutAndSizeBounds

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.ForwardStep
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord)
open Fintype (card)
noncomputable section

lemma weight_prod_eq_sum_weights {A B : Type} [Fintype A] [Fintype B] (a : A × B → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [wt, Finset.card_filter]
  exact Fintype.sum_prod_type _

lemma box_mono_of_depth_eq [Val] {T : ℕ} {ι : Type} [Fintype ι] {Frame2 : Frame} {h i : ℕ} {p q : BoxBudget} {f : (BinaryVector T → ι → F) → LaurentPoly}
    (H : Box Frame2 h i p f) (e : p.f670928 = q.f670928) (h1 : p.cm ≤ q.cm) (h2 : p.s ≤ q.s) (h3 : p.α ≤ q.α) (h4 : p.S ≤ q.S) :
    Box Frame2 h i q f := by
  obtain ⟨S, _, B, hS, hB, hn, hr⟩ := H
  refine ⟨S, inferInstance, B, hS.trans h4, hasFamilySizeWithAdvice.mono hB h2 h3 fun _ _ => rfl, fun x => ⟨(hn x).1.trans
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ h1)), e ▸ (hn x).2⟩, fun c hc => ?_⟩
  rw [← e]
  exact hr c (by have := Nat.mul_le_mul_right (2 ^ T) h1; omega)

lemma sum_bound_of_activity_and_flags {PortIndex : Type} [Fintype PortIndex] {b : PortIndex → ℝ} {act fl : PortIndex → ℕ} {S : ℝ} {N w x σ bigN Δ ν : ℕ}
    (hb : ∀ t, b t ≤ 2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t) (hact : 64 * bigN ≤ ∑ t, act t)
    (hfl : ∑ t, fl t ≤ 4 * σ) (hσ : 8 * (x + 2) * σ ≤ bigN) (hCardLe50 : card PortIndex * N ≤ bigN) (hΔ : Δ ≤ bigN * w)
    (hν : ν ≤ bigN * w) : ∑ t, b t ≤ 2 * (card PortIndex * S - Δ - ν) := by
  have hActSumLowerReal : (64 * bigN : ℝ) ≤ ∑ t, (act t : ℝ) := by exact_mod_cast hact
  have hFlSumUpperReal : ∑ t, (fl t : ℝ) ≤ 4 * σ := by exact_mod_cast hfl
  have hσ' : (8 * (x + 2) * σ : ℝ) ≤ bigN := by exact_mod_cast hσ
  have hPortCard : (card PortIndex * N : ℝ) ≤ bigN := by exact_mod_cast hCardLe50
  have hDeltaUpperReal : (Δ : ℝ) ≤ bigN * w := by exact_mod_cast hΔ
  have hν' : (ν : ℝ) ≤ bigN * w := by exact_mod_cast hν
  have hw : (0 : ℝ) ≤ w := by positivity
  have e : ∑ t, (2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t : ℝ) =
      card PortIndex * (2 * S + 9 * N * w) - w / 4 * ∑ t, (act t : ℝ) + 2 * (x + 2) * w * ∑ t, (fl t : ℝ) := by
    rw [Finset.sum_congr rfl fun t _ => show (2 * S + 9 * N * w - act t * w / 4 + 2 * (x + 2) * w * fl t : ℝ) =
      (2 * S + 9 * N * w) - w / 4 * act t + 2 * (x + 2) * w * fl t by ring, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, ← Finset.mul_sum, Finset.card_univ, nsmul_eq_mul]
  have h1 := (Finset.sum_le_sum fun t _ => hb t).trans e.le
  nlinarith [mul_le_mul_of_nonneg_left hActSumLowerReal hw, mul_le_mul_of_nonneg_left hFlSumUpperReal (by positivity : (0 : ℝ) ≤ 2 * (x + 2) * w),
    mul_le_mul_of_nonneg_right hσ' hw, mul_le_mul_of_nonneg_right hPortCard hw]

variable {T : ℕ} {Q X A₁ A₂ Y : Type}

def reassocAssignment (z : X → F) (a : A₁ ⊕ A₂ → F) : (X ⊕ A₁) ⊕ A₂ → F :=
  Sum.elim (Sum.elim z fun j => a (.inl j)) fun j => a (.inr j)
def copyInputIndex (e : Q → X → Y) (q : Q) : (X ⊕ A₁) ⊕ A₂ → Y ⊕ Q × (A₁ ⊕ A₂) :=
  Sum.elim (Sum.elim (fun v => .inl (e q v)) fun j => .inr (q, .inl j)) fun j => .inr (q, .inr j)
lemma copy_input_eq_interval_model (e : Q → X → Y) (q : Q) (y : Y → F) (u : Q × (A₁ ⊕ A₂) → F) :
    (fun v => Sum.elim y u (copyInputIndex e q v)) = reassocAssignment (fun v => y (e q v)) fun j => u (q, j) := by
  funext v; rcases v with (v | j) | j <;> rfl

lemma sum_reindex_curried_copies {A : Type} [Fintype Q] [Fintype A] (f : (BinaryVector T × Q → A → F) → LaurentPoly) :
    ∑ u : BinaryVector T → Q × A → F, f (fun t j => u t.1 (t.2, j)) = ∑ y, f y :=
  Fintype.sum_equiv ⟨fun u t j => u t.1 (t.2, j), fun y g p => y (g, p.1) p.2, fun _ => rfl, fun _ => rfl⟩ _ _
    fun _ => rfl

def Control {PortIndex A TriBits : Type} [Fintype PortIndex] [Fintype TriBits] (fl : Bool × Bool → TriBits → A) (σ : ℕ) (y : PortIndex → A → F) : Prop :=
  ∀ c, ∑ t, wt (fun j => y t (fl c j)) ≤ σ

lemma bounded_flag_product_size_with_advice [Val] [Fintype Q] {TriBits : Type} [Fintype TriBits] {s : ℕ} {paddedTensor : ((X ⊕ A₁) ⊕ A₂ → F) → LaurentPoly} (h : hasSizeBound s paddedTensor)
    (e : Q → X → Y) (fl : Bool × Bool → TriBits → A₁ ⊕ A₂) (σ : ℕ) (hT : card (Q × TriBits) ≤ 2 ^ T) :
    hasSizeWithAdvice (4 * (10 ^ 5 * (card (Q × TriBits) + (T + 1) ^ 2)) + card Q * s) 0
      fun x : BinaryVector T → Y ⊕ Q × (A₁ ⊕ A₂) → F => indicator2 (Control fl σ fun (t : BinaryVector T × Q) j => x t.1 (.inr (t.2, j))) *
        ∏ t : BinaryVector T × Q, paddedTensor fun v => x t.1 (copyInputIndex e t.2 v) := by
  have hb : hasFamilySizeWithAdvice (card (Bool × Bool) * (10 ^ 5 * (card (Q × TriBits) + (T + 1) ^ 2))) (card (Bool × Bool) * 0)
      fun (_ : Unit) (x : BinaryVector T → Y ⊕ Q × (A₁ ⊕ A₂) → F) =>
        ∏ c : Bool × Bool, indicator2 (∑ g, wt (fun k : Q × TriBits => x g (.inr (k.1, fl c k.2))) ≤ σ) :=
    hasFamilySizeWithAdvice.abelianProd fun c => hasFamilySizeWithAdvice.of_dist_le2 (weight_sum_le_local (fun _ => ⟨_, id, fun _ => rfl⟩) σ hT)
  have hl : hasFamilySizeWithAdvice (card Q * s) 0 fun (_ : Unit) (x : BinaryVector T → Y ⊕ Q × (A₁ ⊕ A₂) → F) =>
      ∏ g, ∏ q, paddedTensor fun v => x g (copyInputIndex e q v) := hasFamilySizeWithAdvice.compare_of_coordinate_dependence (prod_uniform fun q => reindex_vars h (copyInputIndex e q))
  refine hasFamilySizeWithAdvice.mono (hb.mul hl) (by simp) (by simp) fun _ x => ?_
  rw [Control, ← prod_boolIndicator (K := LaurentPoly)]
  congr 1
  · refine Finset.prod_congr rfl fun c _ => bool_indicator_congr (K := LaurentPoly) ?_
    simp only [Fintype.sum_prod_type, weight_prod_eq_sum_weights]
  · exact (Fintype.prod_prod_type fun t : BinaryVector T × Q => paddedTensor fun v => x t.1 (copyInputIndex e t.2 v)).symm

lemma pair_indicator_mul_eq_prod_copies [Fintype Q] {J CodeBit Kv S : Type} (z : BinaryVector T → Q × J × ((Bool ⊕ CodeBit) ⊕ Kv) → F) (a b : BinaryVector T → Q × S → F) :
    flaggedConsistencyProduct z * indicator2 (a = b) = ∏ t, pairConsistencyIndicator (fun j => copyInput (join2 z a b) t (.inl j)) *
      indicator2 (∀ j, copyInput (join2 z a b) t (.inr (false, j)) = copyInput (join2 z a b) t (.inr (true, j))) := by
  simp only [flaggedConsistencyProduct, copyInput, join2, copyIndex, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, Bool.cond_false,
    Bool.cond_true, Finset.prod_mul_distrib, Fintype.prod_prod_type, prod_boolIndicator]
  congr 1
  exact bool_indicator_congr ⟨fun h _ _ => congrFun (congrFun h _) _, fun h => funext fun g => funext fun x => h (g, x.1) x.2⟩

private lemma boolIndicator_varsInRange (P : Prop) {lo hi : ℕ} : VarsInRange lo hi (indicator2 P : LaurentPoly) := by
  unfold indicator2; split_ifs
  · simpa using VarsInRange.intCast2 (lo := lo) (hi := hi) 1
  · exact VarsInRange.topPath

theorem pair_consistency_forward_step [Val] {Frame2 : Frame} {h i x w s C E N k τ W σ m : ℕ} {p : GadgetParams} {p' : BoxBudget}
    (HI : HasTwoStageTransfer Frame2.D i p x w s C) (hF : Frame2.Flat i (i + 3) h) (Q J CodeBit : Type) [Fintype Q] [Fintype J] [Fintype CodeBit]
    (hQ : card Q ≤ W) (hIndexJ : card J ≤ N) (hN : N ≤ 2 ^ k) (hK : card CodeBit ≤ τ) (hk : 2 * k ≤ τ) (hC : C ≤ E)
    (hE : 1 ≤ E) (hw : E * (τ + 1) ≤ w) (hT : W * (E * N) ≤ 2 ^ T) (hp : p.AdmissibleScale h (2 ^ T * W * (E * N)) σ)
    (hσ : 8 * (x + 2) * σ ≤ 2 ^ T * W * N) (hΔ : Frame2.Δ ≤ 2 ^ T * W * N * w)
    (hm : W * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) ≤ m)
    (restrictSelectorSlots : ∀ (J' : Type) [Fintype J'], card J' ≤ 100 * (x + 2) ^ 2 * N →
      ∃ Good : (BinaryVector T × Q × J' → F) → Prop, (∀ S, wt S ≤ 64 * N * W * 2 ^ T → Good S) ∧
        Box Frame2 h (i + 3) p' fun y : BinaryVector T → Q × J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w) → F =>
          indicator2 (Good fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true))) * flaggedConsistencyProduct y) :
    Box Frame2 h i (⟨3, m + W * (E * N * w), 4 * (10 ^ 5 * (W * (E * N) + (T + 1) ^ 2)) + W * (E * N * (s + w)) +
      W * (E * N * w), 0, W * (N * (x * w))⟩ + p') (flaggedConsistencyProduct (T := T) (Q := Q) (J := J) (CodeBit := CodeBit) (Kv := BlockCoordinate x w)) := by
  obtain ⟨A₁, A₂, J', TriBits, planeNorm, _, _, _, _, _, F₁, paddedTensor, r, f₁, f₂, nm, hA, hJ', hFAux, hWeightBound, hTrans, hLc, hr, hFirstIdentity, E2, hnm, hEstimate⟩ :=
    HI J CodeBit N k τ hIndexJ hN hK hk (le_trans (Nat.mul_le_mul_right _ hC) hw)
  obtain ⟨Good, hBWitness, hB⟩ := restrictSelectorSlots J' hJ'
  choose branchSize hChoiceSpec4 hbb' using hEstimate
  have hBinaryVectorCard : card (BinaryVector T) = 2 ^ T := by simp
  have hCardQMulCardSum : card Q * (card A₁ + card A₂) ≤ W * (E * N * w) :=
    Nat.mul_le_mul hQ (hA.trans (by gcongr))
  have hCardQMulSize : card Q * (C * N * (s + w)) ≤ W * (E * N * (s + w)) := Nat.mul_le_mul hQ (by gcongr)
  have cF : card Q * card TriBits ≤ W * (E * N) := Nat.mul_le_mul hQ (hFAux.trans (by gcongr))
  have hm' : W * (E * N * (s + w)) ≤ m :=
    (Nat.mul_le_mul_left W (by omega : E * N * (s + w) ≤ E * N * w + E * N * (s + w) + E * N * (p.m + 2))).trans hm
  let fl : Bool × Bool → TriBits → A₁ ⊕ A₂ := fun c j => cond c.1 (.inr (f₂ c.2 j)) (.inl (f₁ c.2 j))
  have hTransEstimate := bounded_flag_product_size_with_advice (T := T) hTrans (copyIndex (Q := Q) (Λ := J × ((Bool ⊕ CodeBit) ⊕ BlockCoordinate x w)) (S := J × BlockCoordinate x w)) fl σ
    (by rw [Fintype.card_prod]; exact cF.trans hT)
  have hr' : ∀ levelStepCount : Q × J' × ((Bool ⊕ Fin (τ + C)) ⊕ Fin w), Comp.DependsOnOneCoord
      fun v : ((Q × J × ((Bool ⊕ CodeBit) ⊕ BlockCoordinate x w) ⊕ Bool × Q × J × BlockCoordinate x w) ⊕ Q × (A₁ ⊕ A₂) → F) =>
        r (fun u => v (copyInputIndex copyIndex levelStepCount.1 u)) levelStepCount.2 := fun levelStepCount => by
    obtain ⟨i₀, φ, hφ⟩ := hr levelStepCount.2
    exact ⟨copyInputIndex copyIndex levelStepCount.1 i₀, φ, fun v => hφ _⟩
  have H := Box.of_auxiliary_sum (f := flaggedConsistencyProduct (T := T) (Q := Q) (J := J) (CodeBit := CodeBit) (Kv := BlockCoordinate x w)) (e := 3) (m := m) _ _ hr' hTransEstimate
    ?_ ?_ hB
  · have := Nat.mul_le_mul hQ (Nat.mul_le_mul_right (x * w) hIndexJ)
    refine box_mono_of_depth_eq H rfl ?_ ?_ le_rfl ?_ <;> dsimp only [HAdd.hAdd, Add.add] <;>
      simp only [Nat.add_eq, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] <;> omega
  · intro y
    refine ⟨HeightTransfer2.norm_indicator_mul_le.trans ((HeightTransfer2.norm_prod_le_pow fun t => (hLc _).2).trans
      (pow_le_pow_right₀ (by norm_num) ?_)), (boolIndicator_varsInRange _).mul (VarsInRange.abelianProd fun t _ => (hLc _).1.mono (Nat.zero_le _) (by omega))⟩
    rw [Fintype.card_prod, hBinaryVectorCard, mul_assoc, mul_comm m]
    exact Nat.mul_le_mul_left _ (hCardQMulSize.trans hm')
  · intro c hc
    have hTotalSizeLeH : c + card (BinaryVector T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) + Frame2.s ≤ h := by
      have : card (BinaryVector T × Q) * (E * N * w + E * N * (s + w) + E * N * (p.m + 2)) ≤ m * 2 ^ T := by
        rw [Fintype.card_prod, hBinaryVectorCard, mul_assoc, mul_comm m]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hQ).trans hm)
      omega
    have hCNLeEN : C * N * w ≤ E * N * w := by gcongr
    have hFunctionSpaceAux := kernel_approx_two_stage_product (Z := BinaryVector T → Q × (J × ((Bool ⊕ CodeBit) ⊕ BlockCoordinate x w)) → F) (BlockData3 := BinaryVector T → Q × (J × BlockCoordinate x w) → F)
      (PortIndex := BinaryVector T × Q) (m' := E * N * w) (σ := σ)
      (hFirstIdentity.mono (u' := E * N) (m' := E * N * (s + w)) (Nat.le_mul_of_pos_left N hE)
        (Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) (by omega)))
      (E2.mono (u' := E * N) (m' := E * N * (s + w)) (by gcongr) (by gcongr))
      (hF.sub2 le_rfl (by omega) (by omega))
      (by rw [Fintype.card_fun, (by simp : card F = 2)]; exact pow_le_pow_right₀ (by norm_num) (by omega)) hTotalSizeLeH
      (admissible_scale_of_u_le hp (by rw [Fintype.card_prod, hBinaryVectorCard]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQ)))
      fun q t => copyInput (join2 q.1 q.2.1 q.2.2) t
    have hc3 : c + card (BinaryVector T × Q) * (C * N * w + C * N * (s + w)) ≤ h := by
      have : card (BinaryVector T × Q) * (C * N * w + C * N * (s + w)) ≤ m * 2 ^ T := by
        rw [Fintype.card_prod, hBinaryVectorCard, mul_assoc, mul_comm m]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul hQ (show C * N * w + C * N * (s + w) ≤ E * N * w + E * N * (s + w)
          by gcongr)).trans ((Nat.mul_le_mul_left W (by omega)).trans hm))
      omega
    have key : ∀ φ : (A₁ ⊕ A₂ → F) → LaurentPoly, ∑ a, φ a = ∑ a₁, ∑ a₂, φ (Sum.elim a₁ a₂) := fun φ => by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _) _ _ fun a => congrArg φ (funext fun j => by cases j <;> rfl)
    let outputRelation : (BinaryVector T × Q → TwoStageInput J CodeBit x w → F) → (BinaryVector T × Q → A₁ ⊕ A₂ → F) → Prop := fun z y =>
      Good fun rr => r (reassocAssignment (z (rr.1, rr.2.1)) (y (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true))
    have hP : ∀ (z : BinaryVector T × Q → TwoStageInput J CodeBit x w → F) (a : BinaryVector T × Q → A₁ ⊕ A₂ → F) z' a',
        (∀ t, nm (reassocAssignment (z t) (a t)) = nm (reassocAssignment (z' t) (a' t))) → (Control fl σ a → Control fl σ a') ∧ (outputRelation z' a' → outputRelation z a) := by
      intro z a z' a' hn
      have ha : ∀ t c j, a t (fl c j) = a' t (fl c j) := fun t c j => by
        obtain ⟨b, c⟩ := c
        cases b
        exacts [((hnm _ _ (hn t)).2 c j).1, ((hnm _ _ (hn t)).2 c j).2]
      refine ⟨fun hb c => by simpa only [ha] using hb c, fun hg => ?_⟩
      have e : (fun rr : BinaryVector T × Q × J' => r (reassocAssignment (z (rr.1, rr.2.1)) (a (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true))) =
          fun rr => r (reassocAssignment (z' (rr.1, rr.2.1)) (a' (rr.1, rr.2.1))) (rr.2.2, .inl (.inl true)) :=
        funext fun rr => (hnm _ _ (hn _)).1 _
      show Good _
      rw [e]
      exact hg
    refine kernelApprox.trans (k := 2) (k' := 1) (kernelApprox.congr hFunctionSpaceAux (fun z a b => ?_) (fun z a b => ?_))
      (kernelApprox.congr (kernel_approx_restrict_product_sum (T := T) (Q := Q) (i := i + 2) (m := C * N * (s + w)) (m' := C * N * w)
        (hF.sub2 (by omega) (by omega) le_rfl) (fun z a => paddedTensor (reassocAssignment z a) * pairConsistencyIndicator (r (reassocAssignment z a))) (fun z a => nm (reassocAssignment z a)) branchSize
        (fun z a => ⟨((hLc _).1.mono (Nat.zero_le _) le_rfl).mul (boolIndicator_varsInRange _),
          by rw [mul_comm]; exact HeightTransfer2.norm_indicator_mul_le.trans (hLc _).2⟩)
        (by simpa using pow_le_pow_right₀ (by norm_num : 1 ≤ 2) hA) hc3 (fun ν c => by simp only [key]; exact hChoiceSpec4 ν c) (fun _ y => Control fl σ y) outputRelation hP ?_)
        (fun z a b => rfl) (fun z a b => ?_))
    · exact pair_indicator_mul_eq_prod_copies z a b
    · rw [sum_assignments_sum_type]
      refine Fintype.sum_congr _ _ fun y₁ => Fintype.sum_congr _ _ fun y₂ => ?_
      congr 1
      refine bool_indicator_congr (K := LaurentPoly) ?_
      simp only [Control, boundedBranchTotals, fl, Prod.forall, Bool.forall_bool, Bool.cond_false, Bool.cond_true, Sum.elim_inl,
        Sum.elim_inr]
    · intro z a hZA hg hZAux
      have hCNTauLe : C * N * (τ + 1) ≤ N * w := by
        calc C * N * (τ + 1) = N * (C * (τ + 1)) := by ring
          _ ≤ N * w := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hC).trans hw)
      have hS := sum_bound_of_activity_and_flags (PortIndex := BinaryVector T × Q) (S := (card J : ℝ) * (x * w)) (N := N) (w := w) (x := x) (σ := σ)
        (bigN := 2 ^ T * W * N) (Δ := Frame2.Δ) (ν := card (BinaryVector T × Q) * card planeNorm)
        (b := fun t => branchSize (nm (reassocAssignment (z t) (a t))) false + branchSize (nm (reassocAssignment (z t) (a t))) true)
        (act := fun t => wt fun j => r (reassocAssignment (z t) (a t)) (j, .inl (.inl true)))
        (fl := fun t => ∑ c, ((wt fun j => a t (.inl (f₁ c j))) + wt fun j => a t (.inr (f₂ c j))))
        (fun t => hbb' _ _ rfl (hZAux t)) ?_ ?_ hσ ?_ hΔ ?_
      · refine hS.trans (le_of_eq ?_)
        simp only [Fintype.card_prod, Fintype.card_fin, hBinaryVectorCard]
        push_cast
        ring
      · have := lt_of_not_ge (mt (hBWitness _) hg)
        simp only [weight_prod_eq_sum_weights] at this
        simp only [Fintype.sum_prod_type]
        linarith
      · rw [Finset.sum_comm]
        simp only [Finset.sum_add_distrib, Fintype.sum_bool]
        have h1 := hZA (false, false)
        have h2 := hZA (false, true)
        have h3 := hZA (true, false)
        have h4 := hZA (true, true)
        simp only [fl, Bool.cond_false, Bool.cond_true] at h1 h2 h3 h4
        omega
      · rw [Fintype.card_prod, hBinaryVectorCard]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hQ)
      · rw [Fintype.card_prod, hBinaryVectorCard, show 2 ^ T * W * N * w = 2 ^ T * W * (N * w) by ring]
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hQ) (hWeightBound.trans hCNTauLe)
    · rw [← sum_reindex_curried_copies]
      refine Fintype.sum_congr _ _ fun u => ?_
      have hi : ∀ t, copyInput (join2 z a b) t = fun v => join2 z a b t.1 (copyIndex t.2 v) := fun _ => rfl
      simp only [copy_input_eq_interval_model, flaggedConsistencyProduct, hi, outputRelation, Sum.elim_inr, Fintype.prod_prod_type, Finset.prod_mul_distrib, ← indicator_mul]
      ring

end
end AuxiliaryTheory.SignedSumProduct.ForwardStep
