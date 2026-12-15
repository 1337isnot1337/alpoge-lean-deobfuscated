/- Reading edition
Defines a weighted first moment of comaps of a tensor valuation. Shows every valuation
extends to a sum type bounded by this moment, including class-preserving and empty-index
variants.
-/

module

public import P.Auxiliary.B.BasicPropertiesOfTensorValuations
public import P.Auxiliary.A.AdmissibleBoundsFunctionalLiftPart2

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory.FirstMomentExtension

variable {P Z Ω : Type} [Fintype Ω]

noncomputable def mean2 (F : TensorValuation P) (w : Ω → ℝ) (σ : Ω → Z → P) (x : LabeledTensor (P ⊕ Z)) : ℝ :=
  ∑ ω, w ω * (F.comap2 (Sum.elim id (σ ω))).val x

variable (F : TensorValuation P) {w : Ω → ℝ} (σ : Ω → Z → P)

theorem firstMoment_nonneg (hw : ∀ ω, 0 ≤ w ω) (x : LabeledTensor (P ⊕ Z)) : 0 ≤ mean2 F w σ x :=
  sum_nonneg fun ω _ => mul_nonneg (hw ω) (TensorValuation.nonneg2 _ x)

section finite
variable [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z]

theorem firstMoment_push (x : LabeledTensor (P ⊕ Z)) : mean2 F w σ (mkLabeled (push x.y x.T) id) = mean2 F w σ x := by
  simp only [mean2, TensorValuation.push']; rfl

theorem firstMoment_tensor {X Y : P ⊕ Z → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    mean2 F w σ (mkLabeled (tensor2 S T) id) = mean2 F w σ (mkLabeled S id) + mean2 F w σ (mkLabeled T id) := by
  simp only [mean2, ← sum_add_distrib, ← mul_add]
  exact sum_congr rfl fun ω _ => by rw [TensorValuation.mul _ S T id hS hT]

theorem firstMoment_one : mean2 F w σ (mkLabeled (fun _ : P ⊕ Z → Unit => 1) id) = 0 := by
  have : (fun _ : P ⊕ Z → Unit => (1 : ℚ)) = diagonalIndicator (A := Unit) univ :=
    funext fun z => by simp [diagonalIndicator]
  simp [mean2, this, TensorValuation.scaleParameter]

theorem val_marginal_le_relabel [Inhabited P] {X : Type} [Fintype X] (f : Z → X → ℚ) (W : (P ⊕ Z → X) → ℚ)
    (s : Z → P) : F.val (mkLabeled (Place2.contractRight f W) id) ≤ F.val (mkLabeled W (Sum.elim id s)) :=
  (F.val_le_of_factorization (Sum.elim id s) _ (Place2.ignoreExtra Z (Place2.contractRight f W)) (fun _ _ => 1) (fun _ x => x)
    (fun z => by simp [Place2.ignoreExtra]) id).trans (F.upper_companion (ignoreExtra_marginal_restricts f W) _)

def firstMomentWeights (w : Ω → ℝ) (G : ℝ) : Set (TensorRestrictions.FiniteTensor ℚ (P ⊕ Z) × ℝ) :=
  {b | 0 < b.2 ∧ (b.1.f ≠ 0 → Real.exp (mean2 F w σ (mkLabeled b.1.f id) / G) ≤ b.2)}

theorem firstMomentWeights_admissible [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {G : ℝ} (hG : 0 < G) :
    AdmissibleBounds (F.expWeight id G) (firstMomentWeights F σ w G) where
  one := ⟨one_pos, fun _ => by
    show Real.exp (mean2 F w σ (mkLabeled (fun _ : P ⊕ Z → Unit => (1 : ℚ)) id) / G) ≤ 1
    rw [firstMoment_one, zero_div, Real.exp_zero]⟩
  mul a ha b hb := by
    refine ⟨mul_pos ha.1 hb.1, fun h => ?_⟩
    change TensorRestrictions.tensor2 a.1.f b.1.f ≠ 0 at h
    have h1 : a.1.f ≠ 0 := fun e => h (funext fun z => by simp [TensorRestrictions.tensor2, e])
    have h2 : b.1.f ≠ 0 := fun e => h (funext fun z => by simp [TensorRestrictions.tensor2, e])
    change Real.exp (mean2 F w σ (mkLabeled (tensor2 a.1.f b.1.f) id) / G) ≤ a.2 * b.2
    rw [firstMoment_tensor F σ h1 h2, add_div, Real.exp_add]
    exact mul_le_mul (ha.2 h1) (hb.2 h2) (Real.exp_pos _).le ha.1.le
  pos b hb := hb.1
  le b hb f := by
    unfold TensorValuation.expWeight
    split_ifs with h0
    · exact hb.1.le
    have hW : b.1.f ≠ 0 := fun e => h0 (funext fun x => by simp [Place2.contractRight, e])
    refine le_trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hG.le)) (hb.2 hW)
    calc F.val (mkLabeled (Place2.contractRight f b.1.f) id) = ∑ ω, w ω * F.val (mkLabeled (Place2.contractRight f b.1.f) id) := by
          rw [← sum_mul, hw1, one_mul]
      _ ≤ mean2 F w σ (mkLabeled b.1.f id) :=
          sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (val_marginal_le_relabel F f b.1.f (σ ω)) (hw ω)

omit [Fintype Z] [DecidableEq Z] in
theorem mul_log_expWeight_push {G : ℝ} (hG : 0 < G) (x : LabeledTensor P) :
    G * Real.log (F.expWeight id G (TensorRestrictions.ofFunction (push x.y x.T))) = F.val x := by
  have e : F.val (mkLabeled (push x.y x.T) id) = F.val x := F.push' x.y x.T id
  unfold TensorValuation.expWeight
  split_ifs with h
  · change push x.y x.T = 0 at h
    rw [Real.log_zero, mul_zero, ← e, h, F.zero]
  · rw [Real.log_exp, mul_div_cancel₀ _ hG.ne']; exact e

theorem exists_finite_firstMoment_extension [Inhabited P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : TensorValuation (P ⊕ Z), G.comap2 Sum.inl = F ∧ ∀ x, G.val x ≤ mean2 F w σ x := by
  obtain ⟨s, hg, hs⟩ : ∃ s, F.g (id : P → P) ≤ s ∧ 0 < s :=
    ⟨_, le_add_of_nonneg_right zero_le_one, by linarith [F.g_nonneg2 (id : P → P)]⟩
  obtain ⟨φ, h', hb, hPhi⟩ := (firstMomentWeights_admissible F σ hw hw1 hs).exists_separating_functional (F.expWeight_isValuation id hg hs)
  obtain ⟨H, hH⟩ := TensorValuation.exists_of_log_valuation h'
  refine ⟨H.scale_transfer_props s hs.le, TensorValuation.ext (funext fun x => ?_), fun x => ?_⟩
  · show s * H.val _ = F.val x
    rw [hH]
    exact (congrArg (fun r => s * Real.log r) (hPhi (TensorRestrictions.ofFunction (push x.y x.T)))).trans
      (mul_log_expWeight_push F hs x)
  show s * H.val x ≤ _
  rw [hH x]
  by_cases hT : x.T = 0
  · have : push x.y x.T = 0 := funext fun z => by simp [push, hT]
    rw [this, h'.zero, Real.log_zero, mul_zero]
    exact firstMoment_nonneg F σ hw x
  obtain ⟨t, ht⟩ := Function.ne_iff.1 (push_ne_zero hT x.y)
  have h1 := h'.one_le_height _ t ht
  have := hb (TensorRestrictions.ofFunction (push x.y x.T), Real.exp (mean2 F w σ x / s))
    ⟨Real.exp_pos _, fun _ => (congrArg (fun m => Real.exp (m / s)) (firstMoment_push F σ x)).le⟩
  rw [← le_div_iff₀' hs, Real.log_le_iff_le_exp (by linarith)]
  exact this

end finite

structure FirstMomentExtensionClass (w : Ω → ℝ) (𝒞 : ∀ {Q : Type}, TensorValuation Q → Prop) : Prop where
  comap : ∀ {Q Q' : Type} {F : TensorValuation Q} (f : Q' → Q), 𝒞 F → 𝒞 (F.comap2 f)
  ext : ∀ {P Z : Type} [Fintype P] [DecidableEq P] [Inhabited P] [Fintype Z] [DecidableEq Z]
    (F : TensorValuation P) (σ : Ω → Z → P), 𝒞 F →
      ∃ G : TensorValuation (P ⊕ Z), 𝒞 G ∧ G.comap2 Sum.inl = F ∧ ∀ x, G.val x ≤ mean2 F w σ x

theorem FirstMomentExtensionClass.coordinateSubmodule [Nonempty P] {𝒞 : ∀ {Q : Type}, TensorValuation Q → Prop} (h𝒞 : FirstMomentExtensionClass w 𝒞)
    (hF : 𝒞 F) (s : Finset (P ⊕ Z)) : ∃ G : TensorValuation (P ⊕ Z), 𝒞 G ∧
      (∀ x : LabeledTensor P, (∀ v, .inl (x.y v) ∈ s) → (G.comap2 Sum.inl).val x = F.val x) ∧
      ∀ x : LabeledTensor (P ⊕ Z), (∀ v, x.y v ∈ s) → G.val x ≤ mean2 F w σ x := by
  classical
  let ρ : P → Option s.toLeft := fun p => if h : .inl p ∈ s then some ⟨p, mem_toLeft.2 h⟩ else none
  let ι : Option s.toLeft ⊕ Ω × s.toRight → P :=
    Sum.elim (fun o => o.elim (Classical.arbitrary P) (·.1)) fun q => σ q.1 q.2.1
  let τ : P ⊕ Z → (Option s.toLeft ⊕ Ω × s.toRight) ⊕ s.toRight :=
    Sum.elim (fun p => .inl (.inl (ρ p)))
    fun z => if h : .inr z ∈ s then .inr ⟨z, mem_toRight.2 h⟩ else .inl (.inl none)
  obtain ⟨G, hG, h1, h2⟩ := h𝒞.ext (F.comap2 ι) (fun ω z => .inr (ω, z)) (h𝒞.comap ι hF)
  refine ⟨G.comap2 τ, h𝒞.comap τ hG, fun x hx => ?_, fun x hx => ?_⟩
  · refine (congrArg (fun K : TensorValuation _ => K.val {x with y := fun v => .inl (ρ (x.y v))}) h1).trans
      (congrArg (fun y => F.val {x with y := y}) (funext fun v => ?_))
    simp [ι, ρ, hx v]
  refine (h2 _).trans_eq (sum_congr rfl fun ω _ =>
    congrArg (w ω * ·) (congrArg (fun y => F.val {x with y := y}) (funext fun v => ?_)))
  have := hx v
  dsimp only [Function.comp_apply]
  generalize x.y v = u at this ⊢
  cases u <;> simp [ι, ρ, τ, this]

theorem eventually_labels_mem {Q : Type} (x : LabeledTensor Q) : ∀ᶠ s : Finset Q in atTop, ∀ v, x.y v ∈ s := by
  classical
  exact (eventually_ge_atTop (univ.image x.y)).mono fun s hs v =>
    hs (mem_image_of_mem _ (mem_univ v))

theorem FirstMomentExtensionClass.exists_extension_preserving_asymp [Nonempty P] {𝒞 : ∀ {Q : Type}, TensorValuation Q → Prop} (h𝒞 : FirstMomentExtensionClass w 𝒞)
    (hmem : 𝒞 F) : ∃ G : TensorValuation (P ⊕ Z), (∀ O, (∀ H : TensorValuation (P ⊕ Z), 𝒞 H → H.AsympMonotone O) → G.AsympMonotone O) ∧
      G.comap2 Sum.inl = F ∧ ∀ x, G.val x ≤ mean2 F w σ x := by
  choose approxFamily2 hC hA hB using h𝒞.coordinateSubmodule F σ hmem
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset (P ⊕ Z)))
  have hEventuallyMem : ∀ x : LabeledTensor (P ⊕ Z), ∀ᶠ s in (𝒰 : Filter (Finset (P ⊕ Z))), ∀ v, x.y v ∈ s :=
    fun x => Ultrafilter.of_le _ (eventually_labels_mem x)
  obtain ⟨G, hG, hMod⟩ := TensorValuation.exists_ultralimit 𝒰 approxFamily2 fun p q =>
    ⟨_, (hEventuallyMem (mkLabeled (diagonalIndicator (A := Bool) (univ : Finset (Fin 2))) ![p, q])).mono fun s hs =>
      div_le_div_of_nonneg_right (hB s _ hs) (Real.log_nonneg one_le_two)⟩
  refine ⟨G, fun O hO => hMod O (.of_forall fun i => hO _ (hC i)), TensorValuation.ext (funext fun x => ?_),
    fun x => le_of_tendsto (hG x) ((hEventuallyMem x).mono fun s hs => hB s x hs)⟩
  exact tendsto_nhds_unique (hG _)
    (tendsto_const_nhds.congr' ((hEventuallyMem {x with y := Sum.inl ∘ x.y}).mono fun s hs =>
      (hA s x hs).symm))

theorem exists_firstMoment_extension_nonempty [Nonempty P] (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) :
    ∃ G : TensorValuation (P ⊕ Z), G.comap2 Sum.inl = F ∧ ∀ x, G.val x ≤ mean2 F w σ x :=
  let ⟨G, _, h⟩ := FirstMomentExtensionClass.exists_extension_preserving_asymp (𝒞 := fun _ => True) F σ
    ⟨fun _ _ => trivial, fun F σ _ => (exists_finite_firstMoment_extension F σ hw hw1).imp fun _ h => ⟨trivial, h⟩⟩ trivial
  ⟨G, h⟩

theorem exists_asymp_extension_empty [IsEmpty P] (hw1 : ∑ ω, w ω = 1) : ∃ G : TensorValuation (P ⊕ Z),
    (∀ O, F.AsympMonotone O → G.AsympMonotone O) ∧ G.comap2 Sum.inl = F ∧ ∀ x, G.val x ≤ mean2 F w σ x := by
  obtain ⟨nonzeroIdx, -, -⟩ := exists_ne_zero_of_sum_ne_zero (hw1.trans_ne one_ne_zero)
  have key : ∀ (f g : P ⊕ Z → P) x, (F.comap2 f).val x = (F.comap2 g).val x :=
    fun f g x => congrArg (fun y => F.val {x with y := y}) (Subsingleton.elim _ _)
  refine ⟨F.comap2 (Sum.elim id (σ nonzeroIdx)), fun O h => h.comap2 _,
    TensorValuation.ext (funext fun x => congrArg (fun y => F.val {x with y := y}) (Subsingleton.elim _ _)),
    fun x => ?_⟩
  rw [mean2, ← one_mul ((F.comap2 _).val x), ← hw1, sum_mul]
  exact (sum_congr rfl fun ω _ => congrArg (w ω * ·) (key _ _ x)).le

theorem exists_firstMoment_extension_empty [IsEmpty P] (hw1 : ∑ ω, w ω = 1) :
    ∃ G : TensorValuation (P ⊕ Z), G.comap2 Sum.inl = F ∧ ∀ x, G.val x ≤ mean2 F w σ x :=
  (exists_asymp_extension_empty F σ hw1).imp fun _ h => h.2

end AuxiliaryTheory.FirstMomentExtension
