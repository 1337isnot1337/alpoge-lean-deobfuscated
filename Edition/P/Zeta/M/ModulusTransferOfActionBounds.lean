/- Reading edition
Establishes shear bijections, lifting actions, and balanced maps, then transfers
action-comparison bounds through restriction, swapping, modulus change and threshold
lifts, paying a term controlled by the density τ of carry mismatches.
-/

module

public import P.Zeta.B.BalancedPullbackActionBounds
public import P.Zeta.A.ApproximateActionPerturbation
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.T.ThresholdModulusLift

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.ModulusTransfer3

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2}

theorem gradedFamily_ext {Γ : Type} [Fintype Γ] {ξ compositeMap : StructuralData w Γ} (h : ∀ X, ξ.Y X = compositeMap.Y X) : ξ = compositeMap := by
  obtain ⟨Y, _, _, _⟩ := ξ
  obtain ⟨Y', _, _, _⟩ := compositeMap
  obtain rfl : Y = Y' := funext h
  rfl

theorem reweight_eq_add_topPath {Γ Θ : Type} [Fintype Γ] [Fintype Θ] (ρ : ℝ≥0) (φ : Γ → Θ) (ξ : StructuralData w Γ) :
    reweight ρ φ ξ = add ξ (reweight ρ φ (topPath : StructuralData w Γ)) :=
  gradedFamily_ext fun X => by
    show ξ.Y X ⊞₂ ρ • partitionValue w.A.toEquivariantModel (fun o => φ (X o)) =
      ξ.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ ρ • partitionValue w.A.toEquivariantModel (fun o => φ (X o)))
    rw [MetricCone.zero_box]

theorem le_reweight_of_equivariant2 {Γ Δ Θ targetType : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] [Fintype targetType] {act : Γ → Δ → Γ}
    {ξ : StructuralData w Γ} {y : StructuralData w Δ} {δ : ℝ} (h : Le act ξ y δ) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → targetType)
    (b : targetType → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (reweight ρ φ ξ) (reweight ρ ψ y) δ := by
  rw [reweight_eq_add_topPath ρ φ ξ, reweight_eq_add_topPath ρ ψ y]
  have h' := add_le_two_pow h (le_reweight_zero h.1 ρ φ ψ b hb hφ)
  rwa [add_zero] at h'

theorem bijective_coordinate_translation4 {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => liftAdd a d := by
  have e : (fun a : (∀ α, ZMod (Q α)) => liftAdd a d) = fun a => a + fun α => ((d α).val : ZMod (Q α)) := rfl
  rw [e]
  exact (Equiv.addRight fun α => ((d α).val : ZMod (Q α))).bijective

theorem bijective_prod_shear_fst {α β : Type} [AddGroup β] {s : α → α} (hs : Function.Bijective s) (k : α → β) :
    Function.Bijective fun p : α × β => (s p.1, p.2 + k p.1) := by
  constructor
  · rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := hs.1 h1
    exact Prod.ext rfl (add_right_cancel h2)
  · rintro ⟨a, b⟩
    obtain ⟨a₀, rfl⟩ := hs.2 a
    exact ⟨(a₀, b - k a₀), by simp⟩

theorem bijective_prod_shear_snd {α β : Type} [AddGroup β] {s : α → α} (hs : Function.Bijective s) (k : α → β) :
    Function.Bijective fun p : β × α => (p.1 + k p.2, s p.2) := by
  constructor
  · rintro ⟨b, a⟩ ⟨b', a'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain rfl := hs.1 h2
    exact Prod.ext (add_right_cancel h1) rfl
  · rintro ⟨b, a⟩
    obtain ⟨a₀, rfl⟩ := hs.2 a
    exact ⟨(b - k a₀, a₀), by simp⟩

theorem val_add_natCast_of_lt {n : ℕ} [NeZero n] (x : ZMod n) (d : ℕ) (h : x.val + d < n) :
    (x + (d : ZMod n)).val = x.val + d := by
  have hd : d < n := by omega
  have hValCastD : ((d : ZMod n)).val = d := ZMod.val_cast_of_lt hd
  rw [ZMod.val_add_of_lt (by rw [hValCastD]; exact h), hValCastD]

theorem balanced_comp_equiv2 {Γ' Γ Δ : Type} [Fintype Γ'] [Fintype Γ] [Fintype Δ] (e : Γ' ≃ Γ)
    {f : Γ → Δ} (hf : isBalancedMap f) : isBalancedMap fun a => f (e a) := by
  intro c
  rw [Fintype.card_congr e, ← hf c]
  congr 1
  exact Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)

theorem le_comap_of_rare_mismatch {σ Γ' Δ' : Type} [Fintype σ] [DecidableEq σ] [Fintype Γ'] [Fintype Δ'] [DecidableEq Γ'] {q q₁ : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q₁ α)] {y : StructuralData w (∀ α, ZMod (q α))} {η : StructuralData w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le liftAdd y η δ) (hLiftComparison : AsympMonotone y S Λ e) {f : Γ' → ∀ α, ZMod (q α)} (hf : isBalancedMap f)
    {g : Δ' → ∀ α, ZMod (q₁ α)} (hg : isBalancedMap g) {act' comparisonSet : Γ' → Δ' → Γ'}
    (h' : ∀ d, Function.Bijective fun a => act' a d) (h'' : ∀ d, Function.Bijective fun a => comparisonSet a d)
    (hcomm : ∀ a d, f (act' a d) = liftAdd (f a) (g d)) (hSmallTermBound : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : Γ' × Δ' => comparisonSet p.1 p.2 ≠ act' p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card Γ' * Fintype.card Δ')) :
    Le comparisonSet (TransferCertificate.comap2 f hf y) (TransferCertificate.comap2 g hg η) (δ + e + Λ * hKBound6 τ S) := by
  have h1 := le_comap_right h hg
  have h2 := BalancedActionPullback.le_comap_of_equivariant h1 hf h' hcomm
  exact le_of_action_mostly_eq h2 h'' hSmallTermBound hτ₁ (by convert hτ) (asympMonotone_comap hf hLiftComparison)

section PrimeParameters3

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q' q₁ q₁' : σ → ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (q' α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)]

def swapCarryCorrection (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) (x : ∀ α, ZMod (q' α)) :
    ∀ α, ZMod (q α) :=
  fun α => ((liftAdd d.2 d.1 α).val : ZMod (q α)) + ((x α).val : ZMod (q α)) - ((liftAdd x d.1 α).val : ZMod (q α))

def swapLiftAction (a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) :
    (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) :=
  (liftAdd a.1 d.1, a.2 + swapCarryCorrection d a.1)

def carryCorrection (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) (x : ∀ α, ZMod (q' α)) :
    ∀ α, ZMod (q α) :=
  fun α => ((liftAdd d.1 d.2 α).val : ZMod (q α)) + ((x α).val : ZMod (q α)) - ((liftAdd x d.2 α).val : ZMod (q α))

def liftAction (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) :
    (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) :=
  (a.1 + carryCorrection d a.2, liftAdd a.2 d.2)

theorem swapLiftSum_isBalanced :
    isBalancedMap fun v : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => liftAdd v.2 v.1 :=
  balanced_comp_equiv2 (Equiv.prodShear (Equiv.refl _) fun x : (∀ α, ZMod (q' α)) => Equiv.addRight fun α => ((x α).val : ZMod (q α)))
    snd_isBalanced

theorem liftSum_isBalanced :
    isBalancedMap fun v : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => liftAdd v.1 v.2 :=
  balanced_comp_equiv2 ((Equiv.prodComm _ _).trans
    (Equiv.prodShear (Equiv.refl _) fun x : (∀ α, ZMod (q' α)) => Equiv.addRight fun α => ((x α).val : ZMod (q α)))) snd_isBalanced

set_option maxHeartbeats 800000 in
theorem le_swapLiftModulusFamily {y : StructuralData w (∀ α, ZMod (q α))} {η : StructuralData w (∀ α, ZMod (q₁ α))} {δ S Λ e τ : ℝ}
    (h : Le liftAdd y η δ) (hLiftComparison : AsympMonotone y S Λ e) (hSmallTermBound : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) ×
        ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
      ∃ α, q' α ≤ (p.1.1 α).val + (p.2.1 α).val ∨ q₁ α ≤ (p.2.2 α).val + (p.2.1 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) *
        Fintype.card ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))))) :
    Le (fun (a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
        (liftAdd a.1 d.1, liftAdd a.2 d.2))
      (swapLiftModulusFamily 1 q' y) (swapLiftModulusFamily 1 q₁' η) (δ + e + Λ * hKBound6 τ S) := by
  have hb' : ∀ d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α)), Function.Bijective fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => swapLiftAction a d :=
    fun d => bijective_prod_shear_fst (bijective_coordinate_translation4 d.1) (swapCarryCorrection d)
  have hPairMapBijective : ∀ d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α)), Function.Bijective fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => (liftAdd a.1 d.1, liftAdd a.2 d.2) :=
    fun d => (bijective_coordinate_translation4 d.1).prodMap (bijective_coordinate_translation4 d.2)
  have hcomm : ∀ (a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) (d : (∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))), liftAdd (swapLiftAction a d).2 (swapLiftAction a d).1 = liftAdd (liftAdd a.2 a.1) (liftAdd d.2 d.1) := by
    intro a d
    funext α
    simp only [swapLiftAction, swapCarryCorrection, liftAdd, Pi.add_apply]
    ring
  have hsub : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) × ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
      (liftAdd p.1.1 p.2.1, liftAdd p.1.2 p.2.2) ≠ swapLiftAction p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) * Fintype.card ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α)))) := by
    refine le_trans ?_ hτ
    exact_mod_cast Finset.card_le_card (by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      by_contra hno
      push_neg at hno
      apply hp
      refine Prod.ext rfl (funext fun α => ?_)
      simp only [swapLiftAction, swapCarryCorrection, liftAdd, Pi.add_apply]
      rw [val_add_natCast_of_lt _ _ (hno α).2, val_add_natCast_of_lt _ _ (hno α).1]
      push_cast
      ring)
  have hc := le_comap_of_rare_mismatch h hLiftComparison (swapLiftSum_isBalanced (q := q) (q' := q')) (swapLiftSum_isBalanced (q := q₁) (q' := q₁')) hb' hPairMapBijective hcomm
    hSmallTermBound hτ₁ hsub
  rw [show swapLiftModulusFamily 1 q' y = reweight 1 Prod.snd (TransferCertificate.comap2 _ (swapLiftSum_isBalanced (q := q) (q' := q')) y) from
      gradedFamily_ext fun _ => rfl,
    show swapLiftModulusFamily 1 q₁' η = reweight 1 Prod.snd (TransferCertificate.comap2 _ (swapLiftSum_isBalanced (q := q₁) (q' := q₁')) η) from
      gradedFamily_ext fun _ => rfl]
  exact le_reweight_of_equivariant2 hc 1 Prod.snd Prod.snd (fun e a => liftAdd a e) (fun e => (bijective_coordinate_translation4 e).1) fun _ _ => rfl

theorem le_restrict {y : StructuralData w (∀ α, ZMod (q α))} {η : StructuralData w (∀ α, ZMod (q₁ α))} {δ S Λ e τ : ℝ}
    (h : Le liftAdd y η δ) (hLiftComparison : AsympMonotone y S Λ e) (hSmallTermBound : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) ×
        ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))) =>
      ∃ α, q' α ≤ (p.1.1 α).val + (p.2.1 α).val ∨ q₁ α ≤ (p.2.2 α).val + (p.2.1 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q' α)) × (∀ α, ZMod (q α))) *
        Fintype.card ((∀ α, ZMod (q₁' α)) × (∀ α, ZMod (q₁ α))))) :
    Le liftAdd (restrict2 1 q' y) (restrict2 1 q₁' η) (δ + e + Λ * hKBound6 τ S) :=
  le_push_both (fun d => bijective_coordinate_translation4 d) (fun _ _ => rfl) (le_swapLiftModulusFamily h hLiftComparison hSmallTermBound hτ₁ hτ)

set_option maxHeartbeats 800000 in
theorem le_doubleCut_liftModulus (θ : ℝ≥0) {y : StructuralData w (∀ α, ZMod (q α))} {η : StructuralData w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le liftAdd y η δ) (hLiftComparison : AsympMonotone y S Λ e) (hSmallTermBound : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ×
        ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      ∃ α, q' α ≤ (p.1.2 α).val + (p.2.2 α).val ∨ q₁ α ≤ (p.2.1 α).val + (p.2.2 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) *
        Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))))) :
    Le (fun (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
        (liftAdd a.1 d.1, liftAdd a.2 d.2))
      (doubleReweightAndCut 2 Prod.fst Prod.snd (liftModulusFamily θ q' y)) (doubleReweightAndCut 2 Prod.fst Prod.snd (liftModulusFamily θ q₁' η))
      (δ + e + Λ * hKBound6 τ S) := by
  have hb' : ∀ d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α)), Function.Bijective fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => liftAction a d :=
    fun d => bijective_prod_shear_snd (bijective_coordinate_translation4 d.2) (carryCorrection d)
  have hPairMapBijective : ∀ d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α)), Function.Bijective fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => (liftAdd a.1 d.1, liftAdd a.2 d.2) :=
    fun d => (bijective_coordinate_translation4 d.1).prodMap (bijective_coordinate_translation4 d.2)
  have hcomm : ∀ (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))), liftAdd (liftAction a d).1 (liftAction a d).2 = liftAdd (liftAdd a.1 a.2) (liftAdd d.1 d.2) := by
    intro a d
    funext α
    simp only [liftAction, carryCorrection, liftAdd, Pi.add_apply]
    ring
  have hsub : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) × ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      (liftAdd p.1.1 p.2.1, liftAdd p.1.2 p.2.2) ≠ liftAction p.1 p.2).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) * Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α)))) := by
    refine le_trans ?_ hτ
    exact_mod_cast Finset.card_le_card (by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      by_contra hno
      push_neg at hno
      apply hp
      refine Prod.ext (funext fun α => ?_) rfl
      simp only [liftAction, carryCorrection, liftAdd, Pi.add_apply]
      rw [val_add_natCast_of_lt _ _ (hno α).2, val_add_natCast_of_lt _ _ (hno α).1]
      push_cast
      ring)
  have hc := le_comap_of_rare_mismatch h hLiftComparison (liftSum_isBalanced (q := q) (q' := q')) (liftSum_isBalanced (q := q₁) (q' := q₁')) hb' hPairMapBijective hcomm
    hSmallTermBound hτ₁ hsub
  rw [show liftModulusFamily θ q' y = reweight θ Prod.snd (TransferCertificate.comap2 _ (liftSum_isBalanced (q := q) (q' := q')) y) from
      gradedFamily_ext fun _ => rfl,
    show liftModulusFamily θ q₁' η = reweight θ Prod.snd (TransferCertificate.comap2 _ (liftSum_isBalanced (q := q₁) (q' := q₁')) η) from
      gradedFamily_ext fun _ => rfl]
  have hb : ∀ {Q Q₁ : σ → ℕ} (e : ∀ α, ZMod (Q₁ α)), Function.Injective fun a : (∀ α, ZMod (Q α)) => liftAdd a e :=
    fun e => (bijective_coordinate_translation4 e).1
  have h1 := le_reweight_of_equivariant2 hc θ Prod.snd Prod.snd (fun e a => liftAdd a e) hb fun _ _ => rfl
  have h2 := le_reweight_of_equivariant2 h1 2 Prod.fst Prod.fst (fun e a => liftAdd a e) hb fun _ _ => rfl
  have h3 := le_reweight_of_equivariant2 h2 2 Prod.snd Prod.snd (fun e a => liftAdd a e) hb fun _ _ => rfl
  exact le_smoothing h3 2

theorem le_changeModulus2 (θ : ℝ≥0) {y : StructuralData w (∀ α, ZMod (q α))} {η : StructuralData w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le liftAdd y η δ) (hLiftComparison : AsympMonotone y S Λ e) (hSmallTermBound : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ×
        ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      ∃ α, q' α ≤ (p.1.2 α).val + (p.2.2 α).val ∨ q₁ α ≤ (p.2.1 α).val + (p.2.2 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) *
        Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))))) :
    Le liftAdd (changeModulus θ q' y) (changeModulus θ q₁' η) (δ + e + Λ * hKBound6 τ S) :=
  le_push_both (fun d => bijective_coordinate_translation4 d) (fun _ _ => rfl) (le_doubleCut_liftModulus θ h hLiftComparison hSmallTermBound hτ₁ hτ)

theorem le_thresholdLift2 (θ : ℝ≥0) {y : StructuralData w (∀ α, ZMod (q α))} {η : StructuralData w (∀ α, ZMod (q₁ α))}
    {δ S Λ e τ : ℝ} (h : Le liftAdd y η δ) (hLiftComparison : AsympMonotone y S Λ e) (hSmallTermBound : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hτ : ((Finset.univ.filter fun p : ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) ×
        ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
      ∃ α, q' α ≤ (p.1.2 α).val + (p.2.2 α).val ∨ q₁ α ≤ (p.2.1 α).val + (p.2.2 α).val).card : ℝ) ≤
      τ * (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) *
        Fintype.card ((∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))))) :
    Le (fun (a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (d : (∀ α, ZMod (q₁ α)) × (∀ α, ZMod (q₁' α))) =>
        (liftAdd a.1 d.1, liftAdd a.2 d.2))
      (PrimePowerApproximation.thresholdLift θ q' y) (PrimePowerApproximation.thresholdLift θ q₁' η) (δ + e + Λ * hKBound6 τ S) :=
  le_smoothing (le_reweight_of_equivariant2 (le_doubleCut_liftModulus θ h hLiftComparison hSmallTermBound hτ₁ hτ) θ Prod.fst Prod.fst (fun e a => liftAdd a e)
    (fun e => (bijective_coordinate_translation4 e).1) fun _ _ => rfl) θ

end PrimeParameters3

end ZetaTheory.PrimePowerApproximation.ModulusTransfer3
