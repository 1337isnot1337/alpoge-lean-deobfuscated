/- Reading edition
Defines moduli, exponents and equivalences for a doubled index set crossed with a finite
layer range, then transports approximation, monotonicity, valuation and defect estimates
along these reindexings.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.R.RepeatedSumConcentration
public import P.Zeta.M.MixedLiftTranslationEquivariance
public import P.Zeta.M.MixedModulusCoordinateMerge
public import P.Zeta.S.StackAsympMonotonicity
public import P.Zeta.S.StackCurryingAndReplication
public import P.Zeta.S.StackReindexing
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.A.AsymptoticModulusStability
public import P.Zeta.P.ProductModulusTransferBounds
public import P.PrimeCoordinates.F.FlatSubconeBoxSumAlgebraPart3

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.StageAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.SieveParams.DigitMap ZetaTheory.DefectVanishesOn

open Classical

variable {w : ZeroEstimates.Setup2}

def modulusPair (σ : Type) (q q₂ : ℕ) : σ ⊕ σ → ℕ := Sum.elim (fun _ => q₂) (fun _ => q)

instance neZeroModulusSum {σ : Type} {q q₂ : ℕ} [NeZero q] [NeZero q₂] (α : σ ⊕ σ) : NeZero (modulusPair σ q q₂ α) := by
  cases α <;> simp only [modulusPair, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

def sumLayerEquivBoxPair (σ : Type) (q q₂ N : ℕ) :
    (∀ k : (σ ⊕ σ) × Fin N, ZMod (modulusPair σ q q₂ k.1)) ≃
      (Fin N → (Box fun _ : σ => q) × (Box fun _ : σ => q₂)) where
  toFun X i := (fun α => X (Sum.inr α, i), fun α => X (Sum.inl α, i))
  invFun Y k := match k with
    | (Sum.inl α, i) => (Y i).2 α
    | (Sum.inr α, i) => (Y i).1 α
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv _ := rfl

def exponentSum6 (σ : Type) (eq eq₂ : ℕ) : σ ⊕ σ → ℕ := Sum.elim (fun _ => eq₂) (fun _ => eq)

theorem modulusSum_two_pow {σ : Type} (eq eq₂ : ℕ) (α : σ ⊕ σ) : modulusPair σ (2 ^ eq) (2 ^ eq₂) α = 2 ^ exponentSum6 σ eq eq₂ α := by
  cases α <;> rfl

def splitHalfWeights {σ : Type} (a : σ → WeightSystem) : σ ⊕ σ → WeightSystem :=
  Sum.elim (fun α => profileExcess (a α) (1 / 2)) fun α => cappedProfile (a α) (1 / 2)

def pairStep3 {σ : Type} (h η : ℝ) (a : σ → WeightSystem) : σ ⊕ σ → ℕ → ℝ → ℝ≥0 := fun α => (splitHalfWeights a α).toBoundedStep h η

theorem pairStep_eq_elim {σ : Type} (h η : ℝ) (a : σ → WeightSystem) :
    pairStep3 h η a = Sum.elim (fun α => (profileExcess (a α) (1 / 2)).toBoundedStep h η) fun α => (cappedProfile (a α) (1 / 2)).toBoundedStep h η := by
  funext α
  cases α <;> rfl

variable {σ : Type} [Fintype σ] [DecidableEq σ] {q q₂ : ℕ} [NeZero q] [NeZero q₂]

def replicateFamily (N : ℕ) (y : StructuralData w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))) :
    StructuralData w (∀ k : (σ ⊕ σ) × Fin N, ZMod (modulusPair σ q q₂ k.1)) :=
  comap2 (sumLayerEquivBoxPair σ q q₂ N) (TransferCertificate.uniform_fibers_equiv _) (StructuralData.stack fun _ : Fin N => y)

def pairFamily3 (F₁ : σ → StructuralData w (ZMod q)) (F₂ : σ → StructuralData w (ZMod q₂)) (N : ℕ) :
    ∀ k : (σ ⊕ σ) × Fin N, StructuralData w (ZMod (modulusPair σ q q₂ k.1))
  | (Sum.inl α, _) => F₂ α
  | (Sum.inr α, _) => F₁ α

def boxIntegerLift (σ : Type) (q₃ N : ℕ) : (Box fun _ : σ × Fin N => q₃) → σ × Fin N → ℤ :=
  fun d k => ((d k).val : ℤ)

theorem sqrt_sum_const_sq (N : ℕ) {e : ℝ} (he : 0 ≤ e) : Real.sqrt (∑ _i : Fin N, e ^ 2) = Real.sqrt N * e := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq he]

def piProdEquiv {N : ℕ} (Γ Δ : Fin N → Type) : ((∀ i, Γ i) × ∀ i, Δ i) ≃ ∀ i, Γ i × Δ i where
  toFun p i := (p.1 i, p.2 i)
  invFun z := (fun i => (z i).1, fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem stack_approx_of_forall {N : ℕ} {Γ : Fin N → Type} [∀ i, Fintype (Γ i)] {F F' : ∀ i, StructuralData w (Γ i)} {e : ℝ}
    (h : ∀ i, ControlledApprox (F i) (F' i) e) : ControlledApprox (StructuralData.stack F) (StructuralData.stack F') (Real.sqrt N * e) := by
  intro X hX
  have h2 := ControlledApprox.stack h X hX
  by_cases he : 0 ≤ e
  · exact h2.trans_eq (sqrt_sum_const_sq N he)
  · rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simpa using h2
    · exfalso
      have hi := ((nondegenerate_family_iff (E := fun i o => X o i)).mp hX).1 ⟨0, hN⟩
      have h3 := h ⟨0, hN⟩ _ hi
      exact he (le_trans dist_nonneg h3)

theorem stack_le_of_forall {N : ℕ} {Γ Δ : Fin N → Type} [∀ i, Fintype (Γ i)] [∀ i, Fintype (Δ i)]
    {act : ∀ i, Γ i → Δ i → Γ i} {F : ∀ i, StructuralData w (Γ i)} {G : ∀ i, StructuralData w (Δ i)} {d c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, Le (act i) (F i) (G i) (d * Real.sqrt c)) :
    Le (fun a x i => act i (a i) (x i)) (StructuralData.stack F) (StructuralData.stack G) (d * Real.sqrt (c * N)) := by
  have hp := le_stack (act := act) h
  refine ⟨hp.1, fun A X hAIdentity => ?_⟩
  have h2 := hp.2 A X hAIdentity
  by_cases h0 : 0 ≤ d * Real.sqrt c
  · refine h2.trans_eq ?_
    rw [sqrt_sum_const_sq N h0, Real.sqrt_mul hc]
    ring
  · rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      simpa using h2
    · exfalso
      have hDataZ : Uniform2 fun o i => (A o i, X o i) :=
        TransferCertificate.nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv (piProdEquiv Γ Δ)) _ hAIdentity
      have hi := ((nondegenerate_family_iff (E := fun i o => (A o i, X o i))).mp hDataZ).1 ⟨0, hN⟩
      have h3 := (h ⟨0, hN⟩).2 (fun o => A o ⟨0, hN⟩) (fun o => X o ⟨0, hN⟩) hi
      exact h0 (le_trans dist_nonneg h3)

theorem isBalancedMap_of_bijective {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ}
    (hb : ∀ d, Function.Bijective fun a => act a d) : isBalancedMap fun p : Γ × Δ => act p.1 p.2 := by
  intro c
  let e : {p : Γ × Δ // act p.1 p.2 = c} ≃ Δ :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨((Equiv.ofBijective _ (hb d)).symm c, d),
        (Equiv.ofBijective _ (hb d)).apply_symm_apply c⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, hp⟩
        refine Subtype.ext (Prod.ext ?_ rfl)
        exact (Equiv.symm_apply_eq _).2 hp.symm
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem le_of_agree_on_nondegenerate {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ compositeMap : StructuralData w Γ}
    {y y' : StructuralData w Δ} {δ : ℝ} (h : Le act ξ y δ) (hξ : ∀ X, Uniform2 X → compositeMap.Y X = ξ.Y X)
    (hy : ∀ X, Uniform2 X → y'.Y X = y.Y X) : Le act compositeMap y' δ := by
  refine ⟨h.1, fun A X hAIdentity => ?_⟩
  have hA : Uniform2 A := TransferCertificate.nondegenerate_comp_balanced TransferCertificate.fst_isBalanced _ hAIdentity
  have hX : Uniform2 X := TransferCertificate.nondegenerate_comp_balanced TransferCertificate.snd_isBalanced _ hAIdentity
  have hB : Uniform2 fun o => act (A o) (X o) := TransferCertificate.nondegenerate_comp_balanced (isBalancedMap_of_bijective h.1) _ hAIdentity
  rw [hξ A hA, hξ _ hB, hy X hX]
  exact h.2 A X hAIdentity

theorem le_of_act_eq {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ} {ξ : StructuralData w Γ}
    {y : StructuralData w Δ} {δ : ℝ} (h : Le act ξ y δ) (hact : ∀ a d, act a d = act' a d) : Le act' ξ y δ := by
  have hActEq : act = act' := funext fun a => funext fun d => hact a d
  subst hActEq
  exact h

def prodSwapSumEquiv (σ : Type) (N : ℕ) : Fin N × (σ ⊕ σ) ≃ (σ ⊕ σ) × Fin N where
  toFun p := (p.2.swap, p.1)
  invFun k := (k.2, k.1.swap)
  left_inv p := by
    rcases p with ⟨i, s⟩
    simp
  right_inv k := by
    rcases k with ⟨s, i⟩
    simp

def reindexSwapSumEquiv {N : ℕ} {Γ : (σ ⊕ σ) × Fin N → Type} : (∀ k, Γ k) ≃ ∀ p, Γ (prodSwapSumEquiv σ N p) where
  toFun X p := X (prodSwapSumEquiv σ N p)
  invFun Y k := match k with
    | (Sum.inl α, i) => Y (i, Sum.inr α)
    | (Sum.inr α, i) => Y (i, Sum.inl α)
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv Y := by
    funext p
    rcases p with ⟨i, α | α⟩ <;> rfl

def piSwapCurryEquiv {N : ℕ} {Γ : (σ ⊕ σ) × Fin N → Type} : (∀ k, Γ k) ≃ ∀ (i : Fin N) (s : σ ⊕ σ), Γ (s.swap, i) where
  toFun X i s := X (s.swap, i)
  invFun Y k := match k with
    | (Sum.inl α, i) => Y i (Sum.inr α)
    | (Sum.inr α, i) => Y i (Sum.inl α)
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv Y := by
    funext i s
    cases s <;> rfl

theorem stack_apply_swap_eq {N : ℕ} {Γ : (σ ⊕ σ) × Fin N → Type} [∀ k, Fintype (Γ k)] (G : ∀ k, StructuralData w (Γ k))
    (X : SampleDomain → ∀ k, Γ k) (hX : Uniform2 X) :
    (StructuralData.stack G).Y X = (StructuralData.stack fun i : Fin N => StructuralData.stack fun s : σ ⊕ σ => G (s.swap, i)).Y
      fun o i s => X o (s.swap, i) := by
  have hDataZ : Uniform2 fun o p => X o (prodSwapSumEquiv σ N p) :=
    TransferCertificate.nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv (reindexSwapSumEquiv (Γ := Γ))) X hX
  rw [ZetaTheory.SieveParams.towerOutputBound.stack_eval_reindex (prodSwapSumEquiv σ N) G X hX]
  exact ZetaTheory.SieveParams.towerOutputBound.stack_eval_curry (fun p => G (prodSwapSumEquiv σ N p)) _ hDataZ

def piProdCommEquiv {N : ℕ} {Γ : σ × Fin N → Type} : (∀ k, Γ k) ≃ ∀ p, Γ (Equiv.prodComm (Fin N) σ p) where
  toFun X p := X (Equiv.prodComm (Fin N) σ p)
  invFun Y k := Y (k.2, k.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem stack_apply_comm_eq {N : ℕ} {Γ : σ × Fin N → Type} [∀ k, Fintype (Γ k)] (G : ∀ k, StructuralData w (Γ k))
    (X : SampleDomain → ∀ k, Γ k) (hX : Uniform2 X) :
    (StructuralData.stack G).Y X = (StructuralData.stack fun i : Fin N => StructuralData.stack fun α : σ => G (α, i)).Y fun o i α => X o (α, i) := by
  have hDataZ : Uniform2 fun o p => X o (Equiv.prodComm (Fin N) σ p) :=
    TransferCertificate.nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv (piProdCommEquiv (Γ := Γ))) X hX
  rw [ZetaTheory.SieveParams.towerOutputBound.stack_eval_reindex (Equiv.prodComm (Fin N) σ) G X hX]
  exact ZetaTheory.SieveParams.towerOutputBound.stack_eval_curry (fun p => G (Equiv.prodComm (Fin N) σ p)) _ hDataZ

def sumLayerEquivPiSum (σ : Type) (q q₂ N : ℕ) :
    (∀ k : (σ ⊕ σ) × Fin N, ZMod (modulusPair σ q q₂ k.1)) ≃
      (Fin N → ∀ s : σ ⊕ σ, ZMod (Sum.elim (fun _ : σ => q) (fun _ : σ => q₂) s)) where
  toFun X i s := match s with
    | Sum.inl α => X (Sum.inr α, i)
    | Sum.inr α => X (Sum.inl α, i)
  invFun Y k := match k with
    | (Sum.inl α, i) => Y i (Sum.inr α)
    | (Sum.inr α, i) => Y i (Sum.inl α)
  left_inv X := by
    funext k
    rcases k with ⟨α | α, i⟩ <;> rfl
  right_inv Y := by
    funext i s
    cases s <;> rfl

def boxLayerEquivPi (σ : Type) (q₃ N : ℕ) : (Box fun _ : σ × Fin N => q₃) ≃ (Fin N → Box fun _ : σ => q₃) where
  toFun d i α := d (α, i)
  invFun e k := e k.2 k.1
  left_inv _ := rfl
  right_inv _ := rfl

def weightsAtLayer {sc : InfiniteDepthScaling} {p₁ p₂ : σ → ℕ → ℝ → ℝ≥0} {N : ℕ} {Q : (σ ⊕ σ) × Fin N → ℕ} [∀ k, NeZero (Q k)]
    (J : ∀ k : (σ ⊕ σ) × Fin N, w.VanishingWeights sc (Q k) (Sum.elim p₂ p₁ k.1)) (i : Fin N) :
    ∀ s : σ ⊕ σ, w.VanishingWeights sc (Q (s.swap, i)) (Sum.elim p₁ p₂ s)
  | Sum.inl α => J (Sum.inr α, i)
  | Sum.inr α => J (Sum.inl α, i)

theorem stack_expansion_bounds {S S₁ deltaR : ℝ} (hr : ApproxRegime S S₁ deltaR) {y : StructuralData w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))}
    {R D o ν : ℝ} {N : ℕ} (hR : R ≤ S₁) (hN₁ : (N : ℝ) ≤ S₁) (hD : N * D ≤ S / 10 ^ 9) (h : HasUniformPathApproximation y R D o)
    (hν : familyNorm y ≤ ν) (hN : R ^ 2 ≤ N) (h1 : 1 ≤ ν + o) :
    HasUniformPathApproximation (replicateFamily N y) (10 * Real.sqrt N * (ν + o + 1) * Real.log S₁) (N * D + S₁ ^ 5 * Real.log S)
      (Real.sqrt N * o + 1 / S₁) :=
  pathApprox_comap _ (approx_inputs_of_repeated_sum hr hR hN₁ hD h hν hN h1)

theorem stack_asympMonotone {y : StructuralData w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))} {S Λ e : ℝ} (N : ℕ)
    (h : AsympMonotone y S Λ e) : AsympMonotone (replicateFamily N y) S (N * Λ) (N * e) := by
  exact asympMonotone_comap _ (ZetaTheory.SieveParams.WideScaleTransfer.asymp_monotone_stack fun _ => h)

theorem repeat_dist_le {y : StructuralData w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))} (F₁ : σ → StructuralData w (ZMod q))
    (F₂ : σ → StructuralData w (ZMod q₂)) {e : ℝ} (N : ℕ) (h : ControlledApprox y (StructuralData.box (StructuralData.stack F₁) (StructuralData.stack F₂)) e) :
    ControlledApprox (replicateFamily N y) (StructuralData.stack (pairFamily3 F₁ F₂ N)) (Real.sqrt N * e) := by
  intro X hX
  have h2 := ControlledApprox.comap2 (TransferCertificate.uniform_fibers_equiv (sumLayerEquivBoxPair σ q q₂ N)) (stack_approx_of_forall fun _ : Fin N => h) X hX
  have key : (comap2 (sumLayerEquivBoxPair σ q q₂ N) (TransferCertificate.uniform_fibers_equiv _)
      (StructuralData.stack fun _ : Fin N => StructuralData.box (StructuralData.stack F₁) (StructuralData.stack F₂))).Y X = (StructuralData.stack (pairFamily3 F₁ F₂ N)).Y X := by
    rw [stack_apply_swap_eq (pairFamily3 F₁ F₂ N) X hX]
    show coneSum Finset.univ (fun i => (StructuralData.box (StructuralData.stack F₁) (StructuralData.stack F₂)).Y fun o => sumLayerEquivBoxPair σ q q₂ N (X o) i) =
      coneSum Finset.univ (fun i => (StructuralData.stack fun s : σ ⊕ σ => pairFamily3 F₁ F₂ N (s.swap, i)).Y
        fun o s => X o (s.swap, i))
    congr 1
    funext i
    have hDataZ : Uniform2 fun o => sumLayerEquivPiSum σ q q₂ N (X o) i :=
      ((nondegenerate_family_iff (E := fun i o => sumLayerEquivPiSum σ q q₂ N (X o) i)).mp
        (TransferCertificate.nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv (sumLayerEquivPiSum σ q q₂ N)) X hX)).1 i
    have e0 := ZetaTheory.GradedFamilyTransfer.controlled_box_of_stacks_sum (q := fun _ : σ => q) (q' := fun _ : σ => q₂) F₁ F₂ _ hDataZ
    calc (StructuralData.box (StructuralData.stack F₁) (StructuralData.stack F₂)).Y (fun o => sumLayerEquivBoxPair σ q q₂ N (X o) i)
        = (StructuralData.stack fun s => Sum.rec (motive := fun s => StructuralData w (ZMod (Sum.elim (fun _ : σ => q)
            (fun _ : σ => q₂) s))) F₁ F₂ s).Y (fun o => sumLayerEquivPiSum σ q q₂ N (X o) i) := dist_le_zero.mp e0
      _ = _ := by
        show coneSum Finset.univ _ = coneSum Finset.univ _
        congr 1
        funext s
        cases s <;> rfl
  rw [← key]
  exact h2

theorem stack_dominates_valuation {sc : InfiniteDepthScaling} {y : StructuralData w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))}
    {p₁ p₂ : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} (N : ℕ)
    (h : PrimePowerApproximation.UniformStackApproximation sc (Sum.elim p₁ p₂)
      (comap2 (Equiv.sumPiEquivProdPi fun s : σ ⊕ σ => ZMod (Sum.elim (fun _ : σ => q) (fun _ : σ => q₂) s))
        (PrimeCoordinates.uniform_fibers_equiv _) y) lo U δ) :
    PrimePowerApproximation.UniformStackApproximation sc (fun k : (σ ⊕ σ) × Fin N => Sum.elim p₂ p₁ k.1) (replicateFamily N y) lo U δ := by
  intro Q _ hQq hlo J
  have hi := fun i : Fin N => h (fun s => Q (s.swap, i)) (fun s => by
      cases s with
      | inl α => exact hQq (Sum.inr α, i)
      | inr α => exact hQq (Sum.inl α, i))
    (fun s => hlo _) (weightsAtLayer J i)
  have h2 := stack_le_of_forall (Nat.cast_nonneg _) hi
  have h3 := le_comap_right h2 (TransferCertificate.uniform_fibers_equiv (sumLayerEquivPiSum σ q q₂ N))
  have h4 := le_comap_equiv_left h3 (piSwapCurryEquiv (Γ := fun k => ZMod (Q k)))
  have hFamilyEq : (fun i : Fin N => StructuralData.stack fun s : σ ⊕ σ => (J (s.swap, i)).toRationalApproximantFamily.toStructuralData) =
      fun i => StructuralData.stack fun s => (weightsAtLayer J i s).toRationalApproximantFamily.toStructuralData := by
    funext i
    exact congrArg StructuralData.stack (funext fun s => by cases s <;> rfl)
  have h5 := le_of_agree_on_nondegenerate (compositeMap := StructuralData.stack fun k => (J k).toRationalApproximantFamily.toStructuralData) (y' := replicateFamily N y) h4
    (fun A hA => by
      rw [stack_apply_swap_eq _ A hA]
      exact congrArg (fun G : ∀ i : Fin N, StructuralData w (∀ s : σ ⊕ σ, ZMod (Q (s.swap, i))) =>
        (StructuralData.stack G).Y fun o i s => A o (s.swap, i)) hFamilyEq)
    (fun _ _ => rfl)
  have hcard : ((Fintype.card ((σ ⊕ σ) × Fin N) : ℕ) : ℝ) = (Fintype.card (σ ⊕ σ) : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [hcard]
  refine le_of_act_eq h5 fun a x => ?_
  funext k
  rcases k with ⟨α | α, i⟩ <;> rfl

theorem stack_le_after_shift {sc : InfiniteDepthScaling} {h η : ℝ} {q₃ : ℕ} [NeZero q₃] {b : σ → WeightSystem} {c : ℝ≥0} {δ₁ : ℝ}
    {y : StructuralData w ((Box fun _ : σ => q) × (Box fun _ : σ => q₂))}
    (hU : ∀ ζ : ∀ α, CellStableFamily w sc q₃ ((b α).toBoundedStep h η), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
      Le addToSecondBox y (StructuralData.smul c (StructuralData.stack fun α => (ζ α).toStructuralData)) (δ₁ * Real.sqrt (Fintype.card σ))) (N : ℕ) :
    ∀ ζ : ∀ k : σ × Fin N, CellStableFamily w sc q₃ ((b k.1).toBoundedStep h η), (∀ k, PrimePowerApproximation.CellApproximationBounds (ζ k)) →
      Le (shiftResidues (extendByZero10 (σ₀ := σ) (boxIntegerLift σ q₃ N))) (replicateFamily N y) (StructuralData.smul c (StructuralData.stack fun k => (ζ k).toStructuralData))
        (δ₁ * Real.sqrt (Fintype.card (σ × Fin N))) := by
  intro ζ hG
  have hi := fun i : Fin N => hU (fun α => ζ (α, i)) fun α => hG (α, i)
  have h2 := stack_le_of_forall (Nat.cast_nonneg _) hi
  have h3 := le_comap_right h2 (TransferCertificate.uniform_fibers_equiv (boxLayerEquivPi σ q₃ N))
  have h4 := le_comap_equiv_left h3 (sumLayerEquivBoxPair σ q q₂ N)
  have h5 := le_of_agree_on_nondegenerate (compositeMap := replicateFamily N y) (y' := StructuralData.smul c (StructuralData.stack fun k => (ζ k).toStructuralData)) h4
    (fun _ _ => rfl)
    (fun D hD => by
      show c • (StructuralData.stack fun k => (ζ k).toStructuralData).Y D =
        coneSum Finset.univ fun i => c • (StructuralData.stack fun α => (ζ (α, i)).toStructuralData).Y fun o => boxLayerEquivPi σ q₃ N (D o) i
      rw [stack_apply_comm_eq _ D hD]
      show c • coneSum Finset.univ (fun i => (StructuralData.stack fun α => (ζ (α, i)).toStructuralData).Y fun o α => D o (α, i)) = _
      rw [AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry.smul_box_sum]
      rfl)
  have hcard : ((Fintype.card (σ × Fin N) : ℕ) : ℝ) = (Fintype.card σ : ℝ) * N := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [hcard]
  refine le_of_act_eq h5 fun a x => ?_
  funext k
  rcases k with ⟨α | α, i⟩
  · exact congrArg (fun t => a (Sum.inl α, i) + t)
      (Int.cast_natCast (R := ZMod (modulusPair σ q q₂ (Sum.inl α, i).1)) (x (α, i)).val).symm
  · exact (add_zero (a (Sum.inr α, i))).symm.trans
      (congrArg (fun t => a (Sum.inr α, i) + t) (Int.cast_zero (R := ZMod (modulusPair σ q q₂ (Sum.inr α, i).1))).symm)

end ZetaTheory.DefectVanishesOn.StageAssembly
