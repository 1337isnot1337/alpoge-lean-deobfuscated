/- Reading edition
Splits residue coordinates along a sum decomposition. The left projection of
the split equivalence is balanced. Cone sums split as a box sum of left and
right parts. Under invariance and mean-zero hypotheses, the distance from a
cone sum to zero is the square root of the sum of squared coordinate norms.
Uniform stack approximation transfers to the left pullback when right weights
vanish, and to the left pushforward when right moduli are large with
logarithms in the stated window and right vanishing weights exist. The error
changes in each transfer.
Name warnings: dominates_pullbackLeft and dominates_pushLeft conclude
UniformStackApproximation, not a domination order. hComm8 states coordinatewise
Uniform2 uniformity, not commutativity. hAIdentity states uniformity in one
proof and an identity equation in the other.
-/

module

public import P.Zeta.D.DominatedValuationPredicate
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.A.ActionComparisonCalculus
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
public import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds
public import P.PrimeCoordinates.R.RationalFiniteDegreeElements
public import P.PrimeCoordinates.F.FixedPolarOrthogonalityAndBoxSums
public import P.ZeroEstimates.I.IndependentBoxSumIdentities
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.F.FlatSubconeFiniteBoxSums
public import P.ZeroEstimates.S.SupportedDegreeZeroSplitting

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ σ₁ σ₀ : Type} [Fintype σ] [DecidableEq σ] [Fintype σ₁]
  [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] {q : σ → ℕ} [∀ α, NeZero (q α)]


private theorem balanced_equiv_fst {Γ Δ Φ : Type} [Fintype Γ] [Fintype Δ] [Fintype Φ] (E : Γ ≃ Δ × Φ) :
    isBalancedMap fun a => (E a).1 := by
  intro c
  have h1 : Nat.card {a // (E a).1 = c} = Nat.card {b : Δ × Φ // b.1 = c} :=
    Nat.card_congr (E.subtypeEquiv fun _ => Iff.rfl)
  have h2 : Nat.card {b : Δ × Φ // b.1 = c} = Fintype.card Φ := by
    rw [Nat.card_congr (⟨fun b => b.1.2, fun f => ⟨(c, f), rfl⟩, fun b => by
      obtain ⟨⟨leftComponent, rightComponent⟩, hb⟩ := b
      simp only at hb
      subst hb
      rfl, fun _ => rfl⟩ : {b : Δ × Φ // b.1 = c} ≃ Φ)]
    exact Nat.card_eq_fintype_card
  rw [h1, h2, Fintype.card_congr E, Fintype.card_prod, mul_comm]

private theorem balanced_equiv_snd {Γ Δ Φ : Type} [Fintype Γ] [Fintype Δ] [Fintype Φ] (E : Γ ≃ Δ × Φ) :
    isBalancedMap fun a => (E a).2 :=
  balanced_equiv_fst (E.trans (Equiv.prodComm Δ Φ))

private theorem bijective_coordinate_translation {τ : Type} {Q q : τ → ℕ} (d : ∀ i, ZMod (q i)) :
    Function.Bijective fun a : (∀ i, ZMod (Q i)) => liftAdd a d := by
  refine ⟨fun a b hab => funext fun i => ?_, fun b => ⟨fun i => b i - ((d i).val : ZMod (Q i)), ?_⟩⟩
  · have := congrFun hab i
    simpa [liftAdd] using this
  · funext i
    simp [liftAdd]

private theorem boxSum_split_of_sum_equiv {σ σ₁ σ₀ : Type} [Fintype σ] [DecidableEq σ] [Fintype σ₁]
    [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] (e : σ ≃ σ₁ ⊕ σ₀) {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (A : SampleDomain → ∀ α, Γ α) (hA : Uniform2 A) (u : σ → w.A.M.F)
    (hu : ∀ α, Invariant2 (fun o => A o α) (u α) ∧ (u α).mean2 = 0) :
    coneSum Finset.univ u =
      coneSum Finset.univ (fun i => u (e.symm (Sum.inl i))) ⊞₂ coneSum Finset.univ (fun j => u (e.symm (Sum.inr j))) := by
  obtain ⟨𝒦, hFlatSubcone, hmem, -⟩ := exists_flatSubcone_of_indep (W := w.A.toEquivariantModel)
    ((nondegenerate_family_iff (E := fun α o => A o α)).1 hA).2 (x := u) (fun α => ⟨polar_of_firstMoment_eq_zero (hu α).2, (hu α).1⟩)
  rw [hFlatSubcone.finsetBoxSum_embedding e.symm.toEmbedding hmem (fun a ha => absurd ⟨e a, by simp⟩ ha)]
  exact boxSum_univ_sum_split hFlatSubcone (u := u ∘ e.symm) (fun s => hmem _)

private theorem le_congr_moduli {τ : Type} [Fintype τ] [DecidableEq τ]
    {a : τ → ℕ → ℝ → ℝ≥0} {q₁ : τ → ℕ} [∀ i, NeZero (q₁ i)] {Q Q' : τ → ℕ} [∀ i, NeZero (Q i)] [∀ i, NeZero (Q' i)]
    (hQ : Q' = Q) (J' : ∀ i, w.VanishingWeights sc (Q' i) (a i)) (J : ∀ i, w.VanishingWeights sc (Q i) (a i))
    (hIndexJ : ∀ i, HEq (J' i) (J i)) (y : StructuralData w (∀ i, ZMod (q₁ i))) {ε : ℝ}
    (h : Le liftAdd (StructuralData.stack fun i => (J' i).toRationalApproximantFamily.toStructuralData) y ε) :
    Le liftAdd (StructuralData.stack fun i => (J i).toRationalApproximantFamily.toStructuralData) y ε := by
  subst hQ
  have hJEq : J' = J := funext fun i => eq_of_heq (hIndexJ i)
  subst hJEq
  exact h

private theorem norm_le_of_zero_weights {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q a)
    (ha : ∀ m μ, a m μ = 0) {X : SampleDomain → ZMod q} (hX : Uniform2 X) : norm2 (J.Y X) ≤ sc.e := by
  obtain ⟨P, hPMem, hP⟩ := PrimeWeights2.ForMostGoodPrimes.exists sc.ω (J.names X hX) sc.e_lt_one
  obtain ⟨E, hE⟩ := J.exists_nondegenerate_approx2 w hX P hPMem
  have hd := hP E (IsApproximateReduction.mono hE (by linarith [sc.tauPos]))
  have h7 := sc.ω.primeGe P hPMem
  have hlo : sc.lo ≤ (P : ℝ) := (sc.bounded2 P hPMem).1
  have hc : norm2 (w.cone2 P sc.n a E) ^ 2 = crossEnergy sc.n a a := by
    rw [← inner_self, w.gram_cone_eq_block_min_gram2 P h7 J.toBoundedStep J.toBoundedStep (IsApproximateReduction.exists_uniform_multiplier_of_lifts hE), block_min_gram_eq_of_window_support w.uniform_zilber_pink_of_reduction hlo J.supp J.supp]
  have h0 : crossEnergy sc.n a a = 0 := by
    have : a = fun _ _ => 0 := funext fun m => funext fun μ => ha m μ
    subst this
    simp [crossEnergy]
  have hc0 : norm2 (w.cone2 P sc.n a E) = 0 := by
    rw [h0] at hc
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hc
  have hxc : |norm2 (J.Y X) - norm2 (w.cone2 P sc.n a E)| ≤ sc.e := by
    rw [← AuxiliaryTheory.ArithmeticModel.norm_reduce P (J.Y X)]
    exact (abs_dist_sub_le _ _ 0).trans hd
  rw [hc0, sub_zero] at hxc
  exact (le_abs_self _).trans hxc

private theorem dist_boxSum_zero_eq_sqrt {τ : Type} [Fintype τ] [DecidableEq τ] {Γ : τ → Type} [∀ j, Fintype (Γ j)]
    (A : SampleDomain → ∀ j, Γ j) (hA : Uniform2 A) (u : τ → w.A.M.F)
    (hu : ∀ j, Invariant2 (fun o => A o j) (u j) ∧ (u j).mean2 = 0) :
    dist (coneSum Finset.univ u) 0 = √(∑ j, norm2 (u j) ^ 2) := by
  have hI := ((nondegenerate_family_iff (E := fun j o => A o j)).1 hA).2
  have h0 : ∀ j, (0 : w.A.M.F) ∈ stabilizerSlice w.A (fun o => A o j) := fun j => (tangent_realization_stabilizer_slice w.A _).1
  have hd := (dist_sq_and_box_sum_of_mutually_indep w.A hI (x := u) (x' := fun _ => 0) (fun j => ⟨(hu j).1, (hu j).2⟩) h0).1
  rw [finsetBoxSum_zero (fun _ _ => rfl)] at hd
  have hn : ∀ k, dist (u k) 0 = norm2 (u k) := fun k => rfl
  simp only [hn] at hd
  rw [← hd, Real.sqrt_sq dist_nonneg]

def splitResidueEquiv (e : σ ≃ σ₁ ⊕ σ₀) (q : σ → ℕ) :
    (∀ α, ZMod (q α)) ≃ (∀ i, ZMod (q (e.symm (Sum.inl i)))) × (∀ j, ZMod (q (e.symm (Sum.inr j)))) :=
  (Equiv.piCongrLeft (fun α => ZMod (q α)) e.symm).symm.trans
    (Equiv.sumPiEquivProdPi fun s => ZMod (q (e.symm s)))

theorem balanced_splitResidue_fst (e : σ ≃ σ₁ ⊕ σ₀) :
    isBalancedMap fun X : (∀ α, ZMod (q α)) => (splitResidueEquiv e q X).1 :=
  balanced_equiv_fst (splitResidueEquiv e q)

omit [Fintype σ] [DecidableEq σ] [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] in
private theorem splitResidueEquiv_fst_apply (e : σ ≃ σ₁ ⊕ σ₀) (q : σ → ℕ) (X : ∀ α, ZMod (q α)) (i : σ₁) :
    (splitResidueEquiv e q X).1 i = X (e.symm (Sum.inl i)) := rfl

omit [Fintype σ] [DecidableEq σ] [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] in
private theorem splitResidueEquiv_snd_apply (e : σ ≃ σ₁ ⊕ σ₀) (q : σ → ℕ) (X : ∀ α, ZMod (q α)) (j : σ₀) :
    (splitResidueEquiv e q X).2 j = X (e.symm (Sum.inr j)) := rfl

def pullbackLeft (e : σ ≃ σ₁ ⊕ σ₀) (y : StructuralData w (∀ i, ZMod (q (e.symm (Sum.inl i))))) : StructuralData w (∀ α, ZMod (q α)) :=
  comap2 (fun X => (splitResidueEquiv e q X).1) (balanced_splitResidue_fst e) y

def pushLeft (e : σ ≃ σ₁ ⊕ σ₀) (y : StructuralData w (∀ α, ZMod (q α))) :
    StructuralData w (∀ i, ZMod (q (e.symm (Sum.inl i)))) :=
  push (comap2 (splitResidueEquiv e q).symm (PrimeCoordinates.uniform_fibers_equiv _) y)

variable {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

theorem dominates_pullbackLeft (e : σ ≃ σ₁ ⊕ σ₀) (y : StructuralData w (∀ i, ZMod (q (e.symm (Sum.inl i)))))
    (hp0 : ∀ j m μ, p (e.symm (Sum.inr j)) m μ = 0)
    (hδ : 0 ≤ δ) (h : UniformStackApproximation sc (fun i => p (e.symm (Sum.inl i))) y lo U δ) :
    UniformStackApproximation sc p (pullbackLeft e y) lo U (δ + 300 * sc.e) := by
  intro Q _ hQ hQl J
  have h1 := h (fun i => Q (e.symm (Sum.inl i))) (fun i => hQ _) (fun i => hQl _)
    (fun i => J (e.symm (Sum.inl i)))
  refine ⟨fun d => bijective_coordinate_translation d, fun A X hAIdentity => ?_⟩
  let E : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
    { toFun := fun pr => (liftAdd pr.1 pr.2, pr.2)
      invFun := fun pr => (fun α => pr.1 α - ((pr.2 α).val : ZMod (Q α)), pr.2)
      left_inv := fun pr => by ext <;> simp [liftAdd]
      right_inv := fun pr => by ext <;> simp [liftAdd] }
  let A' : SampleDomain → ∀ α, ZMod (Q α) := fun o => liftAdd (A o) (X o)
  have hA : Uniform2 A := Uniform2.comp hAIdentity (balanced_equiv_fst (Equiv.refl _))
  have hA' : Uniform2 A' := Uniform2.comp hAIdentity (balanced_equiv_fst E)
  have hFirstCoordsUniform : Uniform2 fun o => ((splitResidueEquiv e Q (A o)).1, (splitResidueEquiv e q (X o)).1) :=
    Uniform2.comp hAIdentity (balanced_equiv_fst
      (((splitResidueEquiv e Q).prodCongr (splitResidueEquiv e q)).trans (Equiv.prodProdProdComm _ _ _ _)))
  have hFirstCoordsEstimate := h1.2 (fun o => (splitResidueEquiv e Q (A o)).1) (fun o => (splitResidueEquiv e q (X o)).1) hFirstCoordsUniform
  have hComm8 := ((nondegenerate_family_iff (E := fun α o => A o α)).1 hA).1
  have hACoordUniform := ((nondegenerate_family_iff (E := fun α o => A' o α)).1 hA').1
  have hsA := boxSum_split_of_sum_equiv e A hA (fun α => (J α).Y (fun o => A o α))
    (fun α => ⟨(J α).fix _ (hComm8 α), (J α).mean _ (hComm8 α)⟩)
  have hConeSumSplitAPrime := boxSum_split_of_sum_equiv e A' hA' (fun α => (J α).Y (fun o => A' o α))
    (fun α => ⟨(J α).fix _ (hACoordUniform α), (J α).mean _ (hACoordUniform α)⟩)
  have hForAllUniformB : ∀ B : SampleDomain → ∀ α, ZMod (Q α), Uniform2 B →
      dist (coneSum Finset.univ fun j => (J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j)))) 0 ≤
        sc.e * √(Fintype.card σ₀) := by
    intro B hB
    have hB0 : Uniform2 fun o => (splitResidueEquiv e Q (B o)).2 := Uniform2.comp hB (balanced_equiv_snd (splitResidueEquiv e Q))
    have hBComponent := ((nondegenerate_family_iff (E := fun j o => (splitResidueEquiv e Q (B o)).2 j)).1 hB0).1
    rw [dist_boxSum_zero_eq_sqrt (fun o => (splitResidueEquiv e Q (B o)).2) hB0
      (fun j => (J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j))))
      (fun j => ⟨(J _).fix _ (hBComponent j), (J _).mean _ (hBComponent j)⟩)]
    have hle : ∑ j, norm2 ((J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j)))) ^ 2 ≤
        (sc.e * √(Fintype.card σ₀)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      calc ∑ j, norm2 ((J (e.symm (Sum.inr j))).Y (fun o => B o (e.symm (Sum.inr j)))) ^ 2
          ≤ ∑ _j : σ₀, sc.e ^ 2 := Finset.sum_le_sum fun j _ =>
            pow_le_pow_left₀ (normOf_nonneg _) (norm_le_of_zero_weights (J _) (hp0 j) (hBComponent j)) 2
        _ = sc.e ^ 2 * Fintype.card σ₀ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    exact (Real.sqrt_le_sqrt hle).trans (Real.sqrt_sq (mul_nonneg sc.tPowInvPos.le (Real.sqrt_nonneg _))).le
  have hz := hForAllUniformB A hA
  have hz' := hForAllUniformB A' hA'
  show dist (coneSum Finset.univ (fun α => (J α).Y (fun o => A o α)) ⊞₂ y.Y _)
    (coneSum Finset.univ (fun α => (J α).Y (fun o => A' o α)) ⊞₂ y.Y _) ≤ _
  rw [hsA, hConeSumSplitAPrime]
  set Y := y.Y fun o => (splitResidueEquiv e q (X o)).1
  set P₁ := coneSum Finset.univ fun i => (J (e.symm (Sum.inl i))).Y (fun o => A o (e.symm (Sum.inl i)))
  set P₁' := coneSum Finset.univ fun i => (J (e.symm (Sum.inl i))).Y (fun o => A' o (e.symm (Sum.inl i)))
  set P₀ := coneSum Finset.univ fun j => (J (e.symm (Sum.inr j))).Y (fun o => A o (e.symm (Sum.inr j)))
  set rightSum := coneSum Finset.univ fun j => (J (e.symm (Sum.inr j))).Y (fun o => A' o (e.symm (Sum.inr j)))
  have hDistLeftLe : dist (P₁ ⊞₂ Y) (P₁' ⊞₂ Y) ≤ δ * √(Fintype.card σ₁) := hFirstCoordsEstimate
  have hDistAddLeNorm : ∀ a b : w.A.M.F, dist ((a ⊞₂ b) ⊞₂ Y) (a ⊞₂ Y) ≤ dist b 0 := fun a b => by
    refine (EquivariantPartitions.dist_box_le_left _ _ _).trans ?_
    calc dist (a ⊞₂ b) a = dist (a ⊞₂ b) (a ⊞₂ 0) := by rw [box_zero]
      _ ≤ dist b 0 := TowerApproximation.dist_box_le_left _ _ _
  have hDistCombinedLe : dist ((P₁ ⊞₂ P₀) ⊞₂ Y) ((P₁' ⊞₂ rightSum) ⊞₂ Y) ≤
      sc.e * √(Fintype.card σ₀) + δ * √(Fintype.card σ₁) + sc.e * √(Fintype.card σ₀) := by
    calc _ ≤ dist ((P₁ ⊞₂ P₀) ⊞₂ Y) (P₁ ⊞₂ Y) + dist (P₁ ⊞₂ Y) (P₁' ⊞₂ Y) + dist (P₁' ⊞₂ Y) ((P₁' ⊞₂ rightSum) ⊞₂ Y) :=
          dist_triangle4 _ _ _ _
      _ ≤ _ := by
        gcongr
        · exact (hDistAddLeNorm _ _).trans hz
        · rw [dist_comm]; exact (hDistAddLeNorm _ _).trans hz'
  refine hDistCombinedLe.trans ?_
  have hcard : Fintype.card σ = Fintype.card σ₁ + Fintype.card σ₀ := by
    rw [Fintype.card_congr e, Fintype.card_sum]
  have h0 : √(Fintype.card σ₀ : ℝ) ≤ √(Fintype.card σ) :=
    Real.sqrt_le_sqrt (by rw [hcard]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ₁) : (0 : ℝ) ≤ _)])
  have hSqrtCardLeftLe : √(Fintype.card σ₁ : ℝ) ≤ √(Fintype.card σ) :=
    Real.sqrt_le_sqrt (by rw [hcard]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card σ₀) : (0 : ℝ) ≤ _)])
  have he := sc.tPowInvPos
  have hsq : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hSqrtCardLeftLe hδ, mul_le_mul_of_nonneg_left h0 he.le]

theorem dominates_pushLeft (e : σ ≃ σ₁ ⊕ σ₀) (y : StructuralData w (∀ α, ZMod (q α))) {Q₀ : σ₀ → ℕ} [∀ j, NeZero (Q₀ j)]
    (hqMulTPowLe : ∀ j, (q (e.symm (Sum.inr j)) : ℝ) * sc.T ^ 10 ≤ Q₀ j)
    (hLogQZeroRange : ∀ j, lo ≤ Real.log (Q₀ j) ∧ Real.log (Q₀ j) ≤ U)
    (weightsZero : ∀ j, w.VanishingWeights sc (Q₀ j) (p (e.symm (Sum.inr j)))) (h : UniformStackApproximation sc p y lo U δ) :
    UniformStackApproximation sc (fun i => p (e.symm (Sum.inl i))) (pushLeft e y) lo U
      (δ * √((Fintype.card σ : ℝ) / Fintype.card σ₁)) := by
  intro Q₁ _ hQ₁ hLogQOne J₁
  by_cases hc : Fintype.card σ₁ = 0
  · have : IsEmpty σ₁ := Fintype.card_eq_zero_iff.1 hc
    refine ⟨fun d => bijective_coordinate_translation d, fun A X _ => ?_⟩
    have hAIdentity : (fun o => liftAdd (A o) (X o)) = A := funext fun o => funext fun i => isEmptyElim i
    rw [hAIdentity, dist_self, hc]
    simp
  have hc0 : (0 : ℝ) < Fintype.card σ₁ := by exact_mod_cast Nat.pos_of_ne_zero hc
  have hS : ∀ s, NeZero (Sum.elim Q₁ Q₀ s) := fun s => by cases s <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  let Q : σ → ℕ := fun α => Sum.elim Q₁ Q₀ (e α)
  have hQNeZero2 : ∀ α, NeZero (Q α) := fun α => hS (e α)
  let K : ∀ s, w.VanishingWeights sc (Sum.elim Q₁ Q₀ s) (p (e.symm s)) := fun s =>
    Sum.rec (motive := fun s => w.VanishingWeights sc (Sum.elim Q₁ Q₀ s) (p (e.symm s))) (fun i => J₁ i) (fun j => weightsZero j) s
  let J : ∀ α, w.VanishingWeights sc (Q α) (p α) := fun α =>
    cast (congrArg (fun b => w.VanishingWeights sc (Q α) b) (congrArg p (e.symm_apply_apply α))) (K (e α))
  have hJK : ∀ α, HEq (J α) (K (e α)) := fun α => cast_heq _ _
  have hScaledQLeElim : ∀ s, (q (e.symm s) : ℝ) * sc.T ^ 10 ≤ ((Sum.elim Q₁ Q₀ s : ℕ) : ℝ) := by
    intro s; cases s with
    | inl i => exact hQ₁ i
    | inr j => exact hqMulTPowLe j
  have hsL : ∀ s, lo ≤ Real.log ((Sum.elim Q₁ Q₀ s : ℕ) : ℝ) ∧ Real.log ((Sum.elim Q₁ Q₀ s : ℕ) : ℝ) ≤ U := by
    intro s; cases s with
    | inl i => exact hLogQOne i
    | inr j => exact hLogQZeroRange j
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α := fun α => by
    have := hScaledQLeElim (e α); rwa [e.symm_apply_apply] at this
  have hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U := fun α => hsL (e α)
  have hQFamily := h Q hQ hQl J
  have h2 := le_comap_right hQFamily (PrimeCoordinates.uniform_fibers_equiv (splitResidueEquiv e q).symm)
  have h3 := le_comap_equiv_left h2 (splitResidueEquiv e Q).symm
  have hfst : ∀ (pr : (∀ i, ZMod (Q (e.symm (Sum.inl i)))) × (∀ j, ZMod (Q (e.symm (Sum.inr j)))))
      (d : (∀ i, ZMod (q (e.symm (Sum.inl i)))) × (∀ j, ZMod (q (e.symm (Sum.inr j))))),
      ((splitResidueEquiv e Q).symm.symm (liftAdd ((splitResidueEquiv e Q).symm pr) ((splitResidueEquiv e q).symm d))).1 =
        liftAdd pr.1 d.1 := by
    intro pr d
    funext i
    have h1 : (splitResidueEquiv e Q).symm pr (e.symm (Sum.inl i)) = pr.1 i :=
      congrArg (fun z => z.1 i) ((splitResidueEquiv e Q).apply_symm_apply pr)
    have h2 : (splitResidueEquiv e q).symm d (e.symm (Sum.inl i)) = d.1 i :=
      congrArg (fun z => z.1 i) ((splitResidueEquiv e q).apply_symm_apply d)
    show (splitResidueEquiv e Q).symm pr (e.symm (Sum.inl i)) +
      (((splitResidueEquiv e q).symm d (e.symm (Sum.inl i))).val : ZMod (Q (e.symm (Sum.inl i)))) = _
    rw [h1, h2]
    rfl
  have h4 := le_push_left (actPair := fun (a : ∀ i, ZMod (Q (e.symm (Sum.inl i))))
    (d : (∀ i, ZMod (q (e.symm (Sum.inl i)))) × (∀ j, ZMod (q (e.symm (Sum.inr j))))) => liftAdd a d.1)
    (fun d => bijective_coordinate_translation d.1) hfst h3
  have h5 := le_push_right (actPair := liftAdd) (fun _ _ => rfl) h4
  have hn : ControlledApprox (push (comap2 (splitResidueEquiv e Q).symm (TransferCertificate.uniform_fibers_equiv (splitResidueEquiv e Q).symm)
      (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)))
      (StructuralData.stack fun i => (J (e.symm (Sum.inl i))).toRationalApproximantFamily.toStructuralData) 0 := by
    intro X₁ hX₁
    obtain ⟨V, hV, hVIndepX⟩ := exists_nondegenerate_indep (∀ j, ZMod (Q (e.symm (Sum.inr j)))) hX₁.1
    have hp : Uniform2 (pair2 X₁ V) :=
      Uniform2.comp (nondegenerate_pair_iff.2 ⟨hV, hX₁, hVIndepX⟩) (PrimeCoordinates.uniform_fibers_equiv (Equiv.prodComm _ _))
    rw [push_apply_of_nondegenerate_pair _ X₁ V hp]
    let A : SampleDomain → ∀ α, ZMod (Q α) := fun o => (splitResidueEquiv e Q).symm (X₁ o, V o)
    have hA : Uniform2 A := Uniform2.comp hp (PrimeCoordinates.uniform_fibers_equiv (splitResidueEquiv e Q).symm)
    have hComm8 := ((nondegenerate_family_iff (E := fun α o => A o α)).1 hA).1
    have hsplit := boxSum_split_of_sum_equiv e A hA (fun α => (J α).Y (fun o => A o α))
      (fun α => ⟨(J α).fix _ (hComm8 α), (J α).mean _ (hComm8 α)⟩)
    have hA1 : ∀ i, (fun o => A o (e.symm (Sum.inl i))) = fun o => X₁ o i := fun i => funext fun o =>
      congrArg (fun z => z.1 i) ((splitResidueEquiv e Q).apply_symm_apply (X₁ o, V o))
    have hRightCoordsEqV : ∀ j, (fun o => A o (e.symm (Sum.inr j))) = fun o => V o j := fun j => funext fun o =>
      congrArg (fun z => z.2 j) ((splitResidueEquiv e Q).apply_symm_apply (X₁ o, V o))
    simp only [hA1, hRightCoordsEqV] at hsplit
    have hY : (comap2 (splitResidueEquiv e Q).symm (TransferCertificate.uniform_fibers_equiv (splitResidueEquiv e Q).symm)
        (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData)).Y (pair2 X₁ V) =
        coneSum Finset.univ (fun α => (J α).Y (fun o => A o α)) := rfl
    rw [hY, hsplit]
    set P₁ := coneSum Finset.univ fun i => (J (e.symm (Sum.inl i))).Y fun o => X₁ o i with hP₁
    set P₀ := coneSum Finset.univ fun j => (J (e.symm (Sum.inr j))).Y fun o => V o j with hP₀
    have hLeftStackEq : P₁ = (StructuralData.stack fun i => (J (e.symm (Sum.inl i))).toRationalApproximantFamily.toStructuralData).Y X₁ := rfl
    have hRightStackEq : P₀ = (StructuralData.stack fun j => (J (e.symm (Sum.inr j))).toRationalApproximantFamily.toStructuralData).Y V := rfl
    have hLeftFixed : Invariant2 X₁ P₁ := hLeftStackEq ▸ (StructuralData.stack fun i => (J (e.symm (Sum.inl i))).toRationalApproximantFamily.toStructuralData).fix X₁ hX₁
    have hRightFixed : Invariant2 V P₀ := hRightStackEq ▸ (StructuralData.stack fun j => (J (e.symm (Sum.inr j))).toRationalApproximantFamily.toStructuralData).fix V hV
    have hPZeroMean : P₀.mean2 = 0 := hRightStackEq ▸ (StructuralData.stack fun j => (J (e.symm (Sum.inr j))).toRationalApproximantFamily.toStructuralData).mean V hV
    rw [box_comm, proj_box_eq_of_indep hVIndepX (Locality.factors_through_self X₁) (polar_of_firstMoment_eq_zero hPZeroMean) hRightFixed hLeftFixed,
      TowerApproximation.stabilizer_proj_eq_of_fixed hLeftFixed, ← hLeftStackEq, dist_self]
  have hFinalDistBound := le_mono_error2 (le_of_close_left h5 hn) (le_of_eq (by ring : δ * √(Fintype.card σ) + 2 * 0 = δ * √(Fintype.card σ)))
  have hfin : δ * √(Fintype.card σ) = δ * √((Fintype.card σ : ℝ) / Fintype.card σ₁) * √(Fintype.card σ₁) := by
    rw [mul_assoc, ← Real.sqrt_mul (div_nonneg (Nat.cast_nonneg _) hc0.le), div_mul_cancel₀ _ hc0.ne']
  rw [← hfin]
  have hQe : (fun i => Q (e.symm (Sum.inl i))) = Q₁ := funext fun i => by
    show Sum.elim Q₁ Q₀ (e (e.symm (Sum.inl i))) = Q₁ i
    rw [e.apply_symm_apply]; rfl
  refine le_congr_moduli (q₁ := fun i => q (e.symm (Sum.inl i))) hQe (fun i => J (e.symm (Sum.inl i))) J₁
    (fun i => ?_) (pushLeft e y) hFinalDistBound
  refine (hJK _).trans ?_
  exact congr_arg_heq K (e.apply_symm_apply (Sum.inl i))

end ZetaTheory.PrimePowerApproximation
