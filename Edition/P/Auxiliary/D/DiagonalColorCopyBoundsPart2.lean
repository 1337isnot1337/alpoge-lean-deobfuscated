/- Reading edition
Studies partial copies of a color onto extra planar points, proving each added copy
changes the evaluation by at most the spread increase times log of the color count, giving
two-sided bounds.
-/

module

public import P.Auxiliary.S.StackAndPowerEvaluationPart2
public import P.Auxiliary.S.SymmetricTaggingValuationGainPart2
import P.Auxiliary.C.ColorCopyTagValueBoundPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.StackedPowers
open WeightedTensor MultiplicitySlices
open Flat (halfSupportIntegral)

theorem value_increment_le_of_symmetry {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
    (F : Flat) {Γ I : Type} [Group Γ] [Fintype I] [DecidableEq I] [MulAction Γ I]
    [MulAction.IsPretransitive Γ I] (ρ : ∀ v, Γ →* Equiv.Perm (X v)) {T : (∀ v, X v) → ℚ}
    (h0 : T ≠ 0) (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) {wt : ∀ v, X v → ℝ}
    (hw : ∀ v g x, wt v (ρ v g x) = wt v x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) (hS' : ∀ v ∉ S, ∀ a, wt v a = 0)
    {u : V} (hu : u ∈ S) (c : ∀ v, X v → I) (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → EuclideanPlane)
    (q : V) : (ofFlat F.toTensorValuation y).weightedValue T wt + ((halfSupportIntegral fun v : (insert q S : Finset V) => y v) -
      halfSupportIntegral fun v : S => y v) * Real.log (Fintype.card I) ≤
      (ofFlat F.toTensorValuation y).weightedValue (copyColorToTag {u} q c T) fun v a => wt v a.1 := by
  classical
  rw [← le_sub_iff_add_le]
  refine (ofFlat F.toTensorValuation y).weighted_val_le_of_slice_bounds h0 wt fun n τ hτ => ?_
  set b : V → ℝ := fun v => ∑ l, wt v l * (τ v l : ℝ)
  have hWeightRelation : RatRestricts (coordinateSubmodule (fun _ a => a) T n τ) (cut2 T wt n b) :=
    rat_restricts_of_masked_comap (fun v a => HasMultiplicity a (τ v)) (fun _ a => a) (fun x hx => by
      beta_reduce at hx
      have hs : ∀ v, ∑ i, wt v (x v i) = b v := fun v => (hx v).sum_weights_eq (wt v)
      simp [multiplicity_slice_apply, cut2, hx, hs])
      fun x hx => (of_multiplicity_slice_ne_zero hx).1
  have hTauAction := hWeightRelation.ne_zero_of_ne_zero hτ
  haveI : MulAction.IsPretransitive (Fin n → Γ) (Fin n → I) :=
    ⟨fun x x' => ⟨_, funext fun i => (MulAction.exists_smul_eq Γ (x i) (x' i)).choose_spec⟩⟩
  have hSn : ∀ v ∉ S, ∀ (x : ∀ v, Fin n → X v) a, cut2 T wt n b (Function.update x v a) =
      cut2 T wt n b x := by
    intro v hWitness x a
    have hs : ∀ w, ∑ i, wt w (Function.update x v a w i) = ∑ i, wt w (x w i) := fun w => by
      rcases eq_or_ne w v with rfl | h
      · simp [hS' _ hWitness]
      · rw [Function.update_of_ne h]
    have hp : scale2 n T (Function.update x v a) = scale2 n T x := prod_congr rfl fun i _ => by
      show T (fun w => Function.update x v a w i) = T fun w => x w i
      rw [show (fun w => Function.update x v a w i) = Function.update (fun w => x w i) v (a i) from
        funext fun w => Function.apply_update (fun w (z : Fin n → X w) => z i) x v a w, hS v hWitness]
    simp only [cut2, hs, hp]
  have h2 := equivariant_coordinate_value_gain F (fun v => MonoidHom.mk' (fun g : Fin n → Γ =>
      Equiv.piCongrRight fun i => ρ v (g i)) fun g g' => by ext; simp [Equiv.Perm.mul_apply])
    (cut2 T wt n b) hTauAction (fun g x => by simp [cut2, scale2, hw, hT]) S hSn hu (fun v a i => c v (a i))
    (fun g x => funext fun i => by simp [hc, Pi.smul_apply']) y q
  have hsup : ∀ z, copyColorToTag {u} q (fun v a i => c v (a i)) (cut2 T wt n b) z ≠ 0 →
      ∀ v, ∑ i, wt v ((z v).1 i) = b v := fun z hz v => by_contra fun hWitness => hz (by
        simp only [copyColorToTag, cut2]; split_ifs with h1 h2 <;> first | rfl | exact absurd (h2 v) hWitness)
  have h3 := (ofFlat F.toTensorValuation y).val_add_weight_le_tensor_pow
    ((restricts_copy_common_label (c := c) (singleton_nonempty u) (by simp) q).ne_zero_of_ne_zero h0) (fun v a => wt v a.1)
    ((restricts_copy_common_label (singleton_nonempty u) (by simp) q).ne_zero_of_ne_zero hTauAction)
    (fun v (z : (Fin n → X v) × (Fin n → I)) => ∑ i, wt v (z.1 i) = b v)
    (fun _ z i => (z.1 i, z.2 i))
    (fun z hz => by
      beta_reduce at hz; rw [tensor_pow_copy_common_label]; simp [copyColorToTag, cut2, hz])
    hsup (w := ∑ v, b v) fun z hz => (sum_congr rfl fun v _ => (hsup z hz v).symm).le
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h2
  have h1 := F.toTensorValuation.upper_companion hWeightRelation y
  simp only [ofFlat_val] at h3 ⊢
  have h4 : frequencyWeight wt τ = ∑ v, b v := rfl
  linarith

variable (F : Flat) (a : WeightedTensor) {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (v₀ : a.V)
  (c : a.X v₀ → M)
  (q : Q → EuclideanPlane)

open Classical in
def partialCopyTensor (D : Finset Q) (z : ∀ v, (a.diagonalColorTensor v₀ c q).X v) : ℚ :=
  if ∀ p ∈ D, z (.inr p) = c (z (.inl v₀)) then a.T fun v => z (.inl v) else 0

def extendedSupport (S : Finset a.V) (D : Finset Q) : Finset (a.diagonalColorTensor v₀ c q).V := S.disjSum D

private theorem copy_coord_eq_of_ne_zero {D : Finset Q} {z : ∀ v, (a.diagonalColorTensor v₀ c q).X v}
    (h : partialCopyTensor a v₀ c q D z ≠ 0) : ∀ p ∈ D, z (.inr p) = c (z (.inl v₀)) :=
  fun p hp => by_contra fun hn => h (by rw [partialCopyTensor, if_neg fun h' => hn (h' p hp)])

theorem upper_stack_attach_copies (z : ∀ v, (a.diagonalColorTensor v₀ c q).X v) :
    (a.diagonalColorTensor v₀ c q).UpperStack z = a.UpperStack fun v => z (.inl v) := by
  unfold WeightedTensor.UpperStack
  congr 1
  exact (Fintype.sum_sum_type _).trans (by simp [WeightedTensor.diagonalColorTensor])

theorem partialCopyTensor_univ : partialCopyTensor a v₀ c q univ = (a.diagonalColorTensor v₀ c q).T := by
  funext z; simp only [partialCopyTensor, WeightedTensor.diagonalColorTensor]; congr 1; simp

open Classical in
theorem partialCopyTensor_insert (D : Finset Q) (p : Q) (z : ∀ v, (a.diagonalColorTensor v₀ c q).X v) :
    partialCopyTensor a v₀ c q (insert p D) z =
    if z (.inr p) = c (z (.inl v₀)) then partialCopyTensor a v₀ c q D z else 0 := by
  simp [partialCopyTensor, ite_and]

theorem extendedSupport_insert (S : Finset a.V) (D : Finset Q) (p : Q) :
    extendedSupport a v₀ c q S (insert p D) = insert (.inr p) (extendedSupport a v₀ c q S D) := by
  unfold extendedSupport WeightedTensor.diagonalColorTensor
  ext (v | v) <;> simp

theorem integral_extendedSupport_empty (S : Finset a.V) :
    (halfSupportIntegral fun v : extendedSupport a v₀ c q S ∅ => (a.diagonalColorTensor v₀ c q).y v) = halfSupportIntegral fun v : S => a.y v :=
  halfSupport_congr_range _ _ (by ext; unfold extendedSupport WeightedTensor.diagonalColorTensor; simp [Sum.exists])

theorem integral_extendedSupport_univ (S : Finset a.V) :
    (halfSupportIntegral fun v : extendedSupport a v₀ c q S univ => (a.diagonalColorTensor v₀ c q).y v) =
      halfSupportIntegral (Sum.elim (fun v : S => a.y v) q) :=
  halfSupport_congr_range _ _ (by ext; unfold extendedSupport WeightedTensor.diagonalColorTensor; simp [Sum.exists])

theorem step_to_partialCopy (D : Finset Q) (m₀ : ∀ p ∉ D, M) :
    a.ForwardStep ((a.diagonalColorTensor v₀ c q).withTensor2 (partialCopyTensor a v₀ c q D)) := by
  refine ForwardStep.of_unique_match ⟨a.V ⊕ Q, Sum.elim a.y q, Sum.inl, id, fun _ => rfl, fun _ => rfl,
    fun z x x' => Sum.elim (fun v => x' (.inl v) = x v)
      (fun p => ∀ hp : p ∉ D, x' (.inr p) = m₀ p hp) z,
    ?_⟩ ?_ ?_ ?_
  · rintro (v | p) x₁ x₂ x₁' x₂' h h'
    · simp [h v rfl, h' (.inl v) rfl]
    · simp [h' (.inr p) rfl]
  · intro x x' h0 hA
    obtain rfl : (fun v => x' (.inl v)) = x := funext fun v => hA (.inl v)
    exact ⟨(if_pos (copy_coord_eq_of_ne_zero a v₀ c q h0)).symm, (upper_stack_attach_copies a v₀ c q x').ge⟩
  · intro x x₁ x₂ h1 h2 hA1 hA2
    ext (v | p)
    · exact Eq.trans (hA1 (.inl v)) (Eq.symm (hA2 (.inl v)))
    · by_cases hp : p ∈ D
      · rw [copy_coord_eq_of_ne_zero a v₀ c q h1 p hp, copy_coord_eq_of_ne_zero a v₀ c q h2 p hp]
        exact congrArg c (Eq.trans (hA1 (.inl v₀)) (Eq.symm (hA2 (.inl v₀))))
      · exact Eq.trans (hA1 (.inr p) hp) (Eq.symm (hA2 (.inr p) hp))
  · intro x hx
    refine ⟨fun | .inl v => x v | .inr p => if hp : p ∈ D then c (x v₀) else m₀ p hp, ?_, ?_⟩
    · simp only [WeightedTensor.withTensor2]
      rwa [partialCopyTensor, if_pos fun p hp => by simp [hp]; rfl]
    · rintro (v | p)
      exacts [rfl, fun hp => dif_neg hp]

theorem partialCopyTensor_ne_zero (h0 : a.T ≠ 0) (D : Finset Q) : partialCopyTensor a v₀ c q D ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  refine Function.ne_iff.2 ⟨fun | .inl v => x v | .inr _ => c (x v₀), ?_⟩
  simp [partialCopyTensor]
  exact ⟨fun _ _ => rfl, hx⟩

theorem step_to_copyExtension : a.ForwardStep (a.diagonalColorTensor v₀ c q) := by
  have := step_to_partialCopy a v₀ c q univ fun p hp => (hp (mem_univ p)).elim
  rwa [partialCopyTensor_univ] at this

def partialCopyValue (D : Finset Q) : ℝ := ((a.diagonalColorTensor v₀ c q).withTensor2 (partialCopyTensor a v₀ c q D)).eval3 F

private theorem partial_copy_value_eq (D : Finset Q) : partialCopyValue F a v₀ c q D =
    (ofFlat F.toTensorValuation (a.diagonalColorTensor v₀ c q).y).weightedValue (partialCopyTensor a v₀ c q D) (a.diagonalColorTensor v₀ c q).wt + a.w0 := rfl

theorem partialCopyValue_empty (h0 : a.T ≠ 0) : partialCopyValue F a v₀ c q ∅ = a.eval3 F := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  have h1 : ((a.diagonalColorTensor v₀ c q).withTensor2 (partialCopyTensor a v₀ c q ∅)).ForwardStep a :=
    ForwardStep.of_predicate_reindex Sum.inl (fun _ => rfl) (fun _ _ => True) (fun _ x => x)
      (fun z _ => if_pos (by simp))
      (fun _ _ _ => trivial) fun z _ => (upper_stack_attach_copies a v₀ c q z).le
  exact le_antisymm (ForwardStep.value_le F h1 (partialCopyTensor_ne_zero a v₀ c q h0 ∅))
    (ForwardStep.value_le F (step_to_partialCopy a v₀ c q ∅ fun _ _ => c (x v₀)) h0)

theorem partialCopyValue_univ : partialCopyValue F a v₀ c q univ = (a.diagonalColorTensor v₀ c q).eval3 F := by
  rw [partialCopyValue, partialCopyTensor_univ]; rfl

variable (c : ∀ v, a.X v → M)

def copyColoring : ∀ v, (a.diagonalColorTensor v₀ (c v₀) q).X v → M := Sum.rec c fun _ m => m

theorem partialCopyValue_insert_le (h0 : a.T ≠ 0) (S : Finset a.V)
    (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) (D : Finset Q) (p : Q) :
    partialCopyValue F a v₀ (c v₀) q (insert p D) ≤ partialCopyValue F a v₀ (c v₀) q D +
      ((halfSupportIntegral fun v : extendedSupport a v₀ (c v₀) q S (insert p D) => (a.diagonalColorTensor v₀ (c v₀) q).y v) -
        halfSupportIntegral fun v : extendedSupport a v₀ (c v₀) q S D => (a.diagonalColorTensor v₀ (c v₀) q).y v) *
        Real.log (Fintype.card M) := by
  classical
  have hNonzeroValueOnSet : ∀ z, partialCopyTensor a v₀ (c v₀) q D z ≠ 0 → ∀ u ∈ extendedSupport a v₀ (c v₀) q S D,
      copyColoring a v₀ q c u (z u) = c v₀ (z (.inl v₀)) := by
    rintro z hz (v | p') hu
    · exact hc (fun v => z (.inl v)) (fun h' => hz (by rw [partialCopyTensor, h', ite_self]))
        v (inl_mem_disjSum.1 hu) v₀ h₀
    · exact copy_coord_eq_of_ne_zero a v₀ (c v₀) q hz p' (inr_mem_disjSum.1 hu)
  have hf : ∀ z, partialCopyTensor a v₀ (c v₀) q (insert p D) z = copyColorToTag (extendedSupport a v₀ (c v₀) q S D) (.inr p)
      (copyColoring a v₀ q c) (partialCopyTensor a v₀ (c v₀) q D) fun v => (z v, copyColoring a v₀ q c v (z v)) := by
    intro z
    simp only [partialCopyTensor_insert, copyColorToTag]
    split_ifs with hA hB hB
    · rfl
    · by_contra hz; exact hB fun u hu => (hNonzeroValueOnSet z hz u hu).trans hA.symm
    · exact (hA (hB _ (inl_mem_disjSum.2 h₀)).symm).elim
    · rfl
  have h1 := (ofFlat F.toTensorValuation (a.diagonalColorTensor v₀ (c v₀) q).y).weighted_le_of_pullback
    (fun v x => (x, copyColoring a v₀ q c v x)) hf
    (partialCopyTensor_ne_zero a v₀ (c v₀) q h0 _) (ws := (a.diagonalColorTensor v₀ (c v₀) q).wt)
    (wt := fun v x => (a.diagonalColorTensor v₀ (c v₀) q).wt v x.1) fun _ _ => le_rfl
  have h2 := MultiplicitySlices.weighted_val_copy_color_le F.toTensorValuation (S := extendedSupport a v₀ (c v₀) q S D) (c := copyColoring a v₀ q c)
    (partialCopyTensor_ne_zero a v₀ (c v₀) q h0 D) (a.diagonalColorTensor v₀ (c v₀) q).y (a.diagonalColorTensor v₀ (c v₀) q).wt
    ⟨.inl v₀, inl_mem_disjSum.2 h₀⟩
    (fun x hx u hu v hWitness => (hNonzeroValueOnSet x hx u hu).trans (hNonzeroValueOnSet x hx v hWitness).symm)
    (.inr p)
  rw [g_eq_half_support_integral F, g_eq_half_support_integral F, ← extendedSupport_insert] at h2
  simp only [partial_copy_value_eq]
  linarith

theorem copyExtension_value_le (h0 : a.T ≠ 0) (S : Finset a.V)
    (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v))
    (h₀ : v₀ ∈ S) : (a.diagonalColorTensor v₀ (c v₀) q).eval3 F ≤ a.eval3 F +
      (halfSupportIntegral (Sum.elim (fun v : S => a.y v) q) - halfSupportIntegral fun v : S => a.y v) *
      Real.log (Fintype.card M) := by
  rw [← partialCopyValue_univ, ← integral_extendedSupport_univ a v₀ (c v₀) q S]
  induction (univ : Finset Q) using Finset.induction_on with
  | empty => rw [partialCopyValue_empty F a v₀ _ q h0, integral_extendedSupport_empty]; simp
  | @insert p D _ ih => linarith [partialCopyValue_insert_le F a v₀ q c h0 S hc h₀ D p]

section
variable {Γ : Type} [Group Γ] [MulAction Γ M] [MulAction.IsPretransitive Γ M]
  (ρ : ∀ v, Γ →* Equiv.Perm (a.X v))
  (h0 : a.T ≠ 0) (hT : ∀ g x, a.T (fun v => ρ v g (x v)) = a.T x)
  (hw : ∀ v g x, a.wt v (ρ v g x) = a.wt v x)
  (hc : ∀ g x, c v₀ (ρ v₀ g x) = g • c v₀ x)
include h0 hT hw hc

theorem partialCopyValue_insert_ge (D : Finset Q) {p : Q} (hp : p ∉ D) : partialCopyValue F a v₀ (c v₀) q D +
    ((halfSupportIntegral fun v : extendedSupport a v₀ (c v₀) q univ (insert p D) => (a.diagonalColorTensor v₀ (c v₀) q).y v) -
      halfSupportIntegral fun v : extendedSupport a v₀ (c v₀) q univ D => (a.diagonalColorTensor v₀ (c v₀) q).y v) *
      Real.log (Fintype.card M) ≤
    partialCopyValue F a v₀ (c v₀) q (insert p D) := by
  classical
  have hInlAgreement : ∀ x x' : ∀ v, (a.diagonalColorTensor v₀ (c v₀) q).X v, (∀ v, x (.inl v) = x' (.inl v)) →
      (∀ p ∈ D, x (.inr p) = x' (.inr p)) →
      partialCopyTensor a v₀ (c v₀) q D x = partialCopyTensor a v₀ (c v₀) q D x' := by
    intro x x' h1 h2
    simp +contextual [partialCopyTensor, h1, h2]
  let ρ' : ∀ v, Γ →* Equiv.Perm ((a.diagonalColorTensor v₀ (c v₀) q).X v) := fun
    | .inl v => ρ v
    | .inr _ => MulAction.toPermHom Γ M
  let f : ∀ v, (a.diagonalColorTensor v₀ (c v₀) q).X v × M → (a.diagonalColorTensor v₀ (c v₀) q).X v := fun
    | .inl _ => Prod.fst
    | .inr p' => fun x => if p' = p then x.2 else x.1
  have h1 := value_increment_le_of_symmetry F ρ' (partialCopyTensor_ne_zero a v₀ (c v₀) q h0 D) (fun g x => by
      unfold partialCopyTensor
      congr 1
      · refine propext (forall₂_congr fun p' _ => ?_)
        show g • @id M (x (.inr p')) = c v₀ (ρ v₀ g (x (.inl v₀))) ↔ _
        exact (Eq.congr_right (hc g _)).trans (smul_left_cancel_iff g)
      · exact hT g fun v => x (.inl v)) (wt := (a.diagonalColorTensor v₀ (c v₀) q).wt)
    (by rintro (v | _) g x; exacts [hw v g x, rfl]) (extendedSupport a v₀ (c v₀) q univ D)
    (by
      rintro (v | p') hWitness x m
      · exact (hWitness (inl_mem_disjSum.2 (mem_univ v))).elim
      · exact hInlAgreement _ _ (fun v => Function.update_of_ne Sum.inl_ne_inr _ _) fun p'' hp'' =>
          Function.update_of_ne (fun h => hWitness (inr_mem_disjSum.2 (by cases h; exact hp''))) _ _)
    (by rintro (v | _) hWitness m; exacts [(hWitness (inl_mem_disjSum.2 (mem_univ v))).elim, rfl])
    (inl_mem_disjSum.2 (mem_univ v₀)) (copyColoring a v₀ q c) hc (a.diagonalColorTensor v₀ (c v₀) q).y (.inr p)
  have hR := (restricts_copy_common_label (c := copyColoring a v₀ q c) (singleton_nonempty (Sum.inl v₀))
    (fun _ _ u hu v hWitness => by rw [mem_singleton.1 hu, mem_singleton.1 hWitness]) (.inr p)).ne_zero_of_ne_zero
    (partialCopyTensor_ne_zero a v₀ (c v₀) q h0 D)
  have hf : ∀ z, copyColorToTag {.inl v₀} (.inr p) (copyColoring a v₀ q c) (partialCopyTensor a v₀ (c v₀) q D) z =
      partialCopyTensor a v₀ (c v₀) q (insert p D) fun v => f v (z v) := by
    intro z
    rw [partialCopyTensor_insert, hInlAgreement (fun v => f v (z v)) (fun v => (z v).1) (fun _ => rfl)
      fun p' hp' => if_neg fun h : p' = p => hp (h ▸ hp')]
    simp only [copyColorToTag, copyColoring, f, eq_self_iff_true, ↓reduceIte]
    exact if_congr ⟨fun h => (h _ (mem_singleton_self _)).symm,
      fun h u hu => by obtain rfl := mem_singleton.1 hu; exact h.symm⟩ rfl rfl
  have h2 := (ofFlat F.toTensorValuation (a.diagonalColorTensor v₀ (c v₀) q).y).weighted_le_of_pullback f hf hR
    (ws := fun v x => (a.diagonalColorTensor v₀ (c v₀) q).wt v x.1) (wt := (a.diagonalColorTensor v₀ (c v₀) q).wt)
    (by rintro (v | _) x <;> exact le_rfl)
  rw [← extendedSupport_insert] at h1
  simp only [partial_copy_value_eq]
  linarith

theorem copyExtension_value_ge : a.eval3 F + (halfSupportIntegral (Sum.elim a.y q) - halfSupportIntegral a.y) * Real.log (Fintype.card M) ≤
    (a.diagonalColorTensor v₀ (c v₀) q).eval3 F := by
  have e1 : halfSupportIntegral (Sum.elim a.y q) = halfSupportIntegral (Sum.elim (fun v : (univ : Finset a.V) => a.y v) q) :=
    halfSupport_congr_range _ _ (by ext; simp [Sum.exists])
  have e2 : halfSupportIntegral a.y = halfSupportIntegral fun v : (univ : Finset a.V) => a.y v := halfSupport_congr_range _ _ (by ext; simp)
  rw [e1, e2, ← partialCopyValue_univ, ← integral_extendedSupport_univ a v₀ (c v₀) q univ]
  induction (univ : Finset Q) using Finset.induction_on with
  | empty => rw [partialCopyValue_empty F a v₀ _ q h0, integral_extendedSupport_empty]; simp
  | @insert p D hp ih => linarith [partialCopyValue_insert_ge F a v₀ q c ρ h0 hT hw hc D hp]
end

end AuxiliaryTheory.PlanarValuation.StackedPowers
