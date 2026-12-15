/- Reading edition
Builds matrix gadgets from labeled tensor families using constant families and state
embeddings, computes their entries and weights, and shows the augmented gadget reaches the
gadget with appended constant columns and identity matrix.
-/

module

public import P.Auxiliary.B.BlockReplicationExponentCalculusPart2
public import P.Auxiliary.C.CompatibilityRadiusReachesRelationPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.BlockCalculus
variable {A ι ρ : Type} [Fintype A] [Fintype ι] [Fintype ρ]

open Classical in
@[reducible] def combinedLabels (a : ι → Compatibility A) : LabelSpace where
  L := Σ i, (a i).L
  X p := Option ((a p.1).X p.2)
  d p := (a p.1).d p.2
  wt p o := o.elim 0 ((a p.1).wt p.2)
  blank _ := none
  weight_blank _ := rfl

@[reducible] def matrixGadget (a : ι → Compatibility A) (v : Matrix ρ ι ℚ) : Condition (combinedLabels a) (ρ × A) where
  O := ι
  Z := Unit
  T i _ k x := v k.1 i * WeightedTensor.embedBranch (X := fun i => (a i).X) i ((a i).T k.2) x
  w i := (a i).w0

def constantFamily (ρ A : Type) [Fintype A] (c : ℝ) : ρ → Compatibility A := fun _ => (Compatibility.basis2 A).up c

open Classical in
def indicatorPoint (c : ℝ) (k : ρ × A) : ∀ l, (Compatibility.matrixBlock (constantFamily ρ A c)).X l :=
  Option.rec k.1 fun p => if p.1 = k.1 then some k.2 else none

theorem indicatorPoint_injective (c : ℝ) : Function.Injective (indicatorPoint (ρ := ρ) (A := A) c) := by
  intro k k' h
  have h1 : k.1 = k'.1 := congrFun h none
  have h2 := congrFun h (some ⟨k.1, ()⟩)
  simp [indicatorPoint, h1] at h2
  exact Prod.ext h1 (Option.some.inj h2)

theorem T_indicatorPoint (c : ℝ) (k : ρ × A) : (Compatibility.matrixBlock (constantFamily ρ A c)).T k (indicatorPoint c k) = 1 := by
  classical
  show (if k.1 = k.1 then _ else 0) = 1
  simp only [eq_self, ite_true]
  refine (single_eq (X := fun r => (constantFamily ρ A c r).X) (i := k.1) (x := fun _ => k.2) ?_ ?_).trans
    ?_
  · intro j l hj
    simp [indicatorPoint, hj]
  · intro l
    simp [indicatorPoint]
  · simp [constantFamily, Compatibility.up, Compatibility.basis2]

theorem eq_indicatorPoint_of_T_ne_zero {c : ℝ} {k : ρ × A} {z} (h : (Compatibility.matrixBlock (constantFamily ρ A c)).T k z ≠ 0) :
    z = indicatorPoint c k := by
  classical
  change (if z none = k.1 then _ else 0) ≠ 0 at h
  split_ifs at h with h0
  · obtain ⟨h1, x, h2, h3⟩ := single_ne_zero_cases h
    simp [constantFamily, Compatibility.up, Compatibility.basis2] at h3
    funext l
    rcases l with _ | ⟨r, ⟨⟩⟩
    · exact h0
    · by_cases hr : r = k.1
      · subst hr
        exact (h2 ()).trans ((congrArg some h3).trans (ite_eq_left rfl).symm)
      · exact (h1 r () hr).trans (ite_eq_right hr).symm
  · exact absurd rfl h

private theorem option_elim_zero_const_zero {α : Type} (o : Option α) : o.elim 0 (fun _ => (0 : ℝ)) = 0 := by
  cases o <;> rfl

private theorem assemble_components_eq {L O Z K : Type} {X : L → Type} (x : ∀ v, CellSide.weightedColumnBlocks O Z K X v) :
    CellSide.assemble2 (x .o) (x .z) (x .t) (fun l => x (.auxiliaryBlockCompatibility l)) = x := by
  funext v
  cases v <;> rfl

variable (s c : ℝ) (a : ι → Compatibility A) (v : Matrix ρ ι ℚ)

def embedState (i : ι) (k : ρ × A) (x : ∀ l, (combinedLabels a).X l) :
    ∀ l, (matrixPair s (constantFamily ρ A c) a v).X l :=
  Sum.rec (indicatorPoint c k) (Option.rec i x)

theorem matrix_pair_tensor_apply (i k x) :
    (matrixPair s (constantFamily ρ A c) a v).T (embedState s c a v i k x) = (matrixGadget a v).T i () k x := by
  classical
  have hb : ∀ β, β ≠ k →
      (Compatibility.matrixBlock (constantFamily ρ A c)).T β (fun l => embedState s c a v i k x (.inl l)) = 0 := fun β hβ => by
    by_contra h
    exact hβ (indicatorPoint_injective c (a₁ := k) (eq_indicatorPoint_of_T_ne_zero h)).symm
  show ∑ β, ∑ α, _ = _
  rw [Finset.sum_eq_single k (fun β _ hβ => by simp [hb β hβ]) (by simp)]
  rw [Finset.sum_eq_single (i, k.2) ?_ (by simp)]
  · erw [T_indicatorPoint, mul_one]
    exact congrArg₂ (· * ·) (ite_eq_left rfl) (ite_eq_left rfl)
  · rintro ⟨j, ω⟩ _ hPairCondition
    by_cases hj : i = j
    · subst hj
      have : k.2 ≠ ω := fun e => hPairCondition (by rw [e])
      simp [this]
    · have : (Compatibility.matrixBlock a).T (j, ω) (fun l => embedState s c a v i k x (.inr l)) = 0 := ite_eq_right hj
      simp [this]

theorem exists_embedState_of_T_ne_zero (z) (h : (matrixPair s (constantFamily ρ A c) a v).T z ≠ 0) :
    ∃ i k x, z = embedState s c a v i k x := by
  classical
  obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨α, -, hα⟩ := Finset.exists_ne_zero_of_sum_ne_zero hβ
  have hr := eq_indicatorPoint_of_T_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hα))
  have ha := right_ne_zero_of_mul hα
  change (if z (.inr none) = α.1 then _ else 0) ≠ 0 at ha
  split_ifs at ha with h0
  · refine ⟨α.1, β, fun p => z (.inr (some p)), funext fun l => ?_⟩
    rcases l with l | _ | p
    · exact congrFun hr l
    · exact h0
    · rfl
  · exact absurd rfl ha

theorem weight_embedState (i k x) : (matrixPair s (constantFamily ρ A c) a v).UpperStack (embedState s c a v i k x) =
    c + ((a i).w0 + ∑ l, (combinedLabels a).wt l (x l)) - s * Real.log (Fintype.card A) := by
  simp only [WeightedTensor.UpperStack]
  erw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  simp [matrixPair, contract2, WeightedTensor.up, Compatibility.matrixBlock, constantFamily, Compatibility.up, Compatibility.basis2, embedState]
  erw [Finset.sum_eq_zero fun p _ => option_elim_zero_const_zero (indicatorPoint c k (some p))]
  ring

theorem ex_eq_exp_mul_ex_matrixGadget (F : Flat) {c G : ℝ} (hc : c = 0) (hG : 0 < G) :
    (matrixPair s (constantFamily ρ A c) a v).ex F G =
      Real.exp (-(s * Real.log (Fintype.card A)) / G) * (matrixGadget a v).ex F s s G := by
  have hi := degenerates_both_of_injective (a := ((matrixGadget a v).toTensor3 s s).up (-(s * Real.log (Fintype.card A))))
    (b := matrixPair s (constantFamily ρ A c) a v) (fun x => embedState s c a v (x .o) (x .t) fun l => x (.auxiliaryBlockCompatibility l))
    ?_ ?_ ?_ ?_ ?_
  · rw [← le_antisymm (WeightedTensor.Reaches.ex_le F hi.1 hG) (WeightedTensor.Reaches.ex_le F hi.2 hG), WeightedTensor.ex_up]
  · intro v' x₁ x₂ hx
    rcases v' with l | _ | p
    · have : x₁ .t = x₂ .t := hx .t (by
        cases l <;> simp [matrixPair, contract2, WeightedTensor.up, Compatibility.matrixBlock, constantFamily, Compatibility.up, Compatibility.basis2, LabelSpace.stageFactor]
        rfl)
      show indicatorPoint c (x₁ .t) l = indicatorPoint c (x₂ .t) l
      rw [this]
    · exact hx .o (by simp [matrixPair, contract2, WeightedTensor.up, Compatibility.matrixBlock, LabelSpace.stageFactor])
    · exact hx (.auxiliaryBlockCompatibility p) rfl
  · intro x₁ x₂ h
    funext v
    rcases v with _ | _ | _ | l
    · exact congrFun h (.inr none)
    · rfl
    · exact indicatorPoint_injective c (funext fun l => congrFun h (.inl l))
    · exact congrFun h (.inr (some l))
  · intro x
    exact (matrix_pair_tensor_apply s c a v _ _ _).symm
  · intro x' hx'
    obtain ⟨i, k, x, rfl⟩ := exists_embedState_of_T_ne_zero s c a v x' hx'
    exact ⟨CellSide.assemble2 i () k x, rfl⟩
  · intro x _
    obtain ⟨i, b, k, y, rfl⟩ : ∃ i b k y, x = CellSide.assemble2 i b k y := ⟨_, _, _, _, (assemble_components_eq x).symm⟩
    show _ = (matrixPair s (constantFamily ρ A c) a v).UpperStack (embedState s c a v i k y)
    rw [weight_embedState]
    have hu : (((matrixGadget a v).toTensor3 s s).up (-(s * Real.log (Fintype.card A)))).UpperStack
        (CellSide.assemble2 i b k y) =
          ((matrixGadget a v).toTensor3 s s).UpperStack (CellSide.assemble2 i b k y) - s * Real.log (Fintype.card A) := by
      simp only [WeightedTensor.UpperStack, WeightedTensor.up]
      rw [zero_add, add_zero, ← sub_eq_add_neg]
      rfl
    rw [hu, Condition.weight_toTensor_assemble, hc]
    ring

@[reducible] def augmentedGadget : Condition (combinedLabels a) (ρ × A) where
  O := ι ⊕ ρ × A
  Z := Unit
  T := Sum.elim (matrixGadget a v).T (Condition.leftBlankBlock (combinedLabels a) (ρ × A)).T
  w := Sum.elim (matrixGadget a v).w fun _ => 0

theorem intervalModel_restricts_augmented : (Condition.leftBlankBlock (combinedLabels a) (ρ × A)).RatRestricts (augmentedGadget a v) :=
  Condition.RatRestricts.of_maps Sum.inr id (fun _ _ => rfl) fun _ => le_rfl

theorem augmented_sub_inl : (augmentedGadget a v).sub2 .inl = matrixGadget a v := rfl

def appendConstant (ρ : Type) (a : ι → Compatibility A) : ι ⊕ ρ → Compatibility A := Sum.elim a (constantFamily ρ A 0)

open Classical in
def extendState (o : ι ⊕ ρ × A) (x : ∀ l, (combinedLabels a).X l) : ∀ l, (combinedLabels (appendConstant ρ a)).X l
  | ⟨.inl i, l⟩ => x ⟨i, l⟩
  | ⟨.inr r, _⟩ => o.elim (fun _ => none) fun k => if r = k.1 then some k.2 else none

theorem single_eq_single_extend (i : ι) (T : (∀ l, (a i).X l) → ℚ) (x) :
    WeightedTensor.embedBranch (X := fun i => (a i).X) i T x =
      WeightedTensor.embedBranch (X := fun j => (appendConstant ρ a j).X) (.inl i) T (extendState a (.inl i) x) := by
  unfold WeightedTensor.embedBranch
  congr 1
  refine propext
    ⟨fun h j l hj => ?_, fun h j l hj => h (.inl j) l fun e => hj (Sum.inl_injective e)⟩
  rcases j with j | r
  · exact h j l fun e => hj (congrArg _ e)
  · rfl

open Classical in
theorem single_inr_extend (k : ρ × A) (ω : A) (x) :
    WeightedTensor.embedBranch (X := fun j => (appendConstant ρ a j).X) (.inr k.1) ((Compatibility.basis2 A).T ω)
        (extendState a (.inr k) x) =
      if k.2 = ω ∧ x = (combinedLabels a).blank then 1 else 0 := by
  by_cases hx : x = (combinedLabels a).blank
  · subst hx
    refine (single_eq (x := fun _ => k.2) ?_ ?_).trans ?_
    · rintro (j | r) l hj
      · rfl
      · exact ite_eq_right fun e => hj (by rw [e])
    · intro l
      exact ite_eq_left rfl
    · simp [Compatibility.basis2]
  · rw [ite_eq_right fun h => hx h.2]
    by_contra h
    exact hx (funext fun ⟨i, l⟩ => (single_ne_zero_cases h).1 (.inl i) l Sum.inl_ne_inr)

theorem sum_wt_extendState (o : ι ⊕ ρ × A) (x) :
    ∑ l, (combinedLabels (appendConstant ρ a)).wt l (extendState a o x l) = ∑ l, (combinedLabels a).wt l (x l) := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma, Fintype.sum_sum_type]
  simp [extendState, appendConstant, constantFamily, Compatibility.up, Compatibility.basis2, option_elim_zero_const_zero]
  rfl

theorem augmented_degenerates_fromCols [DecidableEq ρ] (h : ℝ) :
    ((augmentedGadget a v).toTensor3 h s).Reaches ((matrixGadget (appendConstant ρ a) (Matrix.fromCols v 1)).toTensor3 h s) := by
  refine comparison_of_local_map (fun x => CellSide.assemble2 (Sum.map id Prod.fst (x .o)) () (x .t)
    (extendState a (x .o) fun l => x (.auxiliaryBlockCompatibility l))) ?_ ?_ ?_
  · intro v' x₁ x₂ hx
    rcases v' with _ | _ | _ | ⟨j | r, l⟩
    · exact congrArg _ (hx .o rfl)
    · rfl
    · exact hx .t rfl
    · exact hx (.auxiliaryBlockCompatibility ⟨j, l⟩) rfl
    · exact congrArg (fun o => extendState a o (fun l => x₁ (.auxiliaryBlockCompatibility l)) ⟨.inr r, l⟩)
        (hx .o (by simp [LabelSpace.stageFactor, appendConstant, constantFamily, Compatibility.up, Compatibility.basis2]))
  · intro x
    obtain ⟨o, b, k, y, rfl⟩ : ∃ o b k y, x = CellSide.assemble2 o b k y := ⟨_, _, _, _, (assemble_components_eq x).symm⟩
    rcases o with i | k'
    · show v k.1 i * _ = Matrix.fromCols v 1 k.1 (.inl i) * _
      rw [Matrix.fromCols_apply_inl, single_eq_single_extend (ρ := ρ)]
      rfl
    · show (Condition.leftBlankBlock (combinedLabels a) (ρ × A)).T k' () k y = (1 : Matrix ρ ρ ℚ) k.1 k'.1 *
          WeightedTensor.embedBranch (X := fun j => (appendConstant ρ a j).X) (.inr k'.1) ((Compatibility.basis2 A).T k.2)
            (extendState a (.inr k') y)
      rw [Matrix.one_apply, single_inr_extend]
      by_cases h1 : k'.1 = k.1 <;> by_cases h2 : k'.2 = k.2
      · obtain rfl : k' = k := Prod.ext h1 h2
        by_cases hy : y = fun _ => none
        · rw [ite_eq_left rfl, ite_eq_left ⟨rfl, hy⟩, one_mul]
          exact ite_eq_left ⟨rfl, hy⟩
        · rw [ite_eq_left rfl, ite_eq_right fun h => hy h.2, one_mul]
          exact ite_eq_right fun h => hy h.2
      all_goals simp [h1, h2, Prod.ext_iff, eq_comm (a := k.1)]
  · intro x _
    obtain ⟨o, b, k, y, rfl⟩ : ∃ o b k y, x = CellSide.assemble2 o b k y := ⟨_, _, _, _, (assemble_components_eq x).symm⟩
    apply le_of_eq
    erw [Condition.weight_toTensor_assemble, Condition.weight_toTensor_assemble, sum_wt_extendState]
    rcases o with i | k'
    · rfl
    · simp [appendConstant, constantFamily, Compatibility.up, Compatibility.basis2, CellSide.assemble2]

end AuxiliaryTheory.PlanarValuation.BlockCalculus
