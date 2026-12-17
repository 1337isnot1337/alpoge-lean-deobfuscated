/- Reading edition
Regroups graded families into paired and remaining coordinates and proves that
evaluating stacked or glued families agrees with evaluating the corresponding
regrouped stacks. It also defines the first scaled coordinate projection, transport
of residues along a modulus equality, and balancedness of the scaled upper
projection. Warnings: `hScale10` is a coordinate type, not a scale hypothesis;
`hVanishing` is structural data, not a vanishing proof; `firstCoord2` and
`complexify_add_inj` are shared names and stay.
-/

module

public import P.Zeta.P.PairedCoordinateBoxDecomposition

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.PairedBoxDecomposition

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.WeightedStepFiberCompatibility.PairedProjectionTests

section Blocks

variable {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype Rest]
  [DecidableEq Rest] (e : PairDecomposition Pl Rest σ)


variable {w : ZeroEstimates.Setup2}

def blockFamilies {Q : σ → ℕ} [∀ α, NeZero (Q α)] (F : ∀ α, StructuralData w (ZMod (Q α))) : ∀ β, StructuralData w (SignedDigitExpansion e Q β)
  | .inl π => StructuralData.stack fun α => F (inj e π α)
  | .inr i => F (e (Sum.inr i))


theorem sumFamilies_Y_eq_box_sum {Γ ι : Type} [Fintype Γ] [Fintype ι] (F : ι → StructuralData w Γ) (X : SampleDomain → Γ) :
    (sumFamilies F).Y X = coneSum Finset.univ fun i => (F i).Y X := by
  unfold sumFamilies coneSum
  generalize (Finset.univ : Finset ι).toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    rw [← ih]
    rfl

omit [DecidableEq σ] [DecidableEq Pl] [DecidableEq Rest] in
theorem sum_eq_sum_pairs_and_remainder {M : Type} [AddCommMonoid M] (f : σ → M) :
    ∑ α, f α = ∑ β : Pl ⊕ Rest, Sum.elim (fun π => ∑ α₂ : hScale10, f (inj e π α₂)) (fun i => f (e (Sum.inr i))) β := by
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 1

theorem stack_Y_eq_block_stack_Y {Q : σ → ℕ} [∀ α, NeZero (Q α)] (F : ∀ α, StructuralData w (ZMod (Q α))) (X : SampleDomain → Box Q)
    (hX : Uniform2 X) : (StructuralData.stack F).Y X = (StructuralData.stack (blockFamilies e F)).Y fun o => splitBox e Q (X o) := by
  have hU := (nondegenerate_family_iff (E := fun α o => X o α)).mp hX
  obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep hU.2 (x := fun α => (F α).Y fun o => X o α)
    fun α => ⟨polar_of_firstMoment_eq_zero ((F α).mean _ (hU.1 α)), (F α).fix _ (hU.1 α)⟩
  have hProjEq : ∀ β, (blockFamilies e F β).Y (fun o => splitBox e Q (X o) β) =
      Sum.elim (fun π => coneSum Finset.univ fun α₂ : hScale10 => (F (inj e π α₂)).Y fun o => X o (inj e π α₂))
        (fun i => (F (e (Sum.inr i))).Y fun o => X o (e (Sum.inr i))) β := by
    rintro (π | i) <;> rfl
  show coneSum Finset.univ (fun α => (F α).Y fun o => X o α) =
    coneSum Finset.univ fun β => (blockFamilies e F β).Y fun o => splitBox e Q (X o) β
  rw [funext hProjEq]
  refine hK.cone_sum_eq_of_inner_sum_eq (fun α _ => hmem α) ?_ ?_
  · rintro (π | i) _
    · exact ZeroEstimates.boxSum_mem hK _ fun α₂ _ => hmem _
    · exact hmem _
  · intro z hz
    rw [sum_eq_sum_pairs_and_remainder e]
    refine Finset.sum_congr rfl ?_
    rintro (π | i) _
    · exact (DigitPartitionGeometry.gram_finset_box_sum hK hz fun α₂ _ => hmem _).symm
    · rfl

def firstCoord2 (a : ℕ) (Q : σ → ℕ) (π : Pl) (Y : Box (e₂.scaledModuli a (AlgNumbers e Q π))) : ZMod (e.scaledModuli a Q (e.up π)) :=
  ((Y (.inl ((), 0))).val : ZMod (e.scaledModuli a Q (e.up π)))

def zmodEquivOfEq {m n : ℕ} [NeZero m] [NeZero n] (h : m = n) : ZMod m ≃ ZMod n where
  toFun x := (x.val : ZMod n)
  invFun y := (y.val : ZMod m)
  left_inv x := by
    subst h
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]
  right_inv y := by
    subst h
    simp only [ZMod.natCast_val, ZMod.cast_id', id_eq]

theorem balanced_comp_equiv {Γ Δ Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Δ'] {f : Γ → Δ}
    (hf : isBalancedMap f) (g : Δ ≃ Δ') : isBalancedMap (g ∘ f) := by
  intro c
  have h1 := hf (g.symm c)
  have h2 : Nat.card {x // (g ∘ f) x = c} = Nat.card {x // f x = g.symm c} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => by simp [Equiv.eq_symm_apply])
  rw [h2, ← Fintype.card_congr g, h1]

theorem balanced_scaledUpperProj (a : ℕ) (Q : σ → ℕ) [∀ α, NeZero (e.scaledModuli a Q α)] (π : Pl) :
    isBalancedMap (firstCoord2 e a Q π) := by
  have h : firstCoord2 e a Q π = zmodEquivOfEq (complexify_add_inj e Q a π (Sum.inl ((), 0))).symm ∘ proj (Sum.inl ((), 0)) := rfl
  rw [h]
  exact balanced_comp_equiv (proj_balanced _) _

def gluedBlockFamilies {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.scaledModuli a Q α)] (ha : e.AdmissibleScale a Q)
    (J' : ∀ α, StructuralData w (ZMod (e.scaledModuli a Q α))) (hVanishing : ∀ π, StructuralData w (ZMod (Q (e.lo π)))) : ∀ β, StructuralData w (scaledBlock e a Q β)
  | .inl π => add (comap2 (firstCoord2 e a Q π) (balanced_scaledUpperProj e a Q π) (J' (e.up π)))
      (comap2 (e₂.mergedLowCoord a) (e₂.mergedLowCoord_balanced (admissibleScale_pair e ha π)) (hVanishing π))
  | .inr i => J' (e (Sum.inr i))


omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype Rest] [DecidableEq Rest] in
theorem natCast_val_roundtrip_of_eq {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) (x : ZMod n) :
    (((x.val : ZMod m)).val : ZMod n) = x := by
  subst h; simp

omit [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype Rest] [DecidableEq Rest] in
theorem val_nat_cast_val_of_eq {n m : ℕ} [NeZero n] [NeZero m] (h : n = m) (x : ZMod n) :
    ((x.val : ZMod m)).val = x.val := by
  subst h; simp

theorem scaledUpperProj_splitScaledBlocks {Q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.scaledModuli a Q α)] (π : Pl) (x : Box (e.scaledModuli a Q)) :
    firstCoord2 e a Q π (splitScaledBlocks e a Q x (.inl π)) = x (e.up π) :=
  natCast_val_roundtrip_of_eq (complexify_add_inj e Q a π (.inl ((), 0))) (x (e.up π))

theorem lowProj_splitScaledBlocks {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.scaledModuli a Q α)] (π : Pl)
    (x : Box (e.scaledModuli a Q)) :
    e₂.mergedLowCoord a (splitScaledBlocks e a Q x (.inl π) : Box (e₂.scaledModuli a (AlgNumbers e Q π))) = lowerResidueProj e a π x := by
  have h1 : ((splitScaledBlocks e a Q x (.inl π) : Box (e₂.scaledModuli a (AlgNumbers e Q π))) (e₂.up ())).val = (x (e.up π)).val :=
    val_nat_cast_val_of_eq (complexify_add_inj e Q a π (.inl ((), 0))) (x (e.up π))
  have h2 : ((splitScaledBlocks e a Q x (.inl π) : Box (e₂.scaledModuli a (AlgNumbers e Q π))) (e₂.lo ())).val = (x (e.lo π)).val :=
    val_nat_cast_val_of_eq (complexify_add_inj e Q a π (.inl ((), 1))) (x (e.lo π))
  have h3 : e₂.recoveredLowerValue a (splitScaledBlocks e a Q x (.inl π) : Box (e₂.scaledModuli a (AlgNumbers e Q π))) () = e.recoveredLowerValue a x π := by
    simp only [PairDecomposition.recoveredLowerValue, h1, h2]
  show ((e₂.recoveredLowerValue a (splitScaledBlocks e a Q x (.inl π) : Box (e₂.scaledModuli a (AlgNumbers e Q π))) () : ℕ) : ZMod (Q (e.lo π))) = _
  rw [h3]
  rfl

theorem gluedFamily_Y_eq_block_stack_Y {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.scaledModuli a Q α)] (ha : e.AdmissibleScale a Q)
    (J' : ∀ α, StructuralData w (ZMod (e.scaledModuli a Q α))) (hVanishing : ∀ π, StructuralData w (ZMod (Q (e.lo π)))) (X' : SampleDomain → Box (e.scaledModuli a Q))
    (hX' : Uniform2 X') : (gluedFamily e ha J' hVanishing).Y X' = (StructuralData.stack (gluedBlockFamilies e ha J' hVanishing)).Y fun o => splitScaledBlocks e a Q (X' o) := by
  have hW : Uniform2 fun o => splitScaledBlocks e a Q (X' o) := nondegenerate_comp_balanced (PrimeCoordinates.uniform_fibers_equiv (scaledBoxBlockEquiv e a Q)) X' hX'
  have hU := (nondegenerate_family_iff (E := fun β o => splitScaledBlocks e a Q (X' o) β)).mp hW
  set x : Pl ⊕ Rest → w.A.M.F := fun β => (gluedBlockFamilies e ha J' hVanishing β).Y fun o => splitScaledBlocks e a Q (X' o) β with hx
  obtain ⟨K, hK, hmem, -⟩ := exists_flatSubcone_of_indep hU.2 (x := x)
    fun β => ⟨polar_of_firstMoment_eq_zero ((gluedBlockFamilies e ha J' hVanishing β).mean _ (hU.1 β)), (gluedBlockFamilies e ha J' hVanishing β).fix _ (hU.1 β)⟩
  have hAddEq : ∀ π, (add (comap2 (proj (e.up π)) (proj_balanced _) (J' (e.up π)))
      (comap2 (lowerResidueProj e a π) (lower_residue_proj_balanced e ha π) (hVanishing π))).Y X' = x (.inl π) := by
    intro π
    show (J' (e.up π)).Y (fun o => X' o (e.up π)) ⊞₂ (hVanishing π).Y (fun o => lowerResidueProj e a π (X' o)) =
      (J' (e.up π)).Y (fun o => firstCoord2 e a Q π (splitScaledBlocks e a Q (X' o) (.inl π))) ⊞₂
        (hVanishing π).Y (fun o => e₂.mergedLowCoord a (splitScaledBlocks e a Q (X' o) (.inl π) : Box (e₂.scaledModuli a (AlgNumbers e Q π))))
    simp only [scaledUpperProj_splitScaledBlocks, lowProj_splitScaledBlocks]
  have hA : coneSum Finset.univ (fun π => x (.inl π)) ∈ K := ZeroEstimates.boxSum_mem hK _ fun π _ => hmem _
  have hB : coneSum Finset.univ (fun i => x (.inr i)) ∈ K := ZeroEstimates.boxSum_mem hK _ fun i _ => hmem _
  have h2 := PrimeCoordinates.cone_sum_fin_two ![coneSum Finset.univ (fun π => x (.inl π)), coneSum Finset.univ (fun i => x (.inr i))]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  calc (gluedFamily e ha J' hVanishing).Y X'
      = coneSum Finset.univ (fun π => x (.inl π)) ⊞₂ coneSum Finset.univ (fun i => x (.inr i)) := by
        show (sumFamilies _).Y X' ⊞₂ (sumFamilies _).Y X' = _
        rw [sumFamilies_Y_eq_box_sum, sumFamilies_Y_eq_box_sum]
        congr 1
        · congr 1
          funext π
          exact hAddEq π
    _ = coneSum Finset.univ x := by
        rw [← h2]
        refine hK.cone_sum_eq_of_inner_sum_eq ?_ (fun β _ => hmem β) ?_
        · intro j _
          fin_cases j
          · exact hA
          · exact hB
        · intro z hz
          rw [Fin.sum_univ_two, Fintype.sum_sum_type]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [DigitPartitionGeometry.gram_finset_box_sum hK hz fun π _ => hmem _, DigitPartitionGeometry.gram_finset_box_sum hK hz fun i _ => hmem _]


end Blocks

end ZetaTheory.PairedBoxDecomposition
