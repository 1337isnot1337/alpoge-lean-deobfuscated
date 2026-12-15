/- Reading edition
Bounds the stage-chain Gram pairing for a constant stage pair and common power modulus by
a polynomial factor in cardinality and stages times an inverse power of Z.
-/

module

public import P.Zeta.S.StageChainGramOptionMonotonicity
public import P.Zeta.S.StageChainZeroCoordinateReduction
public import P.Zeta.S.StageChainModulusChangeBound
public import P.Zeta.S.StageChainGramUniformBound
public import P.Zeta.J.JointNondegeneracyFamilyOperations
public import P.Zeta.S.SwapStepExchange
public import P.Zeta.M.MultisetCornerTransportBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.ZeroDensityData2.StageChainGram
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem chain_gram_const_stage_le (hH : Quantitative2.BandApproximantExists L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r₁ r₂ : ℕ) (F F' : ℕ → DepthProfile L) (n Q : ℕ) [NeZero Q], ProductCompatibility E m r₁ r₂ F F' → (∃ e, Q = E.P ^ e) →
      E.AdmissibleModulus m (r₁ + r₂) Q → E.AdmissibleModulus m (r₁ + r₂) (Q * E.Υ ^ 2) → E.AdmissibleModulus m (r₁ + r₂) (Q * E.Υ ^ 4) →
      IsAdmissibleExtension E.w E.sc m Q → IsAdmissibleExtension E.w E.sc m (Q * E.Υ ^ 2) → ((n + r₂ + 1 : ℕ) : ℝ) ≤ E.Z ^ κ →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : ∀ _ : ι, SampleDomain → ResidueVector E.w.D Q), Fintype.card ι = n →
        E.jointlyNondegenerate X → E.gramPairing F F' (fun _ => (r₁, r₂)) (fun _ => Q) X ≤
          4 * n * (r₁ + 1) * (r₂ + 1) ^ 2 * (3 * (E.Z ^ k)⁻¹) := by
  intro κ k
  obtain ⟨cA, hA⟩ := chain_gram_restrict_some_le hH κ k
  obtain ⟨cR, hR⟩ := chain_gram_drop_zero_stage hH κ k
  obtain ⟨cD, hD⟩ := liftWithHigh hH κ k
  obtain ⟨cS, hS⟩ := ZetaTheory.ZeroDensityData2.swap hH κ k
  obtain ⟨cB, hB⟩ := bound hH κ
  refine ⟨max (max cA cR) (max (max cD cS) cB), fun E hE => ?_⟩
  have hWithinA : E.withinBounds cA := ZetaTheory.ZeroDensityData2.withinBounds.mono (le_trans (le_max_left cA cR) (le_max_left _ _)) hE
  have hWithinR : E.withinBounds cR := ZetaTheory.ZeroDensityData2.withinBounds.mono (le_trans (le_max_right cA cR) (le_max_left _ _)) hE
  have hWithinD : E.withinBounds cD :=
    ZetaTheory.ZeroDensityData2.withinBounds.mono (le_trans (le_trans (le_max_left cD cS) (le_max_left _ cB)) (le_max_right _ _)) hE
  have hWithinS : E.withinBounds cS :=
    ZetaTheory.ZeroDensityData2.withinBounds.mono (le_trans (le_trans (le_max_right cD cS) (le_max_left _ cB)) (le_max_right _ _)) hE
  have hWithinB : E.withinBounds cB := ZetaTheory.ZeroDensityData2.withinBounds.mono (le_trans (le_max_right _ cB) (le_max_right _ _)) hE
  intro m r₁ r₂ F F' n Q _ hProdCompat hQ hFieldCond hFirstRank hSecondRank hRankCond hSizeHyp hN ι _ _ X hcard hX
  obtain ⟨hm1, hMoment, hmn, hCube, hOneLe, hCTwoLe, hT⟩ := id hProdCompat
  have hInvZPowNonneg : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith [E.hundred_le]) k)
  have hSingletonSum : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ),
      Multiset.card (∑ z, ({t z} : Multiset (ℕ × ℕ))) = Fintype.card ν := by
    intro ν _ t
    classical
    have key : ∀ s : Finset ν, Multiset.card (∑ z ∈ s, ({t z} : Multiset (ℕ × ℕ))) = s.card := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp
      · intro a s ha ih
        rw [Finset.sum_insert ha, Multiset.card_add, ih, Finset.card_insert_of_notMem ha, Multiset.card_singleton]
        ring
    rw [key, Finset.card_univ]
  have hMemSingletonSum : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ) (z : ν), t z ∈ ∑ z', ({t z'} : Multiset (ℕ × ℕ)) :=
    fun ν _ t z => Multiset.mem_sum.mpr ⟨z, Finset.mem_univ _, Multiset.mem_singleton_self _⟩
  have hPl : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ) (M : Multiset (ℕ × ℕ)),
      (∑ z, ({t z} : Multiset (ℕ × ℕ))) = M → ZetaTheory.CornerMultisetBound.AdmissibleScale r₁ r₂ (n + r₂ + 1) M →
        AdmissibleStageParameters E m r₁ r₂ t (fun _ => Q) := by
    intro ν _ t M hs hF
    refine ⟨fun z => hF.1 _ ?_, fun _ => hFieldCond, fun _ => hRankCond⟩
    rw [← hs]
    exact hMemSingletonSum ν t z
  have hMultisetSum : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ) (M : Multiset (ℕ × ℕ)),
      (∑ z, ({t z} : Multiset (ℕ × ℕ))) = M → ZetaTheory.CornerMultisetBound.AdmissibleScale r₁ r₂ (n + r₂ + 1) M →
        (Fintype.card ν : ℝ) ≤ E.Z ^ κ := by
    intro ν _ t M hs hF
    have h1 : Fintype.card ν ≤ n + r₂ + 1 := by rw [← hSingletonSum ν t, hs]; exact hF.2
    calc (Fintype.card ν : ℝ) ≤ ((n + r₂ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ E.Z ^ κ := hN
  have hUpdateSum : ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (f : ν → ℕ × ℕ) (a : ν) (b : ℕ × ℕ),
      (∑ z, ({Function.update f a b z} : Multiset (ℕ × ℕ))) + {f a} = (∑ z, ({f z} : Multiset (ℕ × ℕ))) + {b} := by
    intro ν _ _ f a b
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun z => ({Function.update f a b z} : Multiset (ℕ × ℕ))) a,
      Fintype.sum_eq_add_sum_subtype_ne (fun z => ({f z} : Multiset (ℕ × ℕ))) a]
    have hr : (∑ z : {z // z ≠ a}, ({Function.update f a b z.1} : Multiset (ℕ × ℕ))) =
        ∑ z : {z // z ≠ a}, ({f z.1} : Multiset (ℕ × ℕ)) :=
      Finset.sum_congr rfl fun z _ => by rw [Function.update_of_ne z.2]
    simp only [Function.update_self]
    rw [hr]
    abel
  let Val : Multiset (ℕ × ℕ) → Set ℝ := fun M => {v | ∃ (ν : Type) (_ : Fintype ν) (_ : DecidableEq ν)
    (t : ν → ℕ × ℕ) (Y : ∀ _ : ν, SampleDomain → ResidueVector E.w.D Q), (∑ z, ({t z} : Multiset (ℕ × ℕ))) = M ∧ E.jointlyNondegenerate Y ∧
      v = E.gramPairing F F' t (fun _ => Q) Y}
  have hNe : ∀ M, (Val M).Nonempty := by
    intro M
    refine Multiset.induction_on M ?_ ?_
    · exact ⟨_, Empty, inferInstance, inferInstance, fun z => z.elim, fun z => z.elim, by simp,
        joint_nondegenerate_of_isEmpty E _ _, rfl⟩
    · intro a M ih
      obtain ⟨v, ν, _, _, t, Y, hs, hY, -⟩ := ih
      obtain ⟨Y', hY', -⟩ := exists_base_change_representation E (fun _ => Q) Y hY
      refine ⟨_, Option ν, inferInstance, inferInstance, fun z => Option.elim z a t, Y', ?_, hY', rfl⟩
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, hs, Multiset.singleton_add]
  obtain ⟨C, hC⟩ := hB E hWithinB m r₁ r₂ F F' hProdCompat
  have hValBddAbove : ∀ M, ZetaTheory.CornerMultisetBound.AdmissibleScale r₁ r₂ (n + r₂ + 1) M → BddAbove (Val M) := by
    intro M hF
    refine ⟨C, ?_⟩
    rintro v ⟨ν, _, _, t, Y, hs, hY, rfl⟩
    exact hC t (fun _ => Q) Y (hMultisetSum ν t M hs hF) (hPl ν t M hs hF) hY
  let φ : Multiset (ℕ × ℕ) → ℝ := fun M => sSup (Val M) - sSup (Val 0)
  have hcmp : ∀ A B : Multiset (ℕ × ℕ), ZetaTheory.CornerMultisetBound.AdmissibleScale r₁ r₂ (n + r₂ + 1) B → ∀ ε : ℝ,
      (∀ v ∈ Val A, ∃ w ∈ Val B, v ≤ w + ε) → φ A ≤ φ B + ε := by
    intro A B hRelation19 ε h
    have h' : sSup (Val A) ≤ sSup (Val B) + ε := csSup_le (hNe A) fun v hMemValA => by
      obtain ⟨w, hw, hvw⟩ := h v hMemValA
      linarith [le_csSup (hValBddAbove B hRelation19) hw]
    show sSup (Val A) - sSup (Val 0) ≤ sSup (Val B) - sSup (Val 0) + ε
    linarith
  have hConsStep : ∀ (t : ℕ × ℕ) (M : Multiset (ℕ × ℕ)), ZetaTheory.CornerMultisetBound.AdmissibleScale r₁ r₂ (n + r₂ + 1) (t ::ₘ M) →
      ZetaTheory.CornerMultisetBound.AdmissibleScale r₁ r₂ (n + r₂ + 1) M := fun t M hF =>
    ⟨fun s hs => hF.1 s (Multiset.mem_cons_of_mem hs), by have := hF.2; rw [Multiset.card_cons] at this; omega⟩
  have hPhiLeConsAdd : ∀ M t, ZetaTheory.CornerMultisetBound.AdmissibleScale r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + 3 * (E.Z ^ k)⁻¹ := by
    intro M t hF
    apply hcmp M (t ::ₘ M) hF
    rintro v ⟨ν, _, _, tt, Y, hs, hY, rfl⟩
    obtain ⟨Y', hY', hYSome⟩ := exists_base_change_representation E (fun _ => Q) Y hY
    have hs' : (∑ z, ({Option.elim z t tt} : Multiset (ℕ × ℕ))) = t ::ₘ M := by
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, hs, Multiset.singleton_add]
    refine ⟨_, ⟨Option ν, inferInstance, inferInstance, fun z => Option.elim z t tt, Y', hs', hY', rfl⟩, ?_⟩
    have hYRestrictionEq : (fun z => Y' (some z)) = Y := funext hYSome
    subst hYRestrictionEq
    have h : E.gramPairing F F' tt (fun _ => Q) (fun z => Y' (some z)) ≤
        E.gramPairing F F' (fun z => Option.elim z t tt) (fun _ => Q) Y' + (E.Z ^ k)⁻¹ :=
      hA E hWithinA m r₁ r₂ F F' (fun z => Option.elim z t tt) (fun _ => Q) Y'
        (hMultisetSum (Option ν) _ _ hs' hF) hProdCompat (hPl (Option ν) _ _ hs' hF) hY'
    linarith
  have hZeroCoordCons : ∀ M t, ZetaTheory.CornerMultisetBound.AdmissibleScale r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) →
      φ (t ::ₘ M) ≤ φ M + 3 * (E.Z ^ k)⁻¹ := by
    intro M t hF h0
    apply hcmp (t ::ₘ M) M (hConsStep t M hF)
    rintro v ⟨ν, _, _, tt, Y, hs, hY, rfl⟩
    obtain ⟨x, -, hx⟩ := Multiset.mem_sum.mp
      (show t ∈ ∑ z, ({tt z} : Multiset (ℕ × ℕ)) by rw [hs]; exact Multiset.mem_cons_self t M)
    rw [Multiset.mem_singleton] at hx
    have hs' : (∑ z : {z // z ≠ x}, ({tt z.1} : Multiset (ℕ × ℕ))) = M := by
      have h2 := Fintype.sum_eq_add_sum_subtype_ne (fun z => ({tt z} : Multiset (ℕ × ℕ))) x
      rw [hs, ← hx, ← Multiset.singleton_add] at h2
      exact (add_left_cancel h2).symm
    refine ⟨_, ⟨{z // z ≠ x}, inferInstance, inferInstance, fun z => tt z.1, fun z => Y z.1, hs',
      joint_nondegenerate_erase E (fun _ => Q) Y hY x, rfl⟩, ?_⟩
    have h : E.gramPairing F F' tt (fun _ => Q) Y ≤
        E.gramPairing F F' (fun z : {z // z ≠ x} => tt z.1) (fun _ => Q) (fun z => Y z.1) + (E.Z ^ k)⁻¹ :=
      hR E hWithinR m r₁ r₂ F F' tt (fun _ => Q) Y x (hMultisetSum ν tt _ hs hF) hProdCompat (hPl ν tt _ hs hF) hY
        (by rw [← hx]; exact h0)
    linarith
  have hUpsilonNeZero : E.Υ ≠ 0 := by
    unfold ZetaTheory.ZeroDensityData2.Υ
    exact pow_ne_zero _ (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by norm_num) E.primeBound))
  have hQUpsilonSqNeZero : Q * E.Υ ^ 2 ≠ 0 := mul_ne_zero (NeZero.ne Q) (pow_ne_zero _ hUpsilonNeZero)
  have hswap : ∀ M i j, ZetaTheory.CornerMultisetBound.AdmissibleScale r₁ r₂ (n + r₂ + 1) ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + 3 * (E.Z ^ k)⁻¹ := by
    intro M i j hF
    have ha := hF.1 _ (Multiset.mem_cons_self _ _)
    have hRelation19 : ZetaTheory.CornerMultisetBound.AdmissibleScale r₁ r₂ (n + r₂ + 1) ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) := by
      have hISuccLeFirstRank : i + 1 ≤ r₁ := ha.1
      have hJSuccLeSecondRank : j + 1 ≤ r₂ := ha.2
      refine ⟨fun s hs => ?_, by have := hF.2; simp only [Multiset.card_cons] at this ⊢; omega⟩
      rcases Multiset.mem_cons.mp hs with rfl | hs
      · exact ⟨hISuccLeFirstRank, by show j ≤ r₂; omega⟩
      rcases Multiset.mem_cons.mp hs with rfl | hs
      · exact ⟨by show i ≤ r₁; omega, hJSuccLeSecondRank⟩
      · exact hF.1 s (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hs))
    apply hcmp _ _ hRelation19
    rintro v ⟨ν, _, _, tt, Y, hs, hY, rfl⟩
    obtain ⟨x, -, hx⟩ := Multiset.mem_sum.mp
      (show (i + 1, j + 1) ∈ ∑ z, ({tt z} : Multiset (ℕ × ℕ)) by rw [hs]; exact Multiset.mem_cons_self _ _)
    rw [Multiset.mem_singleton] at hx
    have hSumExceptX : (∑ z : {z // z ≠ x}, ({tt z.1} : Multiset (ℕ × ℕ))) = (i, j) ::ₘ M := by
      have h2 := Fintype.sum_eq_add_sum_subtype_ne (fun z => ({tt z} : Multiset (ℕ × ℕ))) x
      rw [hs, ← hx, ← Multiset.singleton_add] at h2
      exact (add_left_cancel h2).symm
    obtain ⟨⟨y, hyx⟩, -, hy⟩ := Multiset.mem_sum.mp
      (show (i, j) ∈ ∑ z : {z // z ≠ x}, ({tt z.1} : Multiset (ℕ × ℕ)) by rw [hSumExceptX]; exact Multiset.mem_cons_self _ _)
    rw [Multiset.mem_singleton] at hy
    have hy' : tt y = (i, j) := hy.symm
    have hxy : x ≠ y := fun h => hyx h.symm
    obtain ⟨q₁, hq₁⟩ : ∃ q₁ : ν → ℕ, q₁ = Function.update (fun _ => Q) x (Q * E.Υ ^ 2) := ⟨_, rfl⟩
    have hUpdatedQAtX : q₁ x = Q * E.Υ ^ 2 := by rw [hq₁, Function.update_self]
    have hUpdatedQOffX : ∀ z, z ≠ x → q₁ z = Q := fun z hz => by rw [hq₁, Function.update_of_ne hz]
    haveI : ∀ z, NeZero (q₁ z) := fun z => ⟨by
      by_cases h : z = x
      · rw [h, hUpdatedQAtX]; exact hQUpsilonSqNeZero
      · rw [hUpdatedQOffX z h]; exact NeZero.ne Q⟩
    have hBaseConditions := hPl ν tt _ hs hF
    have hqOneRank : ∀ z, E.AdmissibleModulus m (r₁ + r₂) (q₁ z) := fun z => by
      by_cases h : z = x
      · rw [h, hUpdatedQAtX]; exact hFirstRank
      · rw [hUpdatedQOffX z h]; exact hFieldCond
    have hqOneScale : ∀ z, IsAdmissibleExtension E.w E.sc m (q₁ z) := fun z => by
      by_cases h : z = x
      · rw [h, hUpdatedQAtX]; exact hSizeHyp
      · rw [hUpdatedQOffX z h]; exact hRankCond
    have hUpdatedConditions : AdmissibleStageParameters E m r₁ r₂ tt q₁ := ⟨hBaseConditions.1, hqOneRank, hqOneScale⟩
    have hNuSpec := hMultisetSum ν tt _ hs hF
    obtain ⟨Y₁, hFirstYSpec, h1⟩ := hD E hWithinD m r₁ r₂ F F' tt (fun _ => Q) q₁ Y hNuSpec hProdCompat hBaseConditions hUpdatedConditions hY
    obtain ⟨t₂, ht₂⟩ : ∃ t₂ : ν → ℕ × ℕ, t₂ = Function.update (Function.update tt x (i + 1, j)) y (i, j + 1) :=
      ⟨_, rfl⟩
    have h2 := hS E hWithinS m r₁ r₂ F F' tt x y i j Q q₁ Y₁ hNuSpec hm1 hMoment hmn hCube hOneLe hCTwoLe hT hxy hx.symm hy'
      hBaseConditions.1 hQ hFieldCond hFirstRank hSecondRank hUpdatedQAtX hUpdatedQOffX hqOneScale hFirstYSpec
    rw [← ht₂] at h2
    have hSplitSumEq : (∑ z, ({t₂ z} : Multiset (ℕ × ℕ))) = (i + 1, j) ::ₘ (i, j + 1) ::ₘ M := by
      have e1 := hUpdateSum ν tt x (i + 1, j)
      have e2 := hUpdateSum ν (Function.update tt x (i + 1, j)) y (i, j + 1)
      rw [Function.update_of_ne hxy.symm, hy', ← ht₂] at e2
      rw [← hx, hs] at e1
      apply add_right_cancel (b := ({(i, j)} : Multiset (ℕ × ℕ)) + {(i + 1, j + 1)})
      calc (∑ z, ({t₂ z} : Multiset (ℕ × ℕ))) + ({(i, j)} + {(i + 1, j + 1)})
          = ((∑ z, ({t₂ z} : Multiset (ℕ × ℕ))) + {(i, j)}) + {(i + 1, j + 1)} := (add_assoc _ _ _).symm
        _ = (∑ z, ({Function.update tt x (i + 1, j) z} : Multiset (ℕ × ℕ))) + {(i, j + 1)} + {(i + 1, j + 1)} := by
          rw [e2]
        _ = ((∑ z, ({Function.update tt x (i + 1, j) z} : Multiset (ℕ × ℕ))) + {(i + 1, j + 1)}) + {(i, j + 1)} :=
          add_right_comm _ _ _
        _ = ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) + {(i + 1, j)} + {(i, j + 1)} := by rw [e1]
        _ = (i + 1, j) ::ₘ (i, j + 1) ::ₘ M + ({(i, j)} + {(i + 1, j + 1)}) := by
          simp only [← Multiset.singleton_add]
          abel
    have hSplitConditions : AdmissibleStageParameters E m r₁ r₂ t₂ (fun _ => Q) := hPl ν t₂ _ hSplitSumEq hRelation19
    have hqOne : AdmissibleStageParameters E m r₁ r₂ t₂ q₁ := ⟨hSplitConditions.1, hqOneRank, hqOneScale⟩
    obtain ⟨Y₂, hSecondYSpec, h3⟩ := hD E hWithinD m r₁ r₂ F F' t₂ q₁ (fun _ => Q) Y₁ hNuSpec hProdCompat hqOne hSplitConditions hFirstYSpec
    refine ⟨_, ⟨ν, inferInstance, inferInstance, t₂, Y₂, hSplitSumEq, hSecondYSpec, rfl⟩, ?_⟩
    linarith
  have hPhiZero : φ 0 = 0 := sub_self _
  have hPhiBound := ZetaTheory.CornerMultisetBound.replicate_corner_le r₁ r₂ n (3 * (E.Z ^ k)⁻¹) (by positivity) φ hPhiZero hPhiLeConsAdd hZeroCoordCons hswap
  have hConstMultisetSum : (∑ _z : ι, ({(r₁, r₂)} : Multiset (ℕ × ℕ))) = n • {(r₁, r₂)} := by
    rw [Finset.sum_const, Finset.card_univ, hcard]
  have hFn : ZetaTheory.CornerMultisetBound.AdmissibleScale r₁ r₂ (n + r₂ + 1) (n • {(r₁, r₂)}) := by
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [← hConstMultisetSum] at hs
      obtain ⟨_, -, hs⟩ := Multiset.mem_sum.mp hs
      rw [Multiset.mem_singleton] at hs
      subst hs
      exact ⟨le_rfl, le_rfl⟩
    · rw [Multiset.card_nsmul, Multiset.card_singleton]
      omega
  have hmem : E.gramPairing F F' (fun _ => (r₁, r₂)) (fun _ => Q) X ∈ Val (n • {(r₁, r₂)}) :=
    ⟨ι, inferInstance, inferInstance, _, X, hConstMultisetSum, hX, rfl⟩
  have hle := le_csSup (hValBddAbove _ hFn) hmem
  have hSupValZeroLeZero : sSup (Val 0) ≤ 0 := by
    refine csSup_le (hNe 0) ?_
    rintro v ⟨ν, _, _, t, Y, hs, -, rfl⟩
    have h0 : Fintype.card ν = 0 := by rw [← hSingletonSum ν t, hs, Multiset.card_zero]
    haveI : IsEmpty ν := Fintype.card_eq_zero_iff.mp h0
    rw [chain_gram_of_isEmpty]
  have hPhiReplicateEq : φ (n • {(r₁, r₂)}) = sSup (Val (n • {(r₁, r₂)})) - sSup (Val 0) := rfl
  linarith

end ZetaTheory.ZeroDensityData2.StageChainGram

end
