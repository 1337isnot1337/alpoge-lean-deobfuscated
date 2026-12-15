/- Reading edition
Combines auxiliary arithmetic, independent section, transcendence, Cramer quotient and
related estimates to establish a span bound for a lifted growth function.
-/

module
public import P.Vojta.B.BoundedSolutionsOverGeneratedFields

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.Size2
open MvPolynomial SpanBounds

theorem grid_extension_of_vanishing : SpanOfLiftAndSizeBounds := by
  intro G G' hGG' hMAux hResult hSize hCAux hSA hQuot E g γ ι _ _ c z x hc hz hx hSpan
  classical
  have hG := hGG'.1
  obtain ⟨Y₂, J, hYSubsetRange, hJSub, hJSpec7, hJAux, hJLast⟩ := exists_independent_parameter_sets E.y c
  have hYFinite : Y₂.Finite := (Set.finite_range E.y).subset hYSubsetRange
  have hJFinite : J.Finite := ((Set.finite_range c).union hYFinite).subset hJSub
  let : Fintype Y₂ := hYFinite.fintype
  let : Fintype J := hJFinite.fintype
  let E' : IndependentParameterField := { K := E.K, τ := J, y := Subtype.val, indep := hJAux }
  have hsq := add_two_sq_le_growth3 hG g
  have hGrowth := self_le_growth hG g
  have h2g : 2 * g + 1 ≤ G g := by nlinarith
  have hGrowthG := self_le_growth hG (G g)
  have hYCardLe : Fintype.card Y₂ ≤ g := by
    refine le_trans ?_ hc.1
    calc Fintype.card Y₂ = Y₂.toFinset.card := (Set.toFinset_card _).symm
      _ ≤ (Finset.univ.image E.y).card := Finset.card_le_card fun a ha => by
          obtain ⟨i, rfl⟩ := hYSubsetRange (Set.mem_toFinset.mp ha)
          simp
      _ ≤ _ := Finset.card_image_le
  have hCardJ : Fintype.card J ≤ 2 * g := by
    have hImageCard : (Finset.univ.image c).card ≤ g := Finset.card_image_le.trans hc.2.1
    calc Fintype.card J = J.toFinset.card := (Set.toFinset_card _).symm
      _ ≤ (Finset.univ.image c ∪ Y₂.toFinset).card := Finset.card_le_card fun a ha => by
          rcases hJSub (Set.mem_toFinset.mp ha) with ⟨i, rfl⟩ | h <;> simp [*]
      _ ≤ _ := (Finset.card_union_le _ _).trans (by rw [Set.toFinset_card]; omega)
  have hyi : ∀ i, AlgOfSize2 (G g) E.y (E.y i) := (hMAux E g x x hx hx).2.2.2.2.1
  have hJAlgSize : ∀ a : J, AlgOfSize2 (G g) E.y (a : E.K) := fun a => by
    rcases hJSub a.2 with ⟨i, hi⟩ | h
    · rw [← hi]
      exact alg_of_size_mono2 hGrowth (hc.2.2 i)
    · obtain ⟨i, hi⟩ := hYSubsetRange h
      rw [← hi]
      exact hyi i
  have hLiftAlg : ∀ v, AlgOfSize2 (G g) E.y v → AlgOfSize2 (G (G g)) E'.y v := fun v hWitness =>
    hSize E (G g) (Option J) (fun o => o.elim v Subtype.val)
      ⟨hc.1.trans hGrowth, by rw [Fintype.card_option]; omega, fun o => by
        cases o
        exacts [hWitness, hJAlgSize _]⟩
      (not_independent_option_of_algebraic (by
        rw [Subtype.range_coe]
        exact hJLast v (is_algebraic_adjoin_of_alg_of_size9 E.indep hWitness)))
  have hLiftAlgG : ∀ v, AlgOfSize2 g E.y v → AlgOfSize2 (G (G g)) E'.y v := fun v hWitness =>
    hLiftAlg v (alg_of_size_mono2 hGrowth hWitness)
  set w : Y₂ ⊕ γ → E.K := Sum.elim Subtype.val c with hw
  have hwMem : ∀ l, w l ∈ gen w := fun l => IntermediateField.subset_adjoin ℚ _ ⟨l, rfl⟩
  have hGenLe : gen c ≤ gen w := IntermediateField.adjoin.mono ℚ _ _ (by
    rintro _ ⟨i, rfl⟩
    exact ⟨Sum.inr i, rfl⟩)
  have hYMem : ∀ i, E'.y i ∈ gen w := fun i => by
    rcases hJSub i.2 with ⟨j, hj⟩ | h
    · change (i : E.K) ∈ gen w
      rw [← hj]
      exact hwMem (Sum.inr j)
    · exact hwMem (Sum.inl ⟨_, h⟩)
  obtain ⟨B, hBSub, hBSpan, hBIndep⟩ := exists_linearIndependent (gen w) (Set.range z)
  have hBFinite : B.Finite := (Set.finite_range z).subset hBSub
  let : Fintype B := hBFinite.fintype
  have hCardB : Fintype.card B ≤ g := by
    refine le_trans ?_ hz.2.1
    calc Fintype.card B = B.toFinset.card := (Set.toFinset_card _).symm
      _ ≤ (Finset.univ.image z).card := Finset.card_le_card fun a ha => by
          obtain ⟨i, rfl⟩ := hBSub (Set.mem_toFinset.mp ha)
          simp
      _ ≤ _ := Finset.card_image_le
  have hBAlgSize : ∀ b : B, AlgOfSize2 g E.y (b : E.K) := fun b => by
    obtain ⟨j, hj⟩ := hBSub b.2
    rw [← hj]
    exact hz.2.2 j
  let v : Option ι → E.K := fun k => k.elim x z
  have hvAlg : ∀ k, AlgOfSize2 g E.y (v k) := fun k => by
    cases k
    exacts [hx, hz.2.2 _]
  have hvSpan : ∀ k, v k ∈ Submodule.span (gen w) (Set.range (Subtype.val : B → E.K)) := by
    intro k
    rw [Subtype.range_coe, hBSpan]
    cases k
    · exact mem_span_of_intermediate_field_le hGenLe hSpan
    · exact Submodule.subset_span ⟨_, rfl⟩
  choose β hβ hSliceSumEq using fun k => hSA E' (G (G g)) (gen w) B Subtype.val (v k) hYMem
    ⟨by change Fintype.card J ≤ _; omega, by omega, fun b => hLiftAlgG _ (hBAlgSize b)⟩
    (hLiftAlgG _ (hvAlg k)) (hvSpan k)
  have hGrowthGG := self_le_growth hG (G (G g))
  have hwAlg : ∀ l, AlgOfSize2 (G (G (G g))) E'.y (w l) := fun l => by
    cases l with
    | inl a =>
      obtain ⟨i, hi⟩ := hYSubsetRange a.2
      have ha : AlgOfSize2 (G g) E.y (a : E.K) := hi ▸ hyi i
      exact alg_of_size_mono2 hGrowthGG (hLiftAlg _ ha)
    | inr i => exact alg_of_size_mono2 hGrowthGG (hLiftAlgG _ (hc.2.2 i))
  choose P Q hP hQ hNeZero73 hPQ using fun k b => hQuot E' (G (G (G g))) (Y₂ ⊕ γ) w (β k b)
    ⟨by change Fintype.card J ≤ _; omega, by rw [Fintype.card_sum]; have := hc.2.1; omega,
      hwAlg⟩
    (hβ k b).2 (hβ k b).1
  set e := G (G (G (G g)))
  have he : g ≤ e := hGrowth.trans (hGrowthG.trans (hGrowthGG.trans (self_le_growth hG _)))
  let R : Option ι → B → MvPolynomial (Y₂ ⊕ γ) ℤ := fun k b =>
    P k b * ∏ k' ∈ Finset.univ.erase k, Q k' b
  have hR : ∀ k b, Bounded2 (G e) (R k b) := fun k b => by
    refine bounded_mono91 ?_ (bounded_mul46 (hP k b) (bounded_finset_prod _ _ fun k' _ => hQ k' b))
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_option,
      Nat.add_sub_cancel]
    have := add_two_sq_le_growth3 hG e
    have := hz.2.1
    nlinarith
  have hD : ∀ k b, aeval w (∏ k', Q k' b) * β k b = aeval w (R k b) := fun k b => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), map_mul, mul_right_comm, hPQ,
      ← map_mul]
  have hD0 : ∀ b, aeval w (∏ k', Q k' b) ≠ 0 := fun b => by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => hNeZero73 k b
  have hSumExpand : ∀ a : ι → E.K, ∑ j, a j * z j = ∑ b : B, (∑ j, a j * β (some j) b) * b := by
    intro a
    calc ∑ j, a j * z j = ∑ j, a j * ∑ b : B, β (some j) b * b :=
          Finset.sum_congr rfl fun j _ => congrArg (a j * ·) (hSliceSumEq (some j))
      _ = _ := by
          simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
  have hrel : ∀ a : ι → E.K, (∀ j, a j ∈ gen w) →
      (x = ∑ j, a j * z j ↔ ∀ b, β none b = ∑ j, a j * β (some j) b) := by
    intro a ha
    have hx' : x = ∑ b : B, β none b * b := hSliceSumEq none
    rw [hSumExpand]
    constructor
    · intro h b
      have hmem : ∀ b, β none b - ∑ j, a j * β (some j) b ∈ gen w := fun b =>
        sub_mem (hβ none b).1 (sum_mem fun j _ => mul_mem (ha j) (hβ (some j) b).1)
      have h0 := Fintype.linearIndependent_iff.mp hBIndep (fun b => ⟨_, hmem b⟩) (by
        simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, sub_mul,
          Finset.sum_sub_distrib]
        rw [← hx', ← h, sub_self]) b
      simpa [sub_eq_zero] using congrArg Subtype.val h0
    · intro h
      rw [hx']
      exact Finset.sum_congr rfl fun b _ => by rw [h b]
  have hRepIff : ∀ a : ι → E.K, (∀ j, a j ∈ gen w) →
      (x = ∑ j, a j * z j ↔ ∀ b, aeval w (R none b) = ∑ j, a j * aeval w (R (some j) b)) := by
    intro a ha
    rw [hrel a ha]
    refine forall_congr' fun b => ?_
    simp_rw [← hD, mul_left_comm _ (aeval w (∏ k', Q k' b)), ← Finset.mul_sum]
    exact (mul_right_inj' (hD0 b)).symm
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (gen c)).mp hSpan
  have hxa : x = ∑ j, (a j : E.K) * z j := by
    rw [← ha]
    simp [Algebra.smul_def]
  have hGrowthE := he.trans (self_le_growth hG e)
  obtain ⟨a', haSpec, hChoiceSpec⟩ := exists_bounded_generated_solution hG hResult hCAux E c hc.2.2 hGrowthE
    (hz.2.1.trans hGrowthE) (Subtype.val : Y₂ → E.K) hJSpec7 R hR (fun j => a j) (fun j => (a j).2)
    ((hRepIff _ fun j => hGenLe (a j).2).mp hxa)
  refine ⟨a', fun j => ⟨(haSpec j).1, alg_of_size_mono2 ?_ (haSpec j).2⟩,
    (hRepIff a' fun j => hGenLe (haSpec j).1).mpr hChoiceSpec⟩
  exact (growth_iterate_mono_in_count hG (by norm_num : 7 ≤ 99) g).trans (hGG'.2 g)

end ArithmeticCore.V.Vojta.Size2
