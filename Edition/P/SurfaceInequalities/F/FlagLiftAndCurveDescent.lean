/- Reading edition
Constructs compatible linear-form families from per-index data, finds a common nonconstant
list dominating given lists, and derives the lifting and curve-subfield descent statements
for successive-minima flags.
-/

import P.SurfaceInequalities.H.HeightVolumeStatementsAndReductions
import P.SurfaceInequalities.V.VolumeAndDivisorBasicLemmas

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {L Ω K W σ : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup W] [Module K W]
  [IsAlgClosed K] {o : MonomialOrd σ} {G : Finset W} {e : Basis σ K W} {M : σ → RationalDivisor K} {E E' : RationalDivisor K} {i : σ}

variable (L Ω o G e M E i) in
def HasLeadingTerm2 : Prop := ∃ H : Finset W, (∀ h ∈ H, (∀ j, varPrecedes o i j → e.repr h j = 0) ∧ ∀ V, Over L Ω V →
  h ∈ boundedSpan V (divisorValue E V) (G : Set W)) ∧ HasNonzero2 (H.image (e.repr · i)) ∧ MutuallyComparable L Ω (finsetDivisor K (H.image (e.repr · i))) (M i + E)

theorem HasLeadingTerm2.mul (h : HasLeadingTerm2 L Ω o G e M E i) {R : Finset K} (nR : HasNonzero2 R) (s : MutuallyComparable L Ω E' (E + finsetDivisor K R)) :
    HasLeadingTerm2 L Ω o G e M E' i := by
  obtain ⟨H, h1, h2, h3⟩ := h
  have e1 : (R • H).image (e.repr · i) = R * H.image (e.repr · i) := by
    ext a
    simp only [Finset.mem_image, Finset.mem_smul, Finset.mem_mul]
    constructor
    · rintro ⟨_, ⟨r, hr, h, hh, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨h, hh, rfl⟩, by simp⟩
    · rintro ⟨r, hr, _, ⟨h, hh, rfl⟩, rfl⟩
      exact ⟨_, ⟨r, hr, h, hh, rfl⟩, by simp⟩
  refine ⟨R • H, fun w hw => ?_, e1 ▸ nR.mul h2, fun V hV => ?_⟩
  · obtain ⟨r, hr, h, hh, rfl⟩ := Finset.mem_smul.mp hw
    refine ⟨fun j hj => by simp [(h1 h hh).1 j hj], fun V hV => smul_mem_boundedSpan r ?_ ((h1 h hh).2 V hV)⟩
    rw [s V hV, divisorValue_add, mul_comm]
    exact mul_le_mul' le_rfl (valuation_le_budget_valClosure nR V hr)
  · rw [e1, budget_valClosure_mul nR h2, h3 V hV, divisorValue_add, divisorValue_add, s V hV, divisorValue_add, mul_comm, mul_assoc]

theorem leading_term_of_restricted_span (hc : IsLeadingDivisorBasis L Ω o G e M) (i : σ) {G' : Finset W} {S : Finset K} (h : ∀ V γ w, w ∈ boundedSpan V γ (G' : Set W) ↔
    w ∈ Submodule.span K (e '' {j | ¬varPrecedes o i j}) ∧ w ∈ boundedSpan V (γ * divisorValue (finsetDivisor K S) V) (G : Set W)) :
    HasLeadingTerm2 L Ω o G e M (finsetDivisor K S) i := by
  have h1 : ∀ g ∈ G', (∀ j, varPrecedes o i j → e.repr g j = 0) ∧ ∀ V, g ∈ boundedSpan V (divisorValue (finsetDivisor K S) V) (G : Set W) := fun g hg =>
    ⟨fun j hj => by
      by_contra hn
      exact e.mem_span_image.mp ((h ⊤ 1 g).mp (mem_closure_one_of_mem hg)).1 (Finsupp.mem_support_iff.mpr hn) hj,
    fun V => by simpa using ((h V 1 g).mp (mem_closure_one_of_mem hg)).2⟩
  have ge : ∀ V, Over L Ω V → ∀ γ, (∀ g ∈ G', V.valuation (e.repr g i) ≤ γ) → divisorValue (M i + finsetDivisor K S) V ≤ γ := by
    intro V hV γ hγ
    obtain ⟨a, -, ha⟩ := exists_ne_zero_valuation_eq_budget (M i) V
    obtain ⟨u, -, hu⟩ := exists_ne_zero_valuation_eq_budget (finsetDivisor K S) V
    obtain ⟨z, hz, hm⟩ := ((hc i).2 V hV a).mpr ha.le
    have z0 : e.repr z i = 0 := by
      by_contra hn
      exact varPrecedes.irrefl2 o i (e.mem_span_image.mp hz (Finsupp.mem_support_iff.mpr hn))
    have := (h V 1 (u • (a • e i + z))).mpr ⟨Submodule.smul_mem _ _ (add_mem (Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i, varPrecedes.irrefl2 o i, rfl⟩)) (Submodule.span_mono (Set.image_mono fun j hj h' =>
        varPrecedes.irrefl2 o i (varPrecedes.trans h' hj)) hz)), smul_mem_boundedSpan u (by simp [hu]) hm⟩
    have := valuation_le_of_mem_closure (γ' := γ) (by rintro _ ⟨g, hg, rfl⟩; exact hγ g hg) (map_mem_of_mem (e.coord i) this)
    rw [divisorValue_add, ← ha, ← hu, mul_comm]
    simpa [z0] using this
  have n : HasNonzero2 (G'.image (e.repr · i)) := by
    by_contra hn
    refine (pos2 _ _).not_ge (ge ⊤ over_top 0 fun g hg => ?_)
    by_contra h0
    exact hn ⟨_, Finset.mem_image_of_mem _ hg, fun e0 => h0 (by simp [e0])⟩
  refine ⟨G', fun g hg => ⟨(h1 g hg).1, fun V _ => (h1 g hg).2 V⟩, n, fun V hV => le_antisymm ?_
    (ge V hV _ fun g hg => valuation_le_budget_valClosure n V (Finset.mem_image_of_mem _ hg))⟩
  obtain ⟨s, hs, hsSpec⟩ := exists_valuation_eq_budget_valClosure (K := K) n V
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨u, u0, hu⟩ := exists_ne_zero_valuation_eq_budget (finsetDivisor K S) V
  have := ((hc i).2 V hV (u⁻¹ * e.repr g i)).mp ⟨u⁻¹ • (g - e.repr g i • e i), Submodule.smul_mem _ _
    (e.mem_span_image.mpr fun j hj => ?_), ?_⟩
  · rw [← hsSpec, divisorValue_add, ← hu, mul_comm]
    rwa [map_mul, map_inv₀, inv_mul_le_iff₀ (hu ▸ pos2 _ V)] at this
  · have hj := Finsupp.mem_support_iff.mp hj
    have ne : j ≠ i := by rintro rfl; simp at hj
    refine (varPrecedes.total_layout_size_le o ne).resolve_right fun hb => hj ?_
    simp [(h1 g hg).1 j hb, ne]
  · rw [mul_smul, ← smul_add, add_sub_cancel]
    exact smul_mem_boundedSpan _ (by rw [map_inv₀, hu, inv_mul_cancel₀ (budget_ne_zero _ V)]) ((h1 g hg).2 V)

omit [IsAlgClosed K] in
theorem exists_compatible_of_forall (h : ∀ i, HasLeadingTerm2 L Ω o G e M E i) : ∃ H : σ → Finset (σ →₀ K), LeadingTermFamily L Ω o G e M E H := by
  choose H h1 h2 using h
  refine ⟨fun i => (H i).image e.repr, fun i => ⟨fun w hw => ?_, by rw [Finset.image_image]; exact h2 i⟩⟩
  obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hw
  refine ⟨(h1 i g hg).1, fun V hV => ?_⟩
  have : (e.repr g).sum (fun j a => algebraMap K K a • e j) = g := e.linearCombination_repr g
  rw [this]
  exact (h1 i g hg).2 V hV

theorem exists_common_nonconstant_list {J : Type} (q : J → List K) (h : ∀ j, AllNonconstant Ω (q j)) (s : Finset J) : ∃ l : List K, AllNonconstant Ω l ∧
    ∀ j ∈ s, ∃ Q : Finset K, HasNonzero2 Q ∧ MutuallyComparable L Ω (listPoleDivisor K l) (listPoleDivisor K (q j) + finsetDivisor K Q) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp [AllNonconstant], by simp⟩
  | insert k s _ ih =>
    obtain ⟨l, h1, h2⟩ := ih
    refine ⟨q k ++ l, fun u hu => (List.mem_append.mp hu).elim (h k u) (h1 u), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · obtain ⟨Q, n, s⟩ := exists_valClosure_comparable_list (L := L) (Ω := Ω) (K := K) l
      exact ⟨Q, n, fun V hV => by rw [listPoleDivisor_append, divisorValue_add, divisorValue_add, s V hV]⟩
    · obtain ⟨Q, n, s⟩ := exists_valClosure_comparable_list (L := L) (Ω := Ω) (K := K) (q k)
      obtain ⟨Q', n', s'⟩ := h2 j hj
      exact ⟨Q * Q', n.mul n', fun V hV => by
        rw [listPoleDivisor_append, divisorValue_add, divisorValue_add, s V hV, s' V hV, divisorValue_add, budget_valClosure_mul n n', mul_left_comm]⟩

end

theorem leading_divisor_uniqueness : liftStep5 := by
  intro hLiftAux hReduce hSplit hSub L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc o' M' hc' X
  have := hx.closed
  have := Module.Finite.of_basis e
  have hF := hLiftAux L Ω K t x ht hx B hB
  have one : ∀ (o : MonomialOrd σ) M, IsLeadingDivisorBasis L Ω o G e M → ∀ i, ∃ q : List K, AllNonconstant Ω q ∧ ∀ (l : List K) (Q : Finset K), HasNonzero2 Q →
      MutuallyComparable L Ω (listPoleDivisor K l) (listPoleDivisor K q + finsetDivisor K Q) → HasLeadingTerm2 L Ω o G e M (X + listPoleDivisor K (x :: l)) i ∧
        0 < B (eval2 K t) (M i + (X + listPoleDivisor K (x :: l))) := fun o M hc i => by
    obtain ⟨G', S, -, h⟩ := hSub L Ω K t x ht hx W G (.span K (e '' {j | ¬varPrecedes o i j}))
    obtain ⟨P, T, hPSpec, hTSpec, s⟩ := hSplit L Ω K t x ht hx (X - finsetDivisor K S)
    obtain ⟨q, R, h1, nR, s'⟩ := hReduce L Ω K t x ht hx K x rfl T hTSpec
    refine ⟨q, h1, fun l Q hQSpec s'' => ?_⟩
    have a : HasLeadingTerm2 L Ω o G e M (X + listPoleDivisor K l) i := (leading_term_of_restricted_span hc i h).mul ((hPSpec.mul nR).mul hQSpec) fun V hV => by
      have := s V hV
      rw [budget_sub, budget_sub, div_eq_div_iff (budget_ne_zero _ V) (budget_ne_zero _ V)] at this
      rw [divisorValue_add, s'' V hV, divisorValue_add, s' V hV, divisorValue_add, divisorValue_add, budget_valClosure_mul (hPSpec.mul nR) hQSpec, budget_valClosure_mul hPSpec nR, ← mul_assoc,
        ← mul_assoc, this]
      ac_rfl
    have e1 : X + listPoleDivisor K (x :: l) = X + listPoleDivisor K l + finsetDivisor K ({1, x} : Finset K) := by rw [listPoleDivisor_cons]; abel
    refine ⟨a.mul (hasNonzero_pair_one x) fun V _ => by rw [e1], ?_⟩
    obtain ⟨H, -, n, s⟩ := a
    have := hF.2.2.2.2 _ (s.toMvPolynomial3.symm.of_equivalent (effective_valClosure n))
    rw [e1, ← add_assoc, map_add, hF.2.2.1]
    linarith
  choose q hqProp6 hqSpec13 using one o M hc
  choose q' hProduct7 hTwoDiv using one o' M' hc'
  obtain ⟨l, h1, h2⟩ := exists_common_nonconstant_list (L := L) (Sum.elim q q') (by rintro (j | j); exacts [hqProp6 j, hProduct7 j]) Finset.univ
  have a := fun i => (h2 (.inl i) (Finset.mem_univ _)).elim fun Q h => hqSpec13 i l Q h.1 h.2
  have a' := fun i => (h2 (.inr i) (Finset.mem_univ _)).elim fun Q h => hTwoDiv i l Q h.1 h.2
  obtain ⟨H, hH⟩ := exists_compatible_of_forall fun i => (a i).1
  obtain ⟨H', hHPrime4⟩ := exists_compatible_of_forall fun i => (a' i).1
  exact ⟨x :: l, H, H', fun u hu => (List.mem_cons.mp hu).elim
    (fun h => nonconstant_singleton_of_map_eq (F := K) hx rfl u (by simp [h])) (h1 u), hH, hHPrime4, fun i => ⟨(a i).2, (a' i).2⟩⟩

theorem curve_descent_of_lift : CurveDescentReduction := by
  intro ⟨hC, _⟩ hStep hLift L Ω K _ _ _ _ _ t x ht hx B hB W σ _ _ _ o G e M hc o' M' hc' X
  have := hx.closed
  obtain ⟨l, H, H', hHSpec, hH, hHPrime4, hd⟩ := hLift L Ω K t x ht hx B hB W σ o G e M hc o' M' hc' X
  obtain ⟨F₀, hF, hxF, hS⟩ := hStep L Ω K t x ht hx (l.toFinset ∪ Finset.univ.biUnion fun i =>
    (H i ∪ H' i).biUnion fun h => Finset.univ.image h)
  obtain ⟨F, _, _, _, _, _, d, d0, hd'⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : Algebra F K)
      (_ : IsScalarTower Ω F K) (_ : IsCurveFunctionField Ω F) (d : K → F), d 0 = 0 ∧ ∀ a ∈ F₀, algebraMap F K (d a) = a :=
    ⟨F₀, _, _, _, inferInstance, hF, fun a => if h : a ∈ F₀ then ⟨a, h⟩ else 0, by simp; rfl, fun a h => by simp [h]⟩
  have hl : ∀ u ∈ l, u ∈ F₀ := fun u hu => hS u (by simp [hu])
  have sp : ∀ V, divisorValue (X + listPoleDivisor K (l.map d)) V = divisorValue (X + listPoleDivisor K l) V := fun V => by
    rw [divisorValue_add, divisorValue_add]
    congr 1
    clear hS hd hH hHPrime4 hHSpec
    induction l with
    | nil => rfl
    | cons u l ih =>
      rw [List.map_cons, listPoleDivisor_cons, listPoleDivisor_cons, divisorValue_add, divisorValue_add, budget_pair_eq_max, budget_pair_eq_max, hd' u (hl u (by simp)),
        ih fun v hWitness => hl v (by simp [hWitness])]
      rfl
  have key : ∀ (o : MonomialOrd σ) M (H : σ → Finset (σ →₀ K)), LeadingTermFamily L Ω o G e M (X + listPoleDivisor K l) H →
      (∀ i, ∀ h ∈ H i, ∀ j, h j ∈ F₀) → (∀ i, 0 < B (eval2 K t) (M i + (X + listPoleDivisor K l))) →
      ∃ H₁ : σ → Finset (σ →₀ F), LeadingTermFamily L Ω o G e M (X + listPoleDivisor K (l.map d)) H₁ ∧
        ∀ i, 0 < (divisorOfFinset Ω ((H₁ i).image (· i))).indexWeight := fun o M H hH hm hd => by
    have n : ∀ i, HasNonzero2 (((H i).image (Finsupp.mapRange d d0)).image (· i)) := fun i => by
      obtain ⟨_, hs, h0⟩ := (hH i).2.1
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hs
      refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hh), fun e0 => h0 ?_⟩
      rw [← hd' _ (hm i h hh i), show d (h i) = 0 from e0, map_zero]
    have s : ∀ i, MutuallyComparable L Ω (finsetDivisor K (((H i).image (Finsupp.mapRange d d0)).image (· i))) (M i + (X + listPoleDivisor K l)) :=
      fun i V hV => by
        rw [← (hH i).2.2 V hV, budget_valClosure_eq_sup (n i), budget_valClosure_eq_sup (hH i).2.1, Finset.sup_image, Finset.sup_image, Finset.sup_image]
        exact Finset.sup_congr rfl fun h hh => congrArg V.valuation (hd' _ (hm i h hh i))
    refine ⟨fun i => (H i).image (Finsupp.mapRange d d0), fun i => ⟨fun w hw => ?_, n i, fun V hV => by
      rw [s i V hV, divisorValue_add, divisorValue_add (M i), sp]⟩, fun i => ?_⟩
    · obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hw
      refine ⟨fun j hj => by simp [((hH i).1 h hh).1 j hj, d0], fun V hV => ?_⟩
      rw [Finsupp.sum_mapRange_index (by simp), sp, Finsupp.sum_congr (g2 := fun j a => algebraMap K K a • e j)
        fun j _ => by rw [hd' _ (hm i h hh j)]; rfl]
      exact ((hH i).1 h hh).2 V hV
    · have f := (hB.saturated_of_lift_base F (d x) (hd' x hxF) _ _ (n i).coe_ne_zero2).fibre
      have p := mul_pos (one_pos.trans_le (one_le_finrank_adjoin hC hx (hd' x hxF))) (hd i)
      rw [← (s i).toMvPolynomial3.right hB, finsetDivisor, f] at p
      exact_mod_cast p
  obtain ⟨H₁, a1, a2⟩ := key o M H hH (fun i h hh j => hS _ (by simp; exact .inr ⟨i, h, .inl hh, j, rfl⟩))
    fun i => (hd i).1
  obtain ⟨H₂, hScaledLe, hTagCap⟩ := key o' M' H' hHPrime4 (fun i h hh j => hS _ (by simp; exact .inr ⟨i, h, .inr hh, j, rfl⟩))
    fun i => (hd i).2
  refine ⟨F, _, _, _, inferInstance, inferInstance, d x, l.map d, H₁, H₂, hd' x hxF, fun u hu c e0 => ?_, a1, hScaledLe, fun i => ⟨a2 i, hTagCap i⟩⟩
  obtain ⟨v, hWitness, rfl⟩ := List.mem_map.mp hu
  exact hHSpec v hWitness c (by rw [← hd' v (hl v hWitness), e0, ← IsScalarTower.algebraMap_apply])

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
