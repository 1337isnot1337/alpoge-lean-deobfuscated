/- Reading edition
Defines certificates combining equivalence, a sequential bound, and uniform spread gain,
and proves they transfer along equivalence, combine under tensor products, and hold for
diagonal products and single-vertex supported tensors.
-/

module

public import P.Auxiliary.S.SequentialBoundsAndIntegralLiftsPart2
public import P.Auxiliary.S.StabilizedCostValuationPropertiesPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SequentialCertificate
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

section FiniteFamilies2
variable {Z X' Y' : V → Type} [∀ v, Fintype (Z v)] [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}

theorem symm3 (h : Equivalent S T) : Equivalent T S :=
  ⟨h.2, h.1⟩

theorem equivalent_trans {U : (∀ v, Z v) → ℚ} (h : Equivalent S T) (h' : Equivalent T U) : Equivalent S U :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem tensor3 {S' : (∀ v, X' v) → ℚ} {T' : (∀ v, Y' v) → ℚ} (h : Equivalent S T)
    (h' : Equivalent S' T') :
    Equivalent (tensor2 S S') (tensor2 T T') :=
  ⟨h.1.tensor2 h'.1, h.2.tensor2 h'.2⟩

theorem ne_zero_of_equivalent (h : Equivalent S T) (hT : T ≠ 0) : S ≠ 0 :=
  h.2.upper_companion.ne_zero_of_ne_zero hT

theorem flat_bound_of_reindex (e : ∀ v, X v ≃ Y v) (h : ∀ x, S x = T fun v => e v (x v)) {G : Flat}
    {y : V → EuclideanPlane} {c : ℝ}
    (hT : HasSpreadGain G T y c) : HasSpreadGain G S y c :=
  (HasSpreadGain.extend2 (fun v => (e v).symm) (fun v => (e v).symm.injective) (by simp [h])
    fun x _ v => (e v).symm.surjective _).2 hT

end FiniteFamilies2

def outputLogSize (Wo : V → Type) [∀ v, Fintype (Wo v)] : ℝ := ∑ v, Real.log (Fintype.card (Wo v))

def HasSequentialCertificate (T : (∀ v, X v) → ℚ) (y : V → EuclideanPlane) (ord : V → ℕ) (h j : ℝ) (𝒢 : Set Flat) : Prop :=
  ∃ (Wi2 Wo : V → Type) (_ : ∀ v, Fintype (Wi2 v)) (_ : ∀ v, Fintype (Wo v))
    (O : (∀ v, Wi2 v × Wo v) → ℚ),
    Equivalent O T ∧ HasSequentialBound O ord h ∧ ∀ G ∈ 𝒢, HasSpreadGain G O y (outputLogSize Wo - j)

variable {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {y : V → EuclideanPlane} {ord : V → ℕ} {h h' j j' : ℝ}
  {𝒢 : Set Flat}

theorem HasSequentialCertificate.congr (hS : HasSequentialCertificate S y ord h j 𝒢) (e : Equivalent S T) : HasSequentialCertificate T y ord h j 𝒢 := by
  obtain ⟨Wi2, Wo, _, _, O, hO, ht⟩ := hS
  exact ⟨Wi2, Wo, _, _, O, equivalent_trans hO e, ht⟩

omit [DecidableEq V] in
private theorem output_log_size_prod {Wo OtherOutput : V → Type} [∀ v, Fintype (Wo v)] [∀ v, Fintype (OtherOutput v)]
    (w : ∀ v, Wo v) (w' : ∀ v, OtherOutput v) :
    outputLogSize (fun v => Wo v × OtherOutput v) = outputLogSize Wo + outputLogSize OtherOutput := by
  simp only [outputLogSize, Fintype.card_prod, Nat.cast_mul, ← sum_add_distrib]
  exact sum_congr rfl fun v _ =>
    Real.log_mul (Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w v⟩).ne')
    (Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨w' v⟩).ne')

theorem HasSequentialCertificate.tensor2 (hS : HasSequentialCertificate S y ord h j 𝒢) (hT : HasSequentialCertificate T y ord h' j' 𝒢) (hS0 : S ≠ 0)
    (hTNe2 : T ≠ 0) :
    HasSequentialCertificate (tensor2 S T) y ord (h + h') (j + j') 𝒢 := by
  obtain ⟨Wi2, Wo, _, _, O, hO, hc, ht⟩ := hS
  obtain ⟨hT0Mem, OtherOutput, _, _, O', hPartition, hc', ht'⟩ := hT
  have h0 := ne_zero_of_equivalent hO hS0
  have hAuxRelation := ne_zero_of_equivalent hPartition hTNe2
  obtain ⟨x, -⟩ := Function.ne_iff.1 h0
  obtain ⟨x', -⟩ := Function.ne_iff.1 hAuxRelation
  let e v := Equiv.prodProdProdComm (Wi2 v) (hT0Mem v) (Wo v) (OtherOutput v)
  refine ⟨fun v => Wi2 v × hT0Mem v, fun v => Wo v × OtherOutput v, inferInstance, inferInstance, pairedTensor O O',
    equivalent_trans (Equivalent.of_equiv3 e fun _ => rfl) (tensor3 hO hPartition),
    hc.pairedTensor hc', fun G hG => ?_⟩
  convert flat_bound_of_reindex (S := pairedTensor O O') e (fun _ => rfl) ((ht G hG).tensor2 h0 hAuxRelation (ht' G hG)) using 1
  rw [output_log_size_prod (fun v => (x v).2) fun v => (x' v).2]
  ring

def propSplitEquiv (p : Prop) [Decidable p] (M : Type) : (¬p → M) × (p → M) ≃ M where
  toFun x := if h : p then x.2 h else x.1 h
  invFun a := (fun _ => a, fun _ => a)
  left_inv x := by
    by_cases h : p
    · exact Prod.ext (funext fun h' => absurd h h') (funext fun _ => dite_eq_left h)
    · exact Prod.ext (funext fun _ => dite_eq_right h) (funext fun h' => absurd h' h)
  right_inv a := by simp

theorem prop_split_equiv_of_not {p : Prop} [Decidable p] {M : Type} (h : ¬p) (x : (¬p → M) × (p → M)) :
    propSplitEquiv p M x = x.1 h :=
  dif_neg h

instance fintypePropArrow (p : Prop) (M : Type) [Fintype M] : Fintype (p → M) := Fintype.ofFinite _

theorem subsingleton_prop_arrow_of_false {p : Prop} (h : ¬p) (M : Type) : Subsingleton (p → M) :=
  ⟨fun _ _ => funext fun hp => (h hp).elim⟩

theorem card_prop_arrow_of_false {p : Prop} (h : ¬p) (M : Type) [Fintype M] : Fintype.card (p → M) = 1 :=
  Fintype.card_eq_one_iff.2 ⟨h.elim, fun _ => funext fun hp => (h hp).elim⟩

omit [DecidableEq V] in
theorem output_log_size_eq_sum_filter (out : V → Prop) [DecidablePred out] :
    outputLogSize (fun v => out v → X v) = ∑ v with out v, Real.log (Fintype.card (X v)) := by
  rw [outputLogSize, sum_filter]
  refine sum_congr rfl fun v _ => ?_
  split_ifs with hWitness
  · haveI := uniqueProp hWitness
    rw [Fintype.card_congr (Equiv.piUnique fun _ => X v)]
  · rw [card_prop_arrow_of_false hWitness, Nat.cast_one, Real.log_one]

section unit
variable {M : Type} [Fintype M] [DecidableEq M]

private theorem sequential_bound_diagonal_indicator {U : Finset V} {s : V} (hs : s ∈ U)
    (hOrdInjective2 : ∀ v ∈ U, v ≠ s → ord s < ord v) :
    HasSequentialBound (fun x : ∀ v, (¬(v = s ∨ v ∉ U) → M) × ((v = s ∨ v ∉ U) → M) =>
      diagonalIndicator U fun v => propSplitEquiv _ M (x v))
      ord 0 := by
  refine ⟨fun v x =>
    if v = s ∨ v ∉ U then 1 else if propSplitEquiv _ M (x v) = propSplitEquiv _ M (x s) then 1 else 0,
    fun v x => by dsimp only; split_ifs <;> norm_num, fun v x x' h1 h2 => ?_, fun v x => ?_,
    fun x => ?_⟩
  · by_cases hWitness : v = s ∨ v ∉ U
    · simp [hWitness]
    · simp only [if_neg hWitness, prop_split_equiv_of_not hWitness, h1, h2 s (hOrdInjective2 v (by tauto) (by tauto))]
  · by_cases hWitness : v = s ∨ v ∉ U
    · simp only [hWitness, if_true, sum_const, nsmul_eq_mul, mul_one, card_univ]
      exact Nat.cast_le_one.2
        (Fintype.card_le_one_iff_subsingleton.2 ⟨fun _ _ => funext fun h => absurd trivial h⟩)
    · simp only [hWitness, if_false, Function.update_self,
        Function.update_of_ne (Ne.symm (not_or.1 hWitness).1), prop_split_equiv_of_not hWitness, sum_boole,
        Nat.cast_le_one]
      exact card_le_one.2 fun a ha b hb =>
        funext fun _ => (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm
  · dsimp only
    rw [Real.exp_zero, one_mul]
    unfold diagonalIndicator
    split_ifs with imported_bound_spec
    · rw [Rat.cast_one, abs_one]
      exact (prod_eq_one fun v _ => by
        split_ifs with hWitness h2 <;> first | rfl | exact absurd (imported_bound_spec v (by tauto) s hs) h2).ge
    · rw [Rat.cast_zero, abs_zero]
      exact prod_nonneg fun v _ => by split_ifs <;> norm_num

theorem certificate_diagonal_indicator [Nonempty V] [Nonempty M] (hOrdInjective2 : Function.Injective ord) (U : Finset V) :
    HasSequentialCertificate (diagonalIndicator (A := M) U) y ord 0 0 𝒢 := by
  wlog hU : U.Nonempty generalizing U
  · convert this {Classical.arbitrary V} (by simp) using 1
    ext
    simp [not_nonempty_iff_eq_empty.1 hU, diagonalIndicator]
  obtain ⟨s, hs, hMinOrd⟩ := U.exists_min_image ord hU
  have hc : #({v | v = s ∨ v ∉ U} : Finset V) = 1 + #Uᶜ := by
    rw [show ({v | v = s ∨ v ∉ U} : Finset V) = insert s Uᶜ by ext; simp,
      card_insert_of_notMem (by simpa using hs), add_comm]
  refine ⟨fun v => ¬(v = s ∨ v ∉ U) → M, fun v => (v = s ∨ v ∉ U) → M, inferInstance,
    inferInstance, fun x => diagonalIndicator U fun v => propSplitEquiv _ M (x v),
    Equivalent.of_equiv3 (fun v => propSplitEquiv _ M) fun _ => rfl,
    sequential_bound_diagonal_indicator hs fun v hWitness hvs => (hMinOrd v hWitness).lt_of_ne fun h => hvs (hOrdInjective2 h).symm, fun G _ => ?_⟩
  convert flat_bound_of_reindex (fun v => propSplitEquiv (v = s ∨ v ∉ U) M) (fun _ => rfl)
    (diagonal_indicator_growth_bound G hU y) using 1
  rw [output_log_size_eq_sum_filter (X := fun _ => M), sub_zero, sum_const, nsmul_eq_mul, hc, Nat.cast_add,
    Nat.cast_one]

end unit

private theorem certificate_big_tensor [Nonempty V] (hOrdInjective2 : Function.Injective ord) {m : ℕ}
    {X : Fin m → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} (h0 : ∀ i, T i ≠ 0)
    (hT : ∀ i, HasSequentialCertificate (T i) y ord 0 0 𝒢) : HasSequentialCertificate (bigTensor T) y ord 0 0 𝒢 := by
  induction m with
  | zero =>
    refine HasSequentialCertificate.congr (certificate_diagonal_indicator (M := Unit) hOrdInjective2 ∅)
      (Equivalent.of_equiv3 (fun v => Equiv.ofUnique _ _) fun _ => ?_)
    simp [diagonalIndicator, bigTensor]
  | succ m ih =>
    have := (hT 0).tensor2 (ih (fun i => h0 i.succ) fun i => hT i.succ) (h0 0)
      (bigTensor_ne_zero fun i => h0 i.succ)
    simp only [add_zero] at this
    exact this.congr (symm3 (Equivalent.of_equiv3 (fun v => (Fin.consEquiv fun i => X i v).symm)
      fun _ => Fin.prod_univ_succ _))

theorem certificate_diagonal_product [Nonempty V] (hOrdInjective2 : Function.Injective ord) (z : DiagonalProductData V) :
    HasSequentialCertificate z.toTensor2 y ord 0 0 𝒢 :=
  certificate_big_tensor hOrdInjective2 (fun _ => diagonal_ne_zero _) fun _ => certificate_diagonal_indicator hOrdInjective2 _

theorem exists_injective_order_min (t : V) : ∃ ord : V → ℕ, Function.Injective ord ∧ ∀ v ≠ t, ord t < ord v := by
  refine ⟨fun v => if v = t then 0 else (Fintype.equivFin V v : ℕ) + 1, fun a b hab => ?_,
    fun v hWitness => by simp [hWitness]⟩
  by_cases ha : a = t <;> by_cases hb : b = t <;> simp_all [Fin.val_inj]

theorem certificate_of_fiber_sum_bound (hOrdInjective2 : Function.Injective ord) {t : V} (ht : ∀ v ≠ t, ord t < ord v)
    (A : Finset (X t))
    (hA : ∀ x, S x ≠ 0 → x t ∈ A) (hLowerBound18 : ∀ G ∈ 𝒢, HasSpreadGain G S y (Real.log A.card - j))
    (hh : ∀ a, open Classical in ∑ x with x t = a, |(S x : ℝ)| ≤ Real.exp h) :
    HasSequentialCertificate S y ord h j 𝒢 := by
  let F : ∀ v, Finset (X v) := Function.update (fun v => univ) t A
  let e v (a : (¬v = t → F v) × (v = t → F v)) : X v := (propSplitEquiv (v = t) (F v) a).1
  have he v : Function.Injective (e v) := Subtype.val_injective.comp (propSplitEquiv _ _).injective
  have h0 x (hx : S x ≠ 0) v : x v ∈ Set.range (e v) := by
    have : x v ∈ F v := by rcases eq_or_ne v t with rfl | hWitness <;> simp [F, *]
    exact ⟨(propSplitEquiv _ _).symm ⟨x v, this⟩, by simp [e]⟩
  refine ⟨fun v => ¬v = t → F v, fun v => v = t → F v, inferInstance, inferInstance,
    fun z => S fun v => e v (z v), ⟨IntRestricts.sub' e fun _ => rfl, IntRestricts.extend2 e he (fun _ => rfl) h0⟩,
    ?_,
    fun G hG => ?_⟩
  · haveI := subsingleton_prop_arrow_of_false (not_not.2 (rfl : t = t)) (F t)
    refine sequential_bound_of_fiber_mass hOrdInjective2 t ht (fun v hWitness => subsingleton_prop_arrow_of_false hWitness _) fun a =>
      le_trans ?_ (hh (e t a))
    refine (sum_map _ ⟨fun x v => e v (x v), fun x x' hxx => funext fun v => he v (congr_fun hxx v)⟩
      fun x' => |(S x' : ℝ)|).ge.trans
      (sum_le_sum_of_subset_of_nonneg (fun x' hx' => ?_) fun _ _ _ => abs_nonneg _)
    obtain ⟨x, hx, rfl⟩ := mem_map.1 hx'
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact congrArg (e t) hx
  · simpa [output_log_size_eq_sum_filter fun v => v = t, filter_eq', F]
      using (HasSpreadGain.extend2 e he (fun _ => rfl) h0).1 (hLowerBound18 G hG)

end AuxiliaryTheory.PlanarValuation.SequentialCertificate
