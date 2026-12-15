/- Reading edition
Develops basic algebra for list folds of model elements under the box addition, including
mean-zero preservation, regrouping by independent keys, and Pythagorean identities for
squared norms of independent summands.
-/

module
public import P.Zeta.O.OppositeCellStability
public import P.Zeta.P.PairRestrictionAndBandProfile
public import P.Zeta.C.ChartFiberAverageEstimates
public import P.Zeta.I.IntegerStepFamilies
public import P.Zeta.W.WindowReplacementEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.ShearBlockAnalysis

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta ZetaTheory.IsAdmissibleZeta.TransferPartitionGramBound

variable {w : ZeroEstimates.Setup2}

def listBoxSum3 {ι : Type} (l : List ι) (p : ι → w.A.M.F) : w.A.M.F := (l.map p).foldr (· ⊞₂ ·) 0

theorem placeLogSum_nil {ι : Type} (p : ι → w.A.M.F) : listBoxSum3 [] p = 0 := rfl

theorem placeLogSum_cons {ι : Type} (a : ι) (l : List ι) (p : ι → w.A.M.F) : listBoxSum3 (a :: l) p = p a ⊞₂ listBoxSum3 l p := rfl

theorem firstMoment_placeLogSum_eq_zero {ι : Type} (l : List ι) (p : ι → w.A.M.F) (hp : ∀ i ∈ l, (p i).mean2 = 0) :
    (listBoxSum3 l p).mean2 = 0 := by
  induction l with
  | nil => exact Filtration2.first_moment_eq_zero2
  | cons a l ih =>
    rw [placeLogSum_cons, Filtration2.degree_box, hp a List.mem_cons_self, ih fun i hi => hp i (List.mem_cons_of_mem a hi), add_zero]

theorem fixedByStabilizer_placeLogSum {ι Γ : Type} (Z : SampleDomain → Γ) (l : List ι) (p : ι → w.A.M.F) (hp : ∀ i ∈ l, Invariant2 Z (p i)) :
    Invariant2 Z (listBoxSum3 l p) :=
  ZetaTheory.IntegerStepFamilies.fixed_by_stabilizer_foldr_box3 Z p l hp

theorem box_box_comm4 {Γ Δ : Type} {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') {x x' y y' : w.A.M.F}
    (hx : x.mean2 = 0) (hx' : x'.mean2 = 0) (fx : Invariant2 Z x) (fx' : Invariant2 Z x') (compatibility_of_successive_data : Invariant2 Z' y) (hYPrimeFixed : Invariant2 Z' y') :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  (indep_product_formulas (W := w.A.toEquivariantModel) h (polar_of_firstMoment_eq_zero hx) (polar_of_firstMoment_eq_zero hx')
    (polar_of_firstMoment_eq_zero (by rw [Filtration2.degree_box, hx, hx', add_zero])) fx fx' compatibility_of_successive_data hYPrimeFixed).2.2

theorem normFromZero_sq_add_of_indep {Γ Δ : Type} {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') {x y : w.A.M.F}
    (hx : x.mean2 = 0) (fx : Invariant2 Z x) (compatibility_of_successive_data : Invariant2 Z' y) : norm2 (x ⊞₂ y) ^ 2 = norm2 x ^ 2 + norm2 y ^ 2 := by
  have h0 : (0 : w.A.M.F).mean2 = 0 := Filtration2.first_moment_eq_zero2
  have h1 := (indep_product_formulas (W := w.A.toEquivariantModel) h (polar_of_firstMoment_eq_zero hx) (polar_of_firstMoment_eq_zero h0)
    (polar_of_firstMoment_eq_zero (by rw [Filtration2.degree_box, hx, h0, add_zero])) fx (ImportedChain.fixedByStabilizer_zero Z) compatibility_of_successive_data (ImportedChain.fixedByStabilizer_zero Z')).1
  rw [box_zero] at h1
  simpa [norm2] using h1

theorem placeLogSum_split_filter {ι Γ Δ : Type} (l : List ι) (p : ι → w.A.M.F) (c : ι → Prop) [DecidablePred c]
    {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} (h : Indep Z Z') (hm : ∀ i ∈ l, (p i).mean2 = 0)
    (hBounds2 : ∀ i ∈ l, c i → Invariant2 Z (p i)) (hout : ∀ i ∈ l, ¬ c i → Invariant2 Z' (p i)) :
    listBoxSum3 l p = listBoxSum3 (l.filter fun i => decide (c i)) p ⊞₂ listBoxSum3 (l.filter fun i => !decide (c i)) p := by
  induction l with
  | nil => simp [placeLogSum_nil, box_zero]
  | cons a l ih =>
    have hm' : ∀ i ∈ l, (p i).mean2 = 0 := fun i hi => hm i (List.mem_cons_of_mem a hi)
    have hTailFixedIn : ∀ i ∈ l, c i → Invariant2 Z (p i) := fun i hi => hBounds2 i (List.mem_cons_of_mem a hi)
    have hTailFixedOut : ∀ i ∈ l, ¬ c i → Invariant2 Z' (p i) := fun i hi => hout i (List.mem_cons_of_mem a hi)
    have hFilteredSumZero : (listBoxSum3 (l.filter fun i => decide (c i)) p).mean2 = 0 :=
      firstMoment_placeLogSum_eq_zero _ p fun i hi => hm' i (List.mem_of_mem_filter hi)
    have hfc : Invariant2 Z (listBoxSum3 (l.filter fun i => decide (c i)) p) :=
      fixedByStabilizer_placeLogSum Z _ p fun i hi => hTailFixedIn i (List.mem_of_mem_filter hi) (by simpa using (List.mem_filter.mp hi).2)
    have hComplementSumFixed : Invariant2 Z' (listBoxSum3 (l.filter fun i => !decide (c i)) p) :=
      fixedByStabilizer_placeLogSum Z' _ p fun i hi => hTailFixedOut i (List.mem_of_mem_filter hi) (by simpa using (List.mem_filter.mp hi).2)
    rw [placeLogSum_cons, ih hm' hTailFixedIn hTailFixedOut]
    by_cases hc : c a
    · simp only [List.filter_cons, hc, decide_true, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, placeLogSum_cons]
      have e := box_box_comm4 h (hm a List.mem_cons_self) hFilteredSumZero (hBounds2 a List.mem_cons_self hc) hfc
        (ImportedChain.fixedByStabilizer_zero Z') hComplementSumFixed
      simpa only [box_zero, zero_box] using e
    · simp only [List.filter_cons, hc, decide_false, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, placeLogSum_cons]
      have e := box_box_comm4 h Filtration2.first_moment_eq_zero2 hFilteredSumZero (ImportedChain.fixedByStabilizer_zero Z) hfc
        (hout a List.mem_cons_self hc) hComplementSumFixed
      simpa only [box_zero, zero_box] using e

theorem placeLogSum_regroup_by_key {ι κ : Type} [DecidableEq κ] {A B : κ → Type} (p : ι → w.A.M.F) (b : ι → κ)
    (vanishingSet : ∀ k, SampleDomain → A k) (rightVar : ∀ k, SampleDomain → B k) (hind : ∀ k, Indep (vanishingSet k) (rightVar k))
    (hm : ∀ i, (p i).mean2 = 0) (hBounds2 : ∀ k i, b i = k → Invariant2 (vanishingSet k) (p i))
    (hout : ∀ k i, b i ≠ k → Invariant2 (rightVar k) (p i)) :
    ∀ (K : List κ), K.Nodup → ∀ l : List ι, (∀ i ∈ l, b i ∈ K) →
      listBoxSum3 l p = listBoxSum3 K fun k => listBoxSum3 (l.filter fun i => decide (b i = k)) p := by
  intro K
  induction K with
  | nil =>
    intro _ l hl
    have : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun i hi => by simpa using hl i hi
    subst this
    rfl
  | cons k K ih =>
    intro hK l hl
    have hkNotMem : k ∉ K := (List.nodup_cons.mp hK).1
    rw [placeLogSum_split_filter l p (fun i => b i = k) (hind k) (fun i _ => hm i) (fun i _ hi => hBounds2 k i hi)
      (fun i _ hi => hout k i hi), placeLogSum_cons]
    congr 1
    rw [ih (List.nodup_cons.mp hK).2 _ (fun i hi => by
      have h1 := List.mem_filter.mp hi
      have h2 := hl i h1.1
      have h3 : b i ≠ k := by simpa using h1.2
      simpa [h3] using h2)]
    unfold listBoxSum3
    congr 1
    apply List.map_congr_left
    intro k' hk'
    have hkNe : k' ≠ k := fun h => hkNotMem (h ▸ hk')
    have hq : (List.filter (fun a => decide (b a = k') && !decide (b a = k)) l) =
        List.filter (fun i => decide (b i = k')) l := by
      apply List.filter_congr
      intro i _
      by_cases h : b i = k'
      · simp [h, hkNe]
      · simp [h]
    rw [List.filter_filter, hq]

theorem placeLogSum_pair {ι : Type} [DecidableEq ι] {l : List ι} (hl : l.Nodup) {a c : ι} (hac : a ≠ c)
    (hmem : ∀ i, i ∈ l ↔ i = a ∨ i = c) (p : ι → w.A.M.F) : listBoxSum3 l p = p a ⊞₂ p c := by
  have hf : l.toFinset = {a, c} := by
    ext i
    simp [hmem]
  have hlen : l.length = 2 := by
    rw [← List.toFinset_card_of_nodup hl, hf, Finset.card_pair hac]
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hlen
  have hxy : x ≠ y := by simpa using hl
  have hx := (hmem x).mp (by simp)
  have hy := (hmem y).mp (by simp)
  rw [placeLogSum_cons, placeLogSum_cons, placeLogSum_nil, box_zero]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact box_comm _ _
  · exact absurd rfl hxy

theorem placeLogSum_singleton {ι : Type} [DecidableEq ι] {l : List ι} (hl : l.Nodup) {a : ι} (hmem : ∀ i, i ∈ l ↔ i = a)
    (p : ι → w.A.M.F) : listBoxSum3 l p = p a := by
  have hf : l.toFinset = {a} := by
    ext i
    simp [hmem]
  have hlen : l.length = 1 := by
    rw [← List.toFinset_card_of_nodup hl, hf, Finset.card_singleton]
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hx := (hmem x).mp (by simp)
  subst hx
  rw [placeLogSum_cons, placeLogSum_nil, box_zero]

theorem placeLogSum_congr {ι : Type} (l : List ι) {p q : ι → w.A.M.F} (h : ∀ i ∈ l, p i = q i) : listBoxSum3 l p = listBoxSum3 l q := by
  unfold listBoxSum3
  rw [List.map_congr_left h]

theorem normFromZero_sq_placeLogSum_indep {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : κ → Type} [∀ k, Fintype (Γ k)]
    {X : SampleDomain → ∀ k, Γ k} (hX : Uniform2 X) (q : κ → w.A.M.F) (hm : ∀ k, (q k).mean2 = 0)
    (hf : ∀ k, Invariant2 (fun o => X o k) (q k)) :
    ∀ l : List κ, l.Nodup → norm2 (listBoxSum3 l q) ^ 2 = (l.map fun k => norm2 (q k) ^ 2).sum := by
  intro l
  induction l with
  | nil => intro _; simp [placeLogSum_nil, norm2]
  | cons a l ih =>
    intro hl
    have haNotMem : a ∉ l := (List.nodup_cons.mp hl).1
    have hsplit : Uniform2 (pair2 (fun o => X o a) fun o (β : {β // β ≠ a}) => X o β) :=
      TransferCertificate.nondegenerate_comp_balanced (TransferCertificate.uniform_fibers_equiv (Equiv.piSplitAt a Γ)) X hX
    have hind := Uniform2.linear_independent_of_cover hsplit
    have hfl : Invariant2 (fun o (β : {β // β ≠ a}) => X o β) (listBoxSum3 l q) := by
      apply fixedByStabilizer_placeLogSum
      intro k hk
      have hka : k ≠ a := fun h => haNotMem (h ▸ hk)
      refine Invariant2.mono (hf k) ?_
      intro ω ω' h
      exact congrFun h ⟨k, hka⟩
    rw [placeLogSum_cons, normFromZero_sq_add_of_indep hind (hm a) (hf a) hfl, ih (List.nodup_cons.mp hl).2, List.map_cons,
      List.sum_cons]

end ZetaTheory.ShearBlockAnalysis
