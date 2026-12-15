/- Reading edition
Defines the submodule regular at finitely many places and the reduced divisor of a place
set, computes section dimensions after subtracting it, and constructs evaluation images of
large dimension.
-/

import P.Arithmetic.P.PairArgumentStepStatements
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Pair.EvaluationAtPlaces

open Module

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

def integralAtSubmodule (hL : FunctionFieldInputs) (G : Finset (Place5 k F)) : Submodule k F where
  carrier := {f | ∀ P ∈ G, P.OrderAtLeast3 0 f}
  add_mem' {a b} ha hb P hP := hL.dualSpan k F P 0 a b (ha P hP) (hb P hP)
  zero_mem' _ _ := Or.inl rfl
  smul_mem' c f hf P hP := by
    rw [Algebra.smul_def]
    simpa using P.bounded_mul67 hL.existence3 (P.ordGe_zero_algebraMap hL.valZero c) (hf P hP)

theorem pow_le_integralAt (hL : FunctionFieldInputs) {G : Finset (Place5 k F)} {U : Submodule k F}
    (h : U ≤ integralAtSubmodule hL G) : ∀ n : ℕ, U ^ n ≤ integralAtSubmodule hL G
  | 0 => by
    rw [pow_zero, Submodule.one_le]
    intro P _
    simpa using P.ordGe_zero_algebraMap hL.valZero (1 : k)
  | n + 1 => by
    rw [pow_succ, Submodule.mul_le]
    intro a ha b hb P hP
    simpa using P.bounded_mul67 hL.existence3 (pow_le_integralAt hL h n ha P hP) (h hb P hP)

def evaluationLinearMap (hL : FunctionFieldInputs) {G : Finset (Place5 k F)} (M : Submodule k F) (hM : M ≤ integralAtSubmodule hL G) :
    M →ₗ[k] (↥G → k) where
  toFun f P := P.1.val f.1
  map_add' f g := by
    funext P
    exact P.1.val_add16 hL.existence3 hL.dualSpan hL.valZero hL.valMul (hM f.2 P.1 P.2) (hM g.2 P.1 P.2)
  map_smul' c f := by
    funext P
    change P.1.val (c • f.1) = c * P.1.val f.1
    rw [Algebra.smul_def, P.1.val_mul50 hL.existence3 hL.dualSpan hL.valZero hL.valMul
      (P.1.ordGe_zero_algebraMap hL.valZero c) (hM f.2 P.1 P.2),
      P.1.valuation_algebraMap_eq_one3 hL.existence3 hL.dualSpan hL.valZero hL.valMul]

theorem val_prod_and_regular (hL : FunctionFieldInputs) (P : Place5 k F) {ι : Type} (s : Finset ι) (f : ι → F)
    (h : ∀ i ∈ s, P.OrderAtLeast3 0 (f i)) :
    P.val (∏ i ∈ s, f i) = ∏ i ∈ s, P.val (f i) ∧ P.OrderAtLeast3 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simpa using P.valuation_algebraMap_eq_one3 hL.existence3 hL.dualSpan hL.valZero hL.valMul (1 : k)
    · simpa using P.ordGe_zero_algebraMap hL.valZero (1 : k)
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have h3 := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      P.val_mul50 hL.existence3 hL.dualSpan hL.valZero hL.valMul h3 h2, h1]
    exact ⟨rfl, by simpa using P.bounded_mul67 hL.existence3 h3 h2⟩

theorem upperTail_zero_of_frame (hL : FunctionFieldInputs) (X : Frame k F) {P : Place5 k F} (hP : X.K P = 0) {f : F}
    (hf : f ∈ X.R 2 0) : P.OrderAtLeast3 0 f := by
  have h := (hL.spaceMono k F ((2 : ℤ) • X.K + 0) f).mp hf P
  simpa [hP] using h

def placesDivisor (S : Finset (Place5 k F)) : Divisor2 k F := ∑ P ∈ S, Finsupp.single P 1

omit [IsCurveFunctionField k F] in
open Classical in
theorem placesDivisor_apply (S : Finset (Place5 k F)) (P : Place5 k F) :
    placesDivisor S P = if P ∈ S then 1 else 0 := by
  unfold placesDivisor
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

theorem degree_placesDivisor (S : Finset (Place5 k F)) : (placesDivisor S).indexWeight = S.card := by
  classical
  unfold placesDivisor
  induction S using Finset.induction_on with
  | empty => simp [Divisor2.indexWeight]
  | insert a s ha ih =>
    have h1 : Divisor2.indexWeight (Finsupp.single a (1 : ℤ) : Divisor2 k F) = 1 := by
      unfold Divisor2.indexWeight
      exact Finsupp.sum_single_index rfl
    rw [Finset.sum_insert ha, Divisor2.degree_add3, ih, h1, Finset.card_insert_of_notMem ha]
    push_cast
    ring

theorem mem_sections_sub_places_iff (hL : FunctionFieldInputs) (X : Frame k F) {S : Finset (Place5 k F)}
    (hK : ∀ P ∈ S, X.K P = 0) (f : F) :
    f ∈ riemannRochSpace2 k ((2 : ℤ) • X.K - placesDivisor S) ↔ f ∈ X.R 2 0 ∧ ∀ P ∈ S, P.val f = 0 := by
  have hR : f ∈ X.R 2 0 ↔ ∀ P : Place5 k F, P.OrderAtLeast3 (-((2 : ℤ) * X.K P)) f := by
    rw [show X.R 2 0 = riemannRochSpace2 k ((2 : ℤ) • X.K + 0) from rfl, hL.spaceMono k F]
    simp
  rw [hR, hL.spaceMono k F]
  simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    placesDivisor_apply]
  constructor
  · intro h
    refine ⟨fun P => P.bounded_mono232 ?_ (h P), fun P hP => ?_⟩
    · split_ifs <;> omega
    · have h1 := h P
      simp only [hP, ↓reduceIte, hK P hP] at h1
      apply P.val_eq_measure hL.existence3 hL.dualSpan hL.valZero hL.valMul
      rw [map_zero, sub_zero]
      exact P.bounded_mono232 (by norm_num) h1
  · rintro ⟨h, h0⟩ P
    by_cases hP : P ∈ S
    · have h2 := h P
      rw [hK P hP] at h2
      have h1 := P.sub_val_upperTail hL.valMul (P.bounded_mono232 (by norm_num) h2)
      rw [h0 P hP, map_zero, sub_zero] at h1
      simp only [hP, ↓reduceIte, hK P hP]
      exact P.bounded_mono232 (by norm_num) h1
    · simpa [hP] using h P

theorem finrank_sections_sub_places (hL : FunctionFieldInputs) (X : Frame k F) (S : Finset (Place5 k F))
    (hS : S.card + 2 < 2 * genus2 k F) :
    (finrank k (riemannRochSpace2 k ((2 : ℤ) • X.K - placesDivisor S)) : ℤ) = 3 * genus2 k F - 3 - S.card := by
  have hWeightEq : ((2 : ℤ) • X.K - placesDivisor S).indexWeight = 2 * (2 * genus2 k F - 2) - S.card := by
    rw [Divisor2.degree_sub, Divisor2.degree_zsmul, hL.degreeAdd k F X, degree_placesDivisor]
  rw [hL.weightData k F _ (by rw [hWeightEq]; omega), hWeightEq]
  ring

open Classical in
theorem exists_evaluation_image (hL : FunctionFieldInputs) (X : Frame k F) (U : Submodule k F) (c : ℕ)
    (hU : U ≤ X.R 2 0) (hc : 3 * genus2 k F ≤ finrank k U + c + 3)
    (B G : Finset (Place5 k F)) (hDisjoint28 : Disjoint B G) (hK : ∀ P ∈ B ∪ G, X.K P = 0)
    (hsize : B.card + G.card + 2 < 2 * genus2 k F) :
    ∃ Y : Submodule k (↥G → k), G.card ≤ finrank k Y + c ∧
      ∀ y ∈ Y, ∃ u ∈ U, (∀ P ∈ B, P.val u = 0) ∧ ∀ P : ↥G, y P = P.1.val u := by
  have hKZeroOnB : ∀ P ∈ B, X.K P = 0 := fun P hP => hK P (Finset.mem_union_left G hP)
  have hKG : ∀ P ∈ G, X.K P = 0 := fun P hP => hK P (Finset.mem_union_right B hP)
  have hR : X.R 2 0 = riemannRochSpace2 k ((2 : ℤ) • X.K - placesDivisor ∅) := by
    simp [Frame.R, placesDivisor]
  have : FiniteDimensional k (X.R 2 0) := hL.finiteDim k F _
  have : FiniteDimensional k (riemannRochSpace2 k ((2 : ℤ) • X.K - placesDivisor B)) := hL.finiteDim k F _
  have : FiniteDimensional k (riemannRochSpace2 k ((2 : ℤ) • X.K - placesDivisor (B ∪ G))) := hL.finiteDim k F _
  have : FiniteDimensional k U := Submodule.finiteDimensional_of_le hU
  have hStageLe : riemannRochSpace2 k ((2 : ℤ) • X.K - placesDivisor B) ≤ X.R 2 0 :=
    fun f hf => ((mem_sections_sub_places_iff hL X hKZeroOnB f).mp hf).1
  have hInfLe7 : U ⊓ riemannRochSpace2 k ((2 : ℤ) • X.K - placesDivisor B) ≤ integralAtSubmodule hL G :=
    fun f hf P hP => upperTail_zero_of_frame hL X (hKG P hP) (hU (Submodule.mem_inf.mp hf).1)
  let φ := evaluationLinearMap hL _ hInfLe7
  refine ⟨LinearMap.range φ, ?_, ?_⟩
  · have hKerMem : ∀ v : LinearMap.ker φ, (v.1.1 : F) ∈ riemannRochSpace2 k ((2 : ℤ) • X.K - placesDivisor (B ∪ G)) := by
      intro v
      have hv1 := (mem_sections_sub_places_iff hL X hKZeroOnB v.1.1).mp (Submodule.mem_inf.mp v.1.2).2
      refine (mem_sections_sub_places_iff hL X hK v.1.1).mpr ⟨hv1.1, fun P hP => ?_⟩
      rcases Finset.mem_union.mp hP with hPB | hPG
      · exact hv1.2 P hPB
      · exact congrFun (LinearMap.mem_ker.mp v.2) ⟨P, hPG⟩
    let ψ : LinearMap.ker φ →ₗ[k] riemannRochSpace2 k ((2 : ℤ) • X.K - placesDivisor (B ∪ G)) :=
      LinearMap.codRestrict _ (Submodule.subtype _ ∘ₗ (LinearMap.ker φ).subtype) hKerMem
    have hψ : Function.Injective ψ := by
      intro a b hab
      have := congrArg Subtype.val hab
      exact Subtype.ext (Subtype.ext this)
    have e1 := LinearMap.finrank_range_add_finrank_ker φ
    have e2 := LinearMap.finrank_le_finrank_of_injective hψ
    have hFinrankSum := Submodule.finrank_sup_add_finrank_inf_eq U (riemannRochSpace2 k ((2 : ℤ) • X.K - placesDivisor B))
    have hFinrankSupLe : finrank k ↥(U ⊔ riemannRochSpace2 k ((2 : ℤ) • X.K - placesDivisor B)) ≤ finrank k (X.R 2 0) :=
      Submodule.finrank_mono (sup_le hU hStageLe)
    have hSectionsEmpty := finrank_sections_sub_places hL X ∅ (by simp; omega)
    have f1 := finrank_sections_sub_places hL X B (by omega)
    have f2 := finrank_sections_sub_places hL X (B ∪ G) (by rw [Finset.card_union_of_disjoint hDisjoint28]; omega)
    rw [← hR] at hSectionsEmpty
    rw [Finset.card_union_of_disjoint hDisjoint28] at f2
    simp only [Finset.card_empty, CharP.cast_eq_zero, sub_zero] at hSectionsEmpty
    omega
  · intro y hy
    obtain ⟨v, rfl⟩ := LinearMap.mem_range.mp hy
    exact ⟨v.1, (Submodule.mem_inf.mp v.2).1,
      ((mem_sections_sub_places_iff hL X hKZeroOnB v.1).mp (Submodule.mem_inf.mp v.2).2).2, fun P => rfl⟩

open Classical in
theorem card_filter_subtype {α : Type} (s : Finset α) (p : α → Prop) :
    (Finset.univ.filter fun x : ↥s => p x.1).card = (s.filter p).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext a
  simp [and_comm]

end ArithmeticCore.ValuedFunctionFields.Pair.EvaluationAtPlaces
