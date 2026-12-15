/- Reading edition
Studies linear combinations ∑ lᵢ sᵢ with coefficients outside a finite set of hyperplanes,
proving closure properties and that over an infinite field such generic combinations
exist.
-/

import P.SurfaceInequalities.L.LocalDropAssemblyStatements
import P.SurfaceInequalities.V.ValuationComapAndCofiniteFacts

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.GenericLinearCombinationPrinciple

open ValuedFunctionFields
open scoped Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
  {ι : Type} [Fintype ι]

variable (Ω) in
def linearCombination5 (s : ι → F) (l : ι → L) : F := ∑ i, mapConstant Ω (l i) * s i

lemma linear_combination_add (s : ι → F) (l l' : ι → L) : linearCombination5 Ω s (l + l') = linearCombination5 Ω s l + linearCombination5 Ω s l' := by
  simp [linearCombination5, mapConstant, add_mul, Finset.sum_add_distrib]

lemma linear_combination_smul2 (s : ι → F) (c : L) (l : ι → L) : linearCombination5 Ω s (c • l) = mapConstant Ω c * linearCombination5 Ω s l := by
  simp [linearCombination5, mapConstant, Finset.mul_sum, mul_assoc]

lemma linear_combination_single_one (s : ι → F) (j : ι) : linearCombination5 Ω s (Pi.single j (1 : L)) = s j := by
  simp [linearCombination5, mapConstant, Pi.single_apply]

variable (L Ω) in
def coefficientSubmodule (s : ι → F) (P : F → Prop) (h0 : P 0) (hAdd2 : ∀ a b, P a → P b → P (a + b))
    (hSmul21 : ∀ (c : L) a, P a → P (mapConstant Ω c * a)) : Submodule L (ι → L) where
  carrier := {l | P (linearCombination5 Ω s l)}
  zero_mem' := by simpa [linearCombination5, mapConstant] using h0
  add_mem' := fun {a b} ha hb => by
    show P (linearCombination5 Ω s (a + b))
    rw [linear_combination_add]
    exact hAdd2 _ _ ha hb
  smul_mem' := fun c l hl => by
    show P (linearCombination5 Ω s (c • l))
    rw [linear_combination_smul2]
    exact hSmul21 c _ hl

lemma forMost_not_of_closed_witness (s : ι → F) (P : F → Prop) (h0 : P 0) (hAdd2 : ∀ a b, P a → P b → P (a + b))
    (hSmul21 : ∀ (c : L) a, P a → P (mapConstant Ω c * a)) (v : ι → L) (hWitness : ¬ P (linearCombination5 Ω s v)) :
    HoldsForGenericLinearCombination L Ω s fun q => ¬ P q := by
  obtain ⟨f, hfv, hle⟩ :=
    Submodule.exists_le_ker_of_notMem (p := coefficientSubmodule L Ω s P h0 hAdd2 hSmul21) (v := v) hWitness
  set z : ι → L := fun i => f fun j => if i = j then 1 else 0
  have hf : ∀ l, f l = l ⬝ᵥ z := fun l => by
    rw [LinearMap.pi_apply_eq_sum_univ f l]
    simp [dotProduct, z]
  refine ⟨{z}, fun h => hfv ?_, fun l hl hP => hl z (Finset.mem_singleton_self z) ?_⟩
  · rw [hf, ← Finset.mem_singleton.mp h, dotProduct_zero]
  · rw [← hf]
    exact LinearMap.mem_ker.mp (hle (show l ∈ coefficientSubmodule L Ω s P h0 hAdd2 hSmul21 from hP))

variable (L) in
lemma generic_of_forall (s : ι → F) (p : F → Prop) (h : ∀ l : ι → L, p (linearCombination5 Ω s l)) : HoldsForGenericLinearCombination L Ω s p :=
  ⟨∅, by simp, fun l _ => h l⟩

lemma generic_and {s : ι → F} {p p' : F → Prop} (h : HoldsForGenericLinearCombination L Ω s p) (h' : HoldsForGenericLinearCombination L Ω s p') :
    HoldsForGenericLinearCombination L Ω s fun q => p q ∧ p' q := by
  obtain ⟨Z, hDataZ, hp⟩ := h
  obtain ⟨Z', hZ', hp'⟩ := h'
  refine ⟨Z ∪ Z', by simp [hDataZ, hZ'], fun l hl => ⟨hp l fun z hz => hl z ?_, hp' l fun z hz => hl z ?_⟩⟩
  · exact Finset.mem_union_left _ hz
  · exact Finset.mem_union_right _ hz

lemma generic_mono {s : ι → F} {p p' : F → Prop} (h : HoldsForGenericLinearCombination L Ω s p) (hp : ∀ q, p q → p' q) :
    HoldsForGenericLinearCombination L Ω s p' := by
  obtain ⟨Z, hDataZ, h⟩ := h
  exact ⟨Z, hDataZ, fun l hl => hp _ (h l hl)⟩

lemma generic_finset_forall {α : Type} (s : ι → F) (𝒱 : Finset α) (p : α → F → Prop)
    (h : ∀ V ∈ 𝒱, HoldsForGenericLinearCombination L Ω s (p V)) : HoldsForGenericLinearCombination L Ω s fun q => ∀ V ∈ 𝒱, p V q := by
  induction 𝒱 using Finset.induction_on with
  | empty => exact generic_of_forall L s _ fun l V hV => absurd hV (Finset.notMem_empty V)
  | insert a S _ ih =>
    refine generic_mono (generic_and (h a (Finset.mem_insert_self a S))
      (ih fun V hV => h V (Finset.mem_insert_of_mem hV))) fun q hq V hV => ?_
    rcases Finset.mem_insert.mp hV with rfl | hV
    · exact hq.1
    · exact hq.2 V hV

variable (L) in
def orthogonalSubmodule (z : ι → L) : Submodule L (ι → L) where
  carrier := {l | l ⬝ᵥ z = 0}
  zero_mem' := by simp
  add_mem' := fun {a b} (ha : a ⬝ᵥ z = 0) (hb : b ⬝ᵥ z = 0) => by
    show (a + b) ⬝ᵥ z = 0
    rw [add_dotProduct, ha, hb, add_zero]
  smul_mem' := fun c l (hl : l ⬝ᵥ z = 0) => by
    show (c • l) ⬝ᵥ z = 0
    rw [smul_dotProduct, hl, smul_zero]

lemma exists_of_forMost [Infinite L] (s : ι → F) (p : F → Prop) (h : HoldsForGenericLinearCombination L Ω s p) :
    ∃ l : ι → L, p (linearCombination5 Ω s l) := by
  obtain ⟨Z, hDataZ, hp⟩ := h
  have htop : ⊤ ∉ Z.image (orthogonalSubmodule L) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro z hz he
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (ne_of_mem_of_not_mem hz hDataZ)
    have hmem : Pi.single j (1 : L) ∈ orthogonalSubmodule L z := he ▸ Submodule.mem_top
    exact hj (by simpa [orthogonalSubmodule, single_dotProduct] using hmem)
  obtain ⟨l, hl⟩ := (Set.ne_univ_iff_exists_notMem _).mp
    (Subspace.biUnion_ne_univ_of_top_notMem htop)
  refine ⟨l, hp l fun z hz h0 => hl ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨orthogonalSubmodule L z, Finset.mem_image_of_mem _ hz, h0⟩

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly.GenericLinearCombinationPrinciple

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly

open ValuedFunctionFields GenericLinearCombinationPrinciple
open scoped Classical

theorem nullstellensatz_witness_proof : nullstellensatzWitnessStatement := by
  intro L Ω F _ _ _ _ _ _ ι _ s
  refine ⟨fun p hp => exists_of_forMost s p hp, fun hs 𝒱 hVMem => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hs
  have hNonzeroClosed : HoldsForGenericLinearCombination L Ω s fun q => q ≠ 0 :=
    forMost_not_of_closed_witness (Ω := Ω) s (fun q => q = 0) rfl (fun a b ha hb => by rw [ha, hb, add_zero])
      (fun c a ha => by rw [ha, mul_zero]) (Pi.single j 1) (by rw [linear_combination_single_one]; exact hj)
  refine generic_mono (generic_and hNonzeroClosed (generic_finset_forall s 𝒱 _ fun V hV => ?_)) fun q hq => hq
  set m := Finset.univ.sup fun i => V.valuation (s i) with hm
  have hc : ∀ c : L, V.valuation (mapConstant Ω c : F) ≤ 1 := fun c =>
    (V.valuation_le_one_iff _).mpr (hVMem V hV c)
  have hjm : V.valuation (s j) ≤ m := Finset.le_sup (f := fun i => V.valuation (s i))
    (Finset.mem_univ j)
  have hm0 : 0 < m := lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hj)) hjm
  obtain ⟨i0, -, hSupEq⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j, Finset.mem_univ j⟩
    fun i => V.valuation (s i)
  have hlt : HoldsForGenericLinearCombination L Ω s fun q => ¬ V.valuation q < m :=
    forMost_not_of_closed_witness s (fun q => V.valuation q < m) (by simpa using hm0)
      (fun a b ha hb => Valuation.map_add_lt _ ha hb)
      (fun c a ha => by
        rw [Valuation.map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hc c)) ha)
      (Pi.single i0 1) (by rw [linear_combination_single_one, ← hSupEq]; exact lt_irrefl _)
  have hle : HoldsForGenericLinearCombination L Ω s fun q => V.valuation q ≤ m :=
    generic_of_forall L s _ fun l => Valuation.map_sum_le _ fun i _ => by
      rw [Valuation.map_mul]
      exact (mul_le_of_le_one_left' (hc (l i))).trans
        (Finset.le_sup (f := fun i => V.valuation (s i)) (Finset.mem_univ i))
  exact generic_mono (generic_and hle hlt) fun q hq => le_antisymm hq.1 (not_lt.mp hq.2)

end ArithmeticCore.BogomolovMiyaokaYauTheory.LocalDropAssembly
