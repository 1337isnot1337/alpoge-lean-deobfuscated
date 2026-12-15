/- Reading edition
Extends a valuation along an embedding into ℂ by applying Zorn's lemma to partial
extensions on subfields, using chain unions as upper bounds and simple adjunctions to
enlarge any partial extension.
-/

module
public import P.AbelianHeights.C.CountingPrerequisiteStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open scoped NNReal

namespace ValuationExtensionZorn

section Push

variable {F : Type} [Field F] (ι : F →+* ℂ) (w : Valuation F ℝ≥0)

open Classical in
def pushforwardValuation (y : ℂ) : ℝ≥0 := if h : ∃ a, ι a = y then w h.choose else 0

theorem pushforwardValuation_apply (a : F) : pushforwardValuation ι w (ι a) = w a := by
  unfold pushforwardValuation
  split_ifs with h
  · rw [ι.injective h.choose_spec]
  · exact absurd ⟨a, rfl⟩ h

end Push

variable {E : Type} [Field E] (j : E →+* ℂ) (u : Valuation E ℝ≥0)

structure PartialExtension where
  K : Subfield ℂ
  f : ℂ → ℝ≥0
  memK : ∀ x, j x ∈ K
  compEq2 : ∀ x, f (j x) = u x
  mapZero3 : f 0 = 0
  mapOne2 : f 1 = 1
  mapMul : ∀ x ∈ K, ∀ y ∈ K, f (x * y) = f x * f y
  mapAddLe : ∀ x ∈ K, ∀ y ∈ K, f (x + y) ≤ max (f x) (f y)

namespace PartialExtension

variable {j u}

instance : Preorder (PartialExtension j u) where
  le a b := a.K ≤ b.K ∧ ∀ x ∈ a.K, a.f x = b.f x
  le_refl _ := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans _ _ _ hab hbc := ⟨hab.1.trans hbc.1, fun x hx => (hab.2 x hx).trans (hbc.2 x (hab.1 hx))⟩

def toValuation5 (a : PartialExtension j u) : Valuation a.K ℝ≥0 where
  toFun x := a.f x
  map_zero' := a.mapZero3
  map_one' := a.mapOne2
  map_mul' x y := a.mapMul x x.2 y y.2
  map_add_le_max' x y := a.mapAddLe x x.2 y y.2

theorem toValuation_apply (a : PartialExtension j u) (x : a.K) : a.toValuation5 x = a.f x := rfl

variable (j u) in
def ofEmbedding {F : Type} [Field F] (ι : F →+* ℂ) (w : Valuation F ℝ≥0) (hj : ∀ x, ∃ a, ι a = j x)
    (hw : ∀ a x, ι a = j x → w a = u x) : PartialExtension j u where
  K := ι.fieldRange
  f := pushforwardValuation ι w
  memK x := ι.mem_fieldRange.mpr (hj x)
  compEq2 x := by
    obtain ⟨a, ha⟩ := hj x
    rw [← ha, pushforwardValuation_apply]
    exact hw a x ha
  mapZero3 := by rw [← map_zero ι, pushforwardValuation_apply, map_zero]
  mapOne2 := by rw [← map_one ι, pushforwardValuation_apply, map_one]
  mapMul x hx y hy := by
    obtain ⟨a, rfl⟩ := ι.mem_fieldRange.mp hx
    obtain ⟨b, rfl⟩ := ι.mem_fieldRange.mp hy
    rw [← map_mul, pushforwardValuation_apply, pushforwardValuation_apply, pushforwardValuation_apply, map_mul]
  mapAddLe x hx y hy := by
    obtain ⟨a, rfl⟩ := ι.mem_fieldRange.mp hx
    obtain ⟨b, rfl⟩ := ι.mem_fieldRange.mp hy
    rw [← map_add, pushforwardValuation_apply, pushforwardValuation_apply, pushforwardValuation_apply]
    exact w.map_add a b

section Chain

variable (c : Set (PartialExtension j u)) (hc : IsChain (· ≤ ·) c) (hNonzero : c.Nonempty)

open Classical in
def chainValuation (y : ℂ) : ℝ≥0 := if h : ∃ a ∈ c, y ∈ a.K then h.choose.f y else 0

include hc

theorem chainValuation_eq {a : PartialExtension j u} (ha : a ∈ c) {y : ℂ} (hy : y ∈ a.K) : chainValuation c y = a.f y := by
  unfold chainValuation
  split_ifs with h
  swap
  · exact absurd ⟨a, ha, hy⟩ h
  obtain ⟨hb, hyb⟩ := h.choose_spec
  rcases hc.total hb ha with hba | hab
  · exact hba.2 y hyb
  · exact (hab.2 y hy).symm

theorem exists_common_member {a b : PartialExtension j u} (ha : a ∈ c) (hb : b ∈ c) {x y : ℂ} (hx : x ∈ a.K)
    (hy : y ∈ b.K) : ∃ d ∈ c, x ∈ d.K ∧ y ∈ d.K := by
  rcases hc.total ha hb with hab | hba
  · exact ⟨b, hb, hab.1 hx, hy⟩
  · exact ⟨a, ha, hx, hba.1 hy⟩

include hNonzero

theorem mem_iSup_chain_iff {y : ℂ} : y ∈ ⨆ a : c, a.1.K ↔ ∃ a ∈ c, y ∈ a.K := by
  have := hNonzero.to_subtype
  rw [Subfield.mem_iSup_of_directed]
  · exact ⟨fun ⟨a, h⟩ => ⟨a.1, a.2, h⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩
  · intro a b
    rcases hc.total a.2 b.2 with hab | hba
    · exact ⟨b, hab.1, le_rfl⟩
    · exact ⟨a, le_rfl, hba.1⟩

def chainUpperBound : PartialExtension j u where
  K := ⨆ a : c, a.1.K
  f := chainValuation c
  memK x := by
    obtain ⟨a, ha⟩ := hNonzero
    exact (mem_iSup_chain_iff c hc ⟨a, ha⟩).mpr ⟨a, ha, a.memK x⟩
  compEq2 x := by
    obtain ⟨a, ha⟩ := hNonzero
    rw [chainValuation_eq c hc ha (a.memK x), a.compEq2]
  mapZero3 := by
    obtain ⟨a, ha⟩ := hNonzero
    rw [chainValuation_eq c hc ha a.K.zero_mem, a.mapZero3]
  mapOne2 := by
    obtain ⟨a, ha⟩ := hNonzero
    rw [chainValuation_eq c hc ha a.K.one_mem, a.mapOne2]
  mapMul x hx y hy := by
    obtain ⟨a, ha, hxa⟩ := (mem_iSup_chain_iff c hc hNonzero).mp hx
    obtain ⟨b, hb, hyb⟩ := (mem_iSup_chain_iff c hc hNonzero).mp hy
    obtain ⟨d, hd, hxd, hYMem31⟩ := exists_common_member c hc ha hb hxa hyb
    rw [chainValuation_eq c hc hd (d.K.mul_mem hxd hYMem31), chainValuation_eq c hc hd hxd, chainValuation_eq c hc hd hYMem31]
    exact d.mapMul x hxd y hYMem31
  mapAddLe x hx y hy := by
    obtain ⟨a, ha, hxa⟩ := (mem_iSup_chain_iff c hc hNonzero).mp hx
    obtain ⟨b, hb, hyb⟩ := (mem_iSup_chain_iff c hc hNonzero).mp hy
    obtain ⟨d, hd, hxd, hYMem31⟩ := exists_common_member c hc ha hb hxa hyb
    rw [chainValuation_eq c hc hd (d.K.add_mem hxd hYMem31), chainValuation_eq c hc hd hxd, chainValuation_eq c hc hd hYMem31]
    exact d.mapAddLe x hxd y hYMem31

theorem le_chainUpperBound {a : PartialExtension j u} (ha : a ∈ c) : a ≤ chainUpperBound c hc hNonzero :=
  ⟨fun _ hy => (mem_iSup_chain_iff c hc hNonzero).mpr ⟨a, ha, hy⟩, fun _ hy => (chainValuation_eq c hc ha hy).symm⟩

end Chain

theorem exists_adjoin_extension (k : CountingPrerequisites) (a : PartialExtension j u) (z : ℂ) :
    ∃ w : Valuation (IntermediateField.adjoin a.K {z}) ℝ≥0,
      ∀ x, w (algebraMap a.K (IntermediateField.adjoin a.K {z}) x) = a.toValuation5 x := by
  by_cases hz : IsAlgebraic a.K z
  · have := IntermediateField.isAlgebraic_adjoin_simple hz.isIntegral
    exact k.dual_auxiliary _ _ a.toValuation5
  · let t : IntermediateField.adjoin a.K {z} := ⟨z, IntermediateField.mem_adjoin_simple_self a.K z⟩
    have hind : AlgebraicIndependent a.K fun _ : Fin 1 => t :=
      algebraicIndependent_unique_type_iff.mpr fun h => hz (h.algHom (IntermediateField.adjoin a.K {z}).val)
    have htop : IntermediateField.adjoin a.K (Set.range fun _ : Fin 1 => t) = ⊤ := by
      rw [Set.range_const]
      exact (IntermediateField.lift_inj _ _).mp
        (by rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top])
    obtain ⟨w, hw⟩ := k.dual_imported_fact _ _ 1 _ a.toValuation5 hind htop
    refine ⟨w, fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · classical
      have := hw (MvPolynomial.C x)
      rw [MvPolynomial.aeval_C, MvPolynomial.support_C] at this
      simpa [hx] using this

theorem exists_extension_containing2 (k : CountingPrerequisites) (a : PartialExtension j u) (z : ℂ) : ∃ b, a ≤ b ∧ z ∈ b.K := by
  obtain ⟨w, hw⟩ := exists_adjoin_extension k a z
  let L := IntermediateField.adjoin a.K {z}
  have hAlgMapEq (y : ℂ) (hy : y ∈ a.K) : algebraMap L ℂ (algebraMap a.K L ⟨y, hy⟩) = y := rfl
  refine ⟨ofEmbedding j u (algebraMap L ℂ) w (fun x => ⟨_, hAlgMapEq _ (a.memK x)⟩) fun b x hb => ?_, ⟨fun y hy =>
    (algebraMap L ℂ).mem_fieldRange.mpr ⟨_, hAlgMapEq y hy⟩, fun y hy => ?_⟩,
    (algebraMap L ℂ).mem_fieldRange.mpr ⟨⟨z, IntermediateField.mem_adjoin_simple_self a.K z⟩, rfl⟩⟩
  · rw [(algebraMap L ℂ).injective (hb.trans (hAlgMapEq _ (a.memK x)).symm), hw, toValuation_apply, a.compEq2]
  · change a.f y = pushforwardValuation (algebraMap L ℂ) w (algebraMap L ℂ (algebraMap a.K L ⟨y, hy⟩))
    rw [pushforwardValuation_apply, hw, toValuation_apply]

end PartialExtension

end ValuationExtensionZorn

open ValuationExtensionZorn in
theorem valuation_extension_to_complex : CountingPrerequisites → ValuationExtendsToComplex := by
  intro k E _ j u
  have : Nonempty (PartialExtension j u) :=
    ⟨PartialExtension.ofEmbedding j u j u (fun x => ⟨x, rfl⟩) fun a x h => by rw [j.injective h]⟩
  obtain ⟨m, hm⟩ := zorn_le_nonempty (α := PartialExtension j u) fun c hc hNonzero =>
    ⟨PartialExtension.chainUpperBound c hc hNonzero, fun _ ha => PartialExtension.le_chainUpperBound c hc hNonzero ha⟩
  have hzMemK (z : ℂ) : z ∈ m.K := by
    obtain ⟨b, hmb, hz⟩ := PartialExtension.exists_extension_containing2 k m z
    exact (hm hmb).1 hz
  exact ⟨{ toFun := m.f
           map_zero' := m.mapZero3
           map_one' := m.mapOne2
           map_mul' := fun x y => m.mapMul x (hzMemK x) y (hzMemK y)
           map_add_le_max' := fun x y => m.mapAddLe x (hzMemK x) y (hzMemK y) }, m.compEq2⟩

end ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
