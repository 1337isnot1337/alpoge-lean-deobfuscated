/- Reading edition
Generates finite lattice families by iterated meets, joins and infima, shows they stay
inside closed families, and confines step values of folded sums to these generated sets.
-/

module
public import P.AuxiliaryBounds.F.FixedSubspaceAtomicDecomposition
import P.Auxiliary.F.FiltrationSupportAndDensity
import P.Auxiliary.F.FiltrationConeAndOppositePairs
import P.Auxiliary.F.FiltrationConstructionsAndMaps
import P.Auxiliary.G.GeneratedFamilyFiniteLatticeClosure
import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace LatticeGeneration

variable {X : Type*} [CompleteValuedLattice X]

def gen (C : Set X) : ℕ → Set X
  | 0 => {⊤, ⊥}
  | n + 1 => sInf '' 𝒫 (sSup '' 𝒫 Set.image2 (· ⊓ ·) C (gen C n))

theorem gen_finite {C : Set X} (hC : C.Finite) : ∀ n, (gen C n).Finite
  | 0 => ((Set.finite_singleton _).insert _)
  | n + 1 => (((hC.image2 _ (gen_finite hC n)).powerset.image _).powerset.image _)

theorem gen_subset_of_closed {𝒟 C : Set X} (hCf : C.Finite) (hC : C ⊆ 𝒟) (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟)
    (inf : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊓ b ∈ 𝒟) (sup : ∀ s : Set X, s.Finite → s ⊆ 𝒟 → sSup s ∈ 𝒟)
    (hInfClosed : ∀ s : Set X, s.Finite → s ⊆ 𝒟 → sInf s ∈ 𝒟) : ∀ n, gen C n ⊆ 𝒟
  | 0 => by
    rintro _ (rfl | rfl)
    · exact top
    · exact bot
  | n + 1 => by
    have h2 : Set.image2 (· ⊓ ·) C (gen C n) ⊆ 𝒟 := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact inf a (hC ha) b (gen_subset_of_closed hCf hC top bot inf sup hInfClosed n hb)
    have f2 := hCf.image2 (· ⊓ ·) (gen_finite hCf n)
    have h1 : sSup '' 𝒫 Set.image2 (· ⊓ ·) C (gen C n) ⊆ 𝒟 := by
      rintro _ ⟨t, ht, rfl⟩
      exact sup t (f2.subset ht) (fun x hx => h2 (ht hx))
    have f1 := f2.powerset.image sSup
    rintro _ ⟨s, hs, rfl⟩
    exact hInfClosed s (f1.subset hs) (fun x hx => h1 (hs hx))

theorem foldr_step_mem_gen {C : Set X} :
    ∀ (l : List (Filtration2 X)), (∀ x ∈ l, Set.range x.step ⊆ C) → ∀ a : ℝ,
      (l.foldr (· ⊞₂ ·) 0).step a ∈ gen C l.length
  | [], _, a => by
    rw [List.foldr_nil, Filtration2.zero_step]
    split_ifs <;> simp [gen]
  | x :: l, hl, a => by
    have ih := foldr_step_mem_gen l (fun y hy => hl y (List.mem_cons_of_mem x hy))
    have hr : Set.range (l.foldr (· ⊞₂ ·) 0).step ⊆ gen C l.length := by
      rintro _ ⟨b, rfl⟩
      exact ih b
    have hx : Set.range x.step ⊆ C := hl x List.mem_cons_self
    have hm := Filtration2.merge_step_mem_lattice_closure x (l.foldr (· ⊞₂ ·) 0) a
    rw [List.foldr_cons, List.length_cons]
    exact Set.image_mono (Set.powerset_mono.2 (Set.image_mono (Set.powerset_mono.2
      (Set.image2_subset hx hr)))) hm

theorem range_smul_indicator_step_subset (c : ℝ≥0) (S : X) :
    Set.range (c • Filtration2.indicator2 S).step ⊆ insert ⊤ (insert ⊥ {S}) := by
  rintro _ ⟨b, rfl⟩
  by_cases hc : c = 0
  · rw [hc, Filtration2.smul_eq_actOn, Filtration2.scale_zero, ← Filtration2.zero_eq_mk2, Filtration2.zero_step]
    split_ifs <;> simp
  · rw [Filtration2.smul_step_of_ne_zero hc, Filtration2.step_indicator]
    split_ifs <;> simp

end LatticeGeneration

namespace StepValues
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem exists_finset_generated_indicator_sum_steps {k : ℕ} (T : Fin k → h.W.M.Sub Unit) (hT : ∀ j, h.W.Generated (T j)) :
    ∃ F : Finset (h.W.M.Sub Unit), (∀ U ∈ F, h.W.Generated U) ∧
      ∀ (c : Fin k → ℝ≥0) (a : ℝ), (coneSum Finset.univ fun j => c j • Filtration2.indicator2 (T j)).step a ∈ F := by
  classical
  set C : Set (h.W.M.Sub Unit) := insert ⊤ (insert ⊥ (Set.range T)) with hCEq
  have hCf : C.Finite := ((Set.finite_range T).insert _).insert _
  have top : h.W.Generated (⊤ : h.W.M.Sub Unit) := SubmoduleModel.Generated.gen h.W.top_mem_basicSubs
  have hsub : LatticeGeneration.gen C k ⊆ {U | h.W.Generated U} := by
    refine LatticeGeneration.gen_subset_of_closed hCf ?_ top (SubmoduleModel.Generated.bot Unit)
      (fun _ ha _ hb => SubmoduleModel.Generated.inf ha hb) (fun s hs hs' => FiniteRankModel.generated_sSup hs hs')
      (fun s hs hs' => FiniteRankModel.generated_sInf hs hs') k
    rintro _ (rfl | rfl | ⟨j, rfl⟩)
    · exact top
    · exact SubmoduleModel.Generated.bot Unit
    · exact hT j
  refine ⟨(LatticeGeneration.gen_finite hCf k).toFinset, fun U hU => hsub ((Set.Finite.mem_toFinset _).1 hU),
    fun c a => ?_⟩
  rw [Set.Finite.mem_toFinset]
  have hl : ∀ x ∈ (Finset.univ.toList.map fun j => c j • Filtration2.indicator2 (T j)), Set.range x.step ⊆ C := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    refine (LatticeGeneration.range_smul_indicator_step_subset (c j) (T j)).trans ?_
    rintro _ (rfl | rfl | rfl)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have key := LatticeGeneration.foldr_step_mem_gen _ hl a
  have hlen : (Finset.univ.toList.map fun j => c j • Filtration2.indicator2 (T j)).length = k := by simp
  rw [hlen] at key
  exact key

end StepValues

end ZeroEstimates.Field
