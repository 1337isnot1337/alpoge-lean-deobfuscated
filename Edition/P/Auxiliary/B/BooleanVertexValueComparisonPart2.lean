/- Reading edition
Compares relation values of value contexts using the boolean vertex set and the set of all
vertices except the true vertex. The bounds involve logarithms of lower and upper fiber
sizes.
-/

module

public import P.Auxiliary.R.RelationFamilyValueContextPart2

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PartitionTensorValues
variable {ρ κ Ω Ω' : Type} {E : Finset ℝ}

def booleanVertices (E : Finset ℝ) : Finset (SchemeVertex E) := {.inl false, .inl true}

def base_proof (E : Finset ℝ) : Finset (SchemeVertex E) := univ.erase (.inl true)

theorem false_mem_boolean_vertices : .inl false ∈ booleanVertices E := by simp [booleanVertices]

theorem false_mem_nontrue_vertices : .inl false ∈ base_proof E := by simp [base_proof]

theorem vertex_mem_boolean_iff_none {q : Option (κ × E)} : relationVertex q ∈ booleanVertices E ↔ q = none := by
  cases q <;> simp [booleanVertices, relationVertex]

theorem vertex_mem_nontrue_iff_ne_none {q : Option (κ × E)} : relationVertex q ∈ base_proof E ↔ q ≠ none := by
  cases q <;> simp [base_proof, relationVertex]

namespace ValueContext
variable (C : ValueContext ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Fintype Ω'] [Nonempty Ω] [Nonempty Ω']
  {R : RelationFamily κ E Ω} {R' : RelationFamily κ E Ω'} {m : ℕ} (τ : Fin m → Ω → Ω')
  (hτ : ∀ c q a b, R' q (τ c a) (τ c b) ↔ R q a b) (ht : ∀ a b, R none a b → a = b)
  (ht' : ∀ a b, R' none a b → a = b)

include hτ ht' in
open Classical in
theorem value_le_of_multiplicity_lower_bound {lo : ℕ} (h0 : 0 < lo) (hlo : ∀ x, lo ≤ #{c | ∃ ω, τ c ω = x}) (β : κ → ℝ) :
    (C.relationValue R' fun i => β i + C.φ.g (booleanVertices E) * Real.log lo) ≤
      C.relationValue R fun i => β i + C.φ.g univ * Real.log m := by
  obtain ⟨c₀, -⟩ := card_pos.1 (h0.trans_le (hlo (Classical.arbitrary Ω')))
  have : Nonempty (Fin m) := ⟨c₀⟩
  have : Nonempty (Fin lo) := ⟨⟨0, h0⟩⟩
  have num x : Fin lo ↪ {c // ∃ ω, τ c ω = x} :=
    (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_subtype] using hlo x)).some
  choose f hf using fun x k => (num x k).2
  let e (a : Ω' × Fin lo) : Ω × Fin m := (f a.1 a.2, num a.1 a.2)
  have key q a b (h : extendRelations R univ (Fin m) q (e a) (e b)) : extendRelations R' (booleanVertices E) (Fin lo) q a b := by
    obtain ⟨x, k⟩ := a
    obtain ⟨y, l⟩ := b
    obtain ⟨hR, hc'⟩ := extend_relations_iff.1 h
    have hc : ((num x k : _) : Fin m) = num y l := hc' (mem_univ _)
    have h1 := (hτ (num x k) q (f x k) (f y l)).2 hR
    rw [hf, hc, hf] at h1
    refine ⟨h1, fun hq => ?_⟩
    obtain rfl := vertex_mem_boolean_iff_none.1 hq
    obtain rfl := ht' _ _ h1
    exact (num x).injective (Subtype.ext hc)
  have inj : Function.Injective e := fun a b h => by
    obtain ⟨h1, h2⟩ := key none a b (by rw [h])
    exact Prod.ext (ht' _ _ h1) (h2 (vertex_mem_boolean_iff_none.2 rfl))
  have h := C.relation_value_le_of_injection e inj key β
  rwa [C.relation_value_extend _ false_mem_boolean_vertices, C.relation_value_extend _ (mem_univ _), Fintype.card_fin, Fintype.card_fin] at h

include hτ ht ht' in
open Classical in
theorem value_le_of_multiplicity_upper_bound [Nonempty (Fin m)] {hi : ℕ} (hhi : ∀ x, #{c | ∃ ω, τ c ω = x} ≤ hi) (β : κ → ℝ) :
    (C.relationValue R fun i => β i + C.φ.g (booleanVertices E) * Real.log m) ≤
      C.relationValue R' fun i => β i + C.φ.g (base_proof E) * Real.log m + C.φ.g (booleanVertices E) * Real.log hi := by
  obtain ⟨c₀⟩ := ‹Nonempty (Fin m)›
  obtain ⟨basePoint⟩ := ‹Nonempty Ω›
  have : Nonempty (Fin hi) :=
    ⟨⟨0, (card_pos.2 ⟨c₀, mem_filter.2 ⟨mem_univ _, basePoint, rfl⟩⟩).trans_le (hhi _)⟩⟩
  have num x : {c // ∃ ω, τ c ω = x} ↪ Fin hi :=
    (Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_subtype] using hhi x)).some
  have hnum x y (s : {c // ∃ ω, τ c ω = x}) (t : {c // ∃ ω, τ c ω = y}) (hxy : x = y)
      (h : num x s = num y t) : s.1 = t.1 := by
    subst hxy
    rw [(num x).injective h]
  let e (a : Ω × Fin m) : (Ω' × Fin hi) × Fin m := ((τ a.2 a.1, num _ ⟨a.2, a.1, rfl⟩), a.2)
  have key q a b (h : extendRelations (extendRelations R' (booleanVertices E) (Fin hi)) (base_proof E) (Fin m) q (e a) (e b)) :
      extendRelations R (booleanVertices E) (Fin m) q a b := by
    obtain ⟨ω, c⟩ := a
    obtain ⟨ω', c'⟩ := b
    obtain ⟨h12, h3⟩ := extend_relations_iff.1 h
    obtain ⟨h1, h2⟩ := extend_relations_iff.1 h12
    obtain rfl : c = c' := by
      by_cases hq : q = none
      · subst hq
        exact hnum _ _ ⟨c, ω, rfl⟩ ⟨c', ω', rfl⟩ (ht' _ _ h1) (h2 (vertex_mem_boolean_iff_none.2 rfl))
      · exact h3 (vertex_mem_nontrue_iff_ne_none.2 hq)
    exact ⟨(hτ c q ω ω').1 h1, fun _ => rfl⟩
  have inj : Function.Injective e := fun a b h => by
    obtain ⟨h1, h2⟩ := key none a b (by rw [h])
    exact Prod.ext (ht _ _ h1) (h2 (vertex_mem_boolean_iff_none.2 rfl))
  have h := C.relation_value_le_of_injection e inj key β
  rwa [C.relation_value_extend _ false_mem_boolean_vertices, C.relation_value_extend _ false_mem_nontrue_vertices, C.relation_value_extend _ false_mem_boolean_vertices, Fintype.card_fin,
    Fintype.card_fin] at h

end ValueContext
end AuxiliaryTheory.PlanarValuation.PartitionTensorValues
