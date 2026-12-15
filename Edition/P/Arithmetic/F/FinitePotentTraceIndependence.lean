/- Reading edition
Shows the trace of an operator restricted to nested invariant subspaces is unchanged when
some power maps the larger into the smaller, proving the finite-potent trace is well
defined.
-/

import P.Arithmetic.A.AdelicRiemannRochRoadmap

namespace ArithmeticCore.ValuedFunctionFields

open scoped Classical

private theorem pow_maps_invariant {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (φ : V →ₗ[k] V) {B : Submodule k V} (hB : ∀ v ∈ B, φ v ∈ B) (N : ℕ) :
    ∀ v ∈ B, (φ ^ N) v ∈ B := by
  induction N with
  | zero => exact fun v hWitness => by simpa using hWitness
  | succ N ih =>
    intro v hWitness
    rw [pow_succ', Module.End.mul_apply]
    exact hB _ (ih v hWitness)

private theorem trace_restrict_eq_of_maps_into {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (φ : V →ₗ[k] V) {A B : Submodule k V} [FiniteDimensional k A] (hBA : B ≤ A)
    (hA : ∀ v ∈ A, φ v ∈ A) (hB : ∀ v ∈ B, φ v ∈ B) (hAB : ∀ v ∈ A, φ v ∈ B) :
    LinearMap.trace k B (φ.restrict hB) = LinearMap.trace k A (φ.restrict hA) := by
  have : FiniteDimensional k B := Submodule.finiteDimensional_of_le hBA
  have hf : ∀ x : A, φ.restrict hA x ∈ B.comap A.subtype := fun x => hAB x x.2
  rw [← LinearMap.trace_restrict_eq_of_forall_mem _ (φ.restrict hA) hf,
    ← LinearMap.trace_conj' _ (Submodule.comapSubtypeEquivOfLe hBA)]
  congr 1

private theorem trace_restrict_eq_of_pow_maps_into {k V : Type} [Field k] [AddCommGroup V]
    [Module k V] (φ : V →ₗ[k] V) (N : ℕ) :
    ∀ {A B : Submodule k V} [FiniteDimensional k A], B ≤ A →
      ∀ (hA : ∀ v ∈ A, φ v ∈ A) (hB : ∀ v ∈ B, φ v ∈ B), (∀ v ∈ A, (φ ^ N) v ∈ B) →
      LinearMap.trace k B (φ.restrict hB) = LinearMap.trace k A (φ.restrict hA) := by
  induction N with
  | zero =>
    intro A B _ hBA hA hB hAB
    have hAB' : A = B := le_antisymm (fun v hWitness => by simpa using hAB v hWitness) hBA
    subst hAB'
    rfl
  | succ N ih =>
    intro A B _ hBA hA hB hAB
    let C : Submodule k V := B ⊔ A.map φ
    have hCA : C ≤ A := sup_le hBA (by
      rintro _ ⟨v, hWitness, rfl⟩
      exact hA v hWitness)
    have hBC : B ≤ C := le_sup_left
    have hC : ∀ v ∈ C, φ v ∈ C := fun v hWitness => Submodule.mem_sup_right ⟨v, hCA hWitness, rfl⟩
    have hAC : ∀ v ∈ A, φ v ∈ C := fun v hWitness => Submodule.mem_sup_right ⟨v, hWitness, rfl⟩
    have : FiniteDimensional k C := Submodule.finiteDimensional_of_le hCA
    have hCB : ∀ v ∈ C, (φ ^ N) v ∈ B := by
      intro v hWitness
      obtain ⟨b, hb, _, ⟨a, ha, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hWitness
      rw [map_add]
      refine B.add_mem (pow_maps_invariant φ hB N b hb) ?_
      rw [← Module.End.mul_apply, ← pow_succ]
      exact hAB a ha
    rw [ih hBC hC hB hCB, trace_restrict_eq_of_maps_into φ hCA hA hC hAC]

theorem finitePotent_trace_well_defined : PlaceStructureHypothesis := by
  intro k V _ _ _ φ W n h hW hn
  have hR : ∀ m, ∀ v ∈ LinearMap.range (φ ^ m), φ v ∈ LinearMap.range (φ ^ m) := by
    rintro m _ ⟨y, rfl⟩
    exact ⟨φ y, by rw [← Module.End.mul_apply, ← pow_succ, pow_succ', Module.End.mul_apply]⟩
  have hRangeLeW : LinearMap.range (φ ^ n) ≤ W := by
    rintro _ ⟨y, rfl⟩
    exact hn y
  have hfin : IsFinitePotent φ := ⟨n, Submodule.finiteDimensional_of_le hRangeLeW⟩
  refine ⟨hfin, ?_⟩
  simp only [potentTrace, hfin, ↓reduceDIte]
  have : FiniteDimensional k (LinearMap.range (φ ^ Nat.find hfin)) := Nat.find_spec hfin
  have hB : ∀ v ∈ W ⊓ LinearMap.range (φ ^ Nat.find hfin),
      φ v ∈ W ⊓ LinearMap.range (φ ^ Nat.find hfin) :=
    fun v hWitness => ⟨h v hWitness.1, hR _ v hWitness.2⟩
  have hRangeStable : ∀ v ∈ LinearMap.range (φ ^ Nat.find hfin),
      (φ ^ n) v ∈ W ⊓ LinearMap.range (φ ^ Nat.find hfin) := by
    rintro _ ⟨y, rfl⟩
    refine ⟨hn _, (φ ^ n) y, ?_⟩
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_add, ← pow_add, add_comm]
  have hMapsInter : ∀ v ∈ W, (φ ^ Nat.find hfin) v ∈ W ⊓ LinearMap.range (φ ^ Nat.find hfin) :=
    fun v hWitness => ⟨pow_maps_invariant φ h _ v hWitness, v, rfl⟩
  rw [← trace_restrict_eq_of_pow_maps_into φ n inf_le_right (hR _) hB hRangeStable,
    trace_restrict_eq_of_pow_maps_into φ _ inf_le_left h hB hMapsInter]

end ArithmeticCore.ValuedFunctionFields
