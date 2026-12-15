/- Reading edition
Proves that constraint atoms built from valid parameters satisfy coordinate bounds, and
computes reductions modulo m of the seven-coordinate height vectors attached to abc
triples.
-/

module

public import P.CoordinateModels.A.AbcCounterexampleFactorizationDepths

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.CoordinateModels
open EffectiveMixedShimuraModelForm

theorem one_nonempty : one2.Nonempty := ⟨0, by simp [one2]⟩

theorem everyAtom_up_of_int {A : Type} [IntCast A] {q : Constraint (CoordinateFamily A) → Prop}
    (hq : ∀ x : Constraint (CoordinateFamily ℤ), x.withinBounds → q (x.map fun z l => (z l : A)))
    {x : LatticeExpression (Constraint (CoordinateFamily ℤ))} (hx : x.everyAtom Constraint.withinBounds) : (up A x).everyAtom q := by
  induction x with
  | atom y => exact hq y hx
  | sup _ _ ihx ihy | inf _ _ ihx ihy => exact ⟨ihx hx.1, ihy hx.2⟩

namespace EstimateParameters
variable {k : EstimateParameters}

theorem ValidParams.tau_pos (hk : k.ValidParams) (l : Fin 7) : 0 < k.τ l := by
  fin_cases l <;> simp [EstimateParameters.τ, hk.alpha.1, one_half_pos.trans hk.exponent9.1]

theorem ValidParams.g2_pos (hk : k.ValidParams) : 0 < k.g₂ := hk.γ₂.1.trans_lt hk.γ₂.2

theorem tailConstraint_withinBounds {V : Type} {θ : ℝ} (hθ : 0 ≤ θ) : (Constraint.c tailWeights θ : Constraint V).withinBounds := by
  refine ⟨fun l => ?_, ⟨6, by norm_num [tailWeights]⟩, hθ⟩
  fin_cases l <;> simp [tailWeights]

theorem ValidParams.h_everyAtom_withinBounds (hk : k.ValidParams) {V : Type} : (k.h : LatticeExpression (Constraint V)).everyAtom Constraint.withinBounds :=
  tailConstraint_withinBounds hk.θ.le

theorem o_everyAtom_withinBounds {γ : ℝ} (hγ : 0 ≤ γ) : (o γ).everyAtom Constraint.withinBounds :=
  ⟨Finset.singleton_nonempty 6, hγ⟩

theorem ValidParams.a_everyAtom_withinBounds (hk : k.ValidParams) (v : Fin 3) (e : ℕ) : (k.a v e).everyAtom Constraint.withinBounds := by
  have h5 : 0 ≤ 5 * k.θ := by linarith [hk.θ]
  simp only [EstimateParameters.a, LatticeExpression.everyAtom_supList, List.mem_map]
  exact ⟨⟨one_nonempty, h5⟩, by rintro _ ⟨z, -, rfl⟩; exact ⟨one_nonempty, h5⟩⟩

theorem ValidParams.d_everyAtom_withinBounds (hk : k.ValidParams) (v : Fin 3) : (k.d v).everyAtom Constraint.withinBounds := by
  have h3 : 0 ≤ 3 * k.θ := by linarith [hk.θ]
  simp only [EstimateParameters.d, LatticeExpression.everyAtom_supList, List.mem_map]
  exact ⟨⟨Finset.univ_nonempty, h3⟩,
    by rintro _ ⟨z, -, rfl⟩; exact ⟨Finset.univ_nonempty, h3⟩⟩

theorem g_pos_of_mem_types {q : Fin 3 × ℕ} (hq : q ∈ k.types) : 0 < k.g q.2 :=
  (Finset.mem_filter.1 hq).2

theorem mem_types_of_bounds {v : Fin 3} {e : ℕ} (he : 1 ≤ e ∧ e ≤ k.r₀ ^ 2) (hg : 0 < k.g e) :
    (v, e) ∈ k.types :=
  Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_Icc.2 he⟩, hg⟩

theorem ValidParams.k1_everyAtom_withinBounds (hk : k.ValidParams) : k.k₁.everyAtom Constraint.withinBounds := by
  rw [EstimateParameters.k₁, LatticeExpression.everyAtom_supList]
  refine ⟨⟨hk.h_everyAtom_withinBounds, fun l => ?_, ⟨1, ?_⟩, hk.γ₁⟩, ?_⟩
  · fin_cases l <;> simp [w₁, hk.alpha.2, hk.exponent9.2]
  · simpa [w₁] using hk.exponent9.1.le
  · simp only [List.mem_map, Finset.mem_toList]
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨hk.a_everyAtom_withinBounds _ _, o_everyAtom_withinBounds (by linarith [g_pos_of_mem_types hq, hk.θ])⟩

theorem ValidParams.k2_everyAtom_withinBounds (hk : k.ValidParams) : k.k₂.everyAtom Constraint.withinBounds := by
  rw [EstimateParameters.k₂, LatticeExpression.everyAtom_supList]
  refine ⟨⟨hk.h_everyAtom_withinBounds, fun l => ?_, ⟨1, ?_⟩, hk.γ₂.1⟩, ?_⟩
  · fin_cases l <;> simp [w₂, hk.alpha.2, hk.exponent9.2]
  · simpa [w₂] using hk.exponent9.1.le
  · simp only [List.mem_map]
    rintro _ ⟨v, -, rfl⟩
    exact ⟨⟨hk.k1_everyAtom_withinBounds, hk.d_everyAtom_withinBounds v⟩, o_everyAtom_withinBounds (by linarith [hk.g2_pos, hk.θ])⟩

theorem ValidParams.up_everyAtom_admissible (hk : k.ValidParams) (R : GrowthScale) {x : LatticeExpression (Constraint (CoordinateFamily ℤ))}
    (hx : x.everyAtom Constraint.withinBounds) : (up IntegerSequence x).everyAtom fun y => y.withinBounds ∧ y.IsAdmissibleExtension R k.τ := by
  refine everyAtom_up_of_int (fun y hy => ?_) hx
  cases y <;> exact ⟨hy, by first | exact admissible_of_int_coords R hk.tau_pos _ | trivial⟩

end EstimateParameters

section Points
variable (a b u u' : ℕ → ℕ) {l : Fin 7}

theorem z1_eq_factorCoords_low (h4 : (l : ℕ) < 4) : z₁ a b l = alternatingTailWittFamily a b u u' l := by
  fin_cases l <;> simp_all [z₁, alternatingTailWittFamily]

theorem z2_eq_augmentedCoords_low (h4 : (l : ℕ) < 4) : z₂ a b l = repeatedPairWittFamily a b u l := by
  fin_cases l <;> simp_all [z₂, repeatedPairWittFamily]

theorem augmentedCoords_eq_z1_on_support (hl : l ∈ one2) (h4 : (l : ℕ) < 4) : repeatedPairWittFamily a b u l = z₁ a b l := by
  fin_cases l <;> simp_all [one2, repeatedPairWittFamily, z₁]

end Points

theorem up_map_reduce_eq (i m : ℕ) (x : LatticeExpression (Constraint (CoordinateFamily ℤ))) :
    (up IntegerSequence x).map (Constraint.map (upper_companion i m)) = up (ZMod m) x := by
  induction x with
  | atom y => cases y <;> rfl
  | sup x y hx hy => exact congrArg₂ LatticeExpression.sup hx hy
  | inf x y hx hy => exact congrArg₂ LatticeExpression.inf hx hy

section NatSequences
variable (i m : ℕ) (a b : ℕ → ℕ)

theorem reduce_z2 : upper_companion i m (z₂ a b) = ![(a i : ZMod m), b i, a i, b i, 0, 0, 0] := by
  funext l; fin_cases l <;> simp [upper_companion, z₂]

theorem reduce_factorCoords (u u' : ℕ → ℕ) :
    upper_companion i m (alternatingTailWittFamily a b u u') = ![(a i : ZMod m), b i, 0, 0, u i, u' i, u i] := by
  funext l; fin_cases l <;> simp [upper_companion, alternatingTailWittFamily]

theorem reduce_augmentedCoords (u : ℕ → ℕ) :
    upper_companion i m (repeatedPairWittFamily a b u) = ![(a i : ZMod m), b i, a i, b i, 0, 0, u i] := by
  funext l; fin_cases l <;> simp [upper_companion, repeatedPairWittFamily]

variable {a b} {c : ℕ → ℕ}

theorem reduce_factorCoords_eq_sig (hc : a i + b i = c i) {v : Fin 3} {e : ℕ} {u u' : ℕ → ℕ}
    (hWitness : ![a, b, c] v i = u i ^ e * u' i) :
    upper_companion i m (alternatingTailWittFamily a b u u') = sig v e ![![(b i : ZMod m), a i, b i] v, u i, u' i] := by
  have hc' : (a i : ZMod m) + b i = c i := by rw [← Nat.cast_add, hc]
  have hv' : ((![a, b, c] v i : ℕ) : ZMod m) = (u i : ZMod m) ^ e * u' i := by
    rw [hWitness]; push_cast; ring
  rw [reduce_factorCoords]
  funext l
  fin_cases v <;> fin_cases l <;> simp [sig] at hv' ⊢ <;>
    first | linear_combination hv' | linear_combination hc' + hv'

theorem reduce_augmentedCoords_eq (hc : a i + b i = c i) (v : Fin 3) :
    upper_companion i m (repeatedPairWittFamily a b (![a, b, c] v)) = pairSignature v ![(a i : ZMod m), b i] := by
  rw [reduce_augmentedCoords]
  funext l
  fin_cases v <;> fin_cases l <;> simp [pairSignature, ← hc]

end NatSequences

end AuxiliaryTheory.CoordinateModels
