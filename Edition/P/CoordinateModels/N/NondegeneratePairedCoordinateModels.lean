/- Reading edition
Uniformity survives reduction modulo smaller prime powers, taking the first coordinate
after shearing, and taking the second coordinate. A common renaming realizes the
reduced pairs on disjoint coordinates. An entry equal to 1 gives primitivity.
-/

module
public import P.CoordinateModels.C.CoordinateRandomVariablesOfBlocks
import P.Auxiliary.U.UniformResiduesAndCoordinateStabilizers

@[expose] public section
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open PrimeCoordinates
variable {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ × Bool → SampleDomain → ZMod (p ^ n)}

theorem uniform_coord_reduction {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 fun ω α => E α ω) {k : τ → ℕ} (hk : ∀ α, k α ≤ n) : Uniform2 fun ω α => reduce2 p (k α) (E α ω) := by
  let c := fun α => ZMod.castHom (pow_dvd_pow p (hk α)) (ZMod (p ^ k α))
  have := hE.comp (uniform_fibers_surjective_add_hom
    (AddMonoidHom.pi fun α => (c α).toAddMonoidHom.comp (Pi.evalAddMonoidHom (fun _ : τ => ZMod (p ^ n)) α))
    (Function.Surjective.piMap fun α => ZMod.castHom_surjective (pow_dvd_pow p (hk α))))
  simp only [reduce_eq_castHom (hk _)]
  exact this

theorem uniform_sheared_pair_first (hE : Uniform2 fun ω α => E α ω) (β : σ) (y : ZMod (p ^ n)) :
    Uniform2 fun ω (_ : Unit) => (E (β, false) + y • E (β, true)) ω := by
  let ev := fun α => Pi.evalAddMonoidHom (fun _ : σ × Bool => ZMod (p ^ n)) α
  refine hE.comp (uniform_fibers_surjective_add_hom (AddMonoidHom.pi fun _ : Unit => ev (β, false) + y • ev (β, true)) fun c => ?_)
  exact ⟨Pi.single (β, false) (c ()), funext fun _ => by simp [ev]⟩

theorem uniform_pair_second (hE : Uniform2 fun ω α => E α ω) (β : σ) : Uniform2 fun ω (_ : Unit) => E (β, true) ω :=
  hE.comp (uniform_fibers_surjective_add_hom (AddMonoidHom.pi fun _ : Unit => Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) (β, true))
    fun c => ⟨fun _ => c (), rfl⟩)

theorem exists_injective_variable_code {j : σ → ℕ} (hj : ∀ β, j β < n) (hE : Uniform2 fun ω α => E α ω) :
    ∃ (ι : σ → ℕ ↪ ℕ) (g : RenamingGroup), (∀ β β' l l', ι β l = ι β' l' → β = β') ∧
      ∀ β b, rename2 g (coord2 (p ^ (j β + 1)) (ι β (Bool.toNat b))) = reduce2 p (j β + 1) ∘ E (β, b) := by
  let c : σ ↪ ℕ := (Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding
  let ι : σ → ℕ ↪ ℕ := fun β => ⟨Nat.pair (c β), fun _ _ e => (Nat.pair_eq_pair.1 e).2⟩
  have sep : ∀ β β' l l', ι β l = ι β' l' → β = β' := fun _ _ _ _ e => c.injective (Nat.pair_eq_pair.1 e).1
  let idx : σ × Bool ↪ ℕ := ⟨fun α => ι α.1 α.2.toNat, fun α α' e => by
    obtain ⟨e₁, e₂⟩ := Nat.pair_eq_pair.1 e
    exact Prod.ext (c.injective e₁) (by revert e₂; cases α.2 <;> cases α'.2 <;> simp)⟩
  have names := GrowthScaleModels.BoxDistributions.uniform_coords_of_embedding (fun α : σ × Bool => p ^ (j α.1 + 1))
    (fun _ => Nat.one_lt_pow (Nat.succ_ne_zero _) (Fact.out : p.Prime).one_lt) idx
  have hReducedUniform := uniform_coord_reduction hE (k := fun α => j α.1 + 1) fun α => hj α.1
  obtain ⟨g, hg⟩ := conj' names.1 hReducedUniform.1 (Locality.same_law_of_uniform names hReducedUniform)
  exact ⟨ι, g, sep, fun β b => funext fun ω => congrFun (congrFun hg ω) (β, b)⟩

omit [Fact p.Prime] in
theorem disjoint_initialCoordSet_of_avoids {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') (q q' d d' : ℕ) :
    Disjoint (initialCoordSet q ι d) (initialCoordSet q' ι' d') := by
  refine Finset.disjoint_left.2 fun x hx hx' => ?_
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨l', -, e⟩ := Finset.mem_image.1 hx'
  exact h l l' (congrArg Prod.snd e).symm

variable {m : ℕ}
theorem isPrimitive2_of_coord_eq_one {a : LevelVector p m} {l : ℕ} (h : a l = 1) : IsPrimitive2 a := by
  refine isPrimitive_iff.2 fun e => (isUnit_iff_digit_zero_ne_zero (a l)).1 (h ▸ isUnit_one) ?_
  exact DFunLike.congr_fun e l

theorem isPrimitive2_zero_add_smul_one (y : ZMod (p ^ (m + 1))) : IsPrimitive2 (basisVector 0 + y • basisVector 1 : LevelVector p m) :=
  isPrimitive2_of_coord_eq_one (l := 0) (by simp)
theorem isPrimitive2_basisVector_one : IsPrimitive2 (basisVector 1 : LevelVector p m) := isPrimitive2_of_coord_eq_one (l := 1) (by simp)

end AuxiliaryTheory.CoordinateModels
