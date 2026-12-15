/- Reading edition
Proves that digit truncations and linear combinations of nondegenerate random vectors stay
nondegenerate, finds disjoint index embeddings realizing given vectors, and shows vectors
with a unit coordinate are primitive.
-/

module
public import P.CoordinateModels.R.RestrictedCoordinateFormsPart2
import P.Auxiliary.C.CoprimeResidueCouplings

@[expose] public section
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open PrimeCoordinates
variable {p n : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ]
  {E : σ × Bool → SampleDomain → ZMod (p ^ n)}

theorem nondegenerate_coord_reduction {τ : Type} [Fintype τ] [DecidableEq τ] {E : τ → SampleDomain → ZMod (p ^ n)}
    (hE : Uniform2 fun ω α => E α ω) {k : τ → ℕ} (hk : ∀ α, k α ≤ n) :
    Uniform2 fun ω α => reduce2 p (k α) (E α ω) :=
  hE.comp <| uniform_fibers_surjective_add_hom (AddMonoidHom.mk' (fun (x : τ → ZMod (p ^ n)) α => reduce2 p (k α) (x α))
    fun _ _ => funext fun α => reduce_add (hk α) _ _) fun c => ⟨fun α => (c α).val, funext fun α => by
      simp [reduce_eq_castHom (hk α)]⟩

theorem nondegenerate_sheared_pair_first (hE : Uniform2 fun ω α => E α ω) (β : σ) (y : ZMod (p ^ n)) :
    Uniform2 fun ω (_ : Unit) => (E (β, false) + y • E (β, true)) ω :=
  hE.comp <| uniform_fibers_surjective_add_hom (AddMonoidHom.mk'
    (fun (x : σ × Bool → ZMod (p ^ n)) (_ : Unit) => x (β, false) + y • x (β, true))
    fun _ _ => funext fun _ => by simp only [Pi.add_apply, smul_add]; abel)
    fun c => ⟨Pi.single (β, false) (c ()), funext fun _ => by simp⟩

theorem nondegenerate_pair_second (hE : Uniform2 fun ω α => E α ω) (β : σ) : Uniform2 fun ω (_ : Unit) => E (β, true) ω :=
  ((nondegenerate_family_iff.1 hE).1 (β, true)).comp (uniform_fibers_equiv (Equiv.funUnique Unit _).symm)

theorem exists_injective_variable_code {j : σ → ℕ} (hj : ∀ β, j β < n) (hE : Uniform2 fun ω α => E α ω) :
    ∃ (ι : σ → ℕ ↪ ℕ) (g : RenamingGroup), (∀ β β' l l', ι β l = ι β' l' → β = β') ∧
      ∀ β b, rename2 g (coord2 (p ^ (j β + 1)) (ι β (Bool.toNat b))) = reduce2 p (j β + 1) ∘ E (β, b) := by
  let c := Fintype.equivFin σ
  have hc : ∀ {β β'}, (c β : ℕ) = c β' → β = β' := fun h => c.injective (Fin.ext h)
  let ι : σ → ℕ ↪ ℕ := fun β => ⟨Nat.pair (c β), fun _ _ h => (Nat.pair_eq_pair.1 h).2⟩
  let idx : σ × Bool ↪ ℕ := ⟨fun α => ι α.1 α.2.toNat, fun ⟨_, b⟩ ⟨_, b'⟩ h => by
    obtain ⟨h₁, h₂⟩ := Nat.pair_eq_pair.1 h; cases hc h₁; cases b <;> cases b' <;> simp_all⟩
  have names := EffectiveMixedShimuraModelForm.Encoding2.nondegenerate_coords_of_embedding (fun α : σ × Bool => p ^ (j α.1 + 1))
    (fun _ => (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)) idx
  have hEstimate := nondegenerate_coord_reduction hE (k := fun α => j α.1 + 1) fun α => hj α.1
  obtain ⟨g, hg⟩ := conj' names.1 hEstimate.1 (Locality.same_law_of_nondegenerate names hEstimate)
  exact ⟨ι, g, fun _ _ _ _ h => hc (Nat.pair_eq_pair.1 h).1,
    fun β b => funext fun ω => congrFun (congrFun hg ω) (β, b)⟩

omit [Fact p.Prime] in
theorem disjoint_initialCoordSet_of_avoids {ι ι' : ℕ ↪ ℕ} (h : ∀ l l', ι l ≠ ι' l') (q q' d d' : ℕ) :
    Disjoint (initialCoordSet q ι d) (initialCoordSet q' ι' d') :=
  Finset.disjoint_left.2 fun _ hx hx' => by
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨l', -, e⟩ := Finset.mem_image.1 hx'
    exact h l l' (congrArg Prod.snd e).symm

variable {m : ℕ}
theorem basis_image_of_coord_eq_one {a : LevelVector p m} {l : ℕ} (h : a l = 1) : IsPrimitive2 a :=
  isPrimitive_iff.2 fun zero => by
    have := DFunLike.congr_fun zero l
    simp [reduceCoeffs, h, slotCompression, ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (Nat.one_lt_pow m.succ_ne_zero (Fact.out : p.Prime).one_lt)] at this

theorem basis_image_zero_add_smul_one (y : ZMod (p ^ (m + 1))) : IsPrimitive2 (basisVector 0 + y • basisVector 1 : LevelVector p m) :=
  basis_image_of_coord_eq_one (l := 0) (by simp [basisVector])

theorem basis_image_one_vector : IsPrimitive2 (basisVector 1 : LevelVector p m) :=
  basis_image_of_coord_eq_one (l := 1) (by simp [basisVector])

end AuxiliaryTheory.CoordinateModels
