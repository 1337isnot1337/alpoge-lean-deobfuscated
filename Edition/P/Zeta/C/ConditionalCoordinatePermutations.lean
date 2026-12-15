/- Reading edition
Constructs permutations of points by replacing finite coordinate blocks or permuting
individual coordinates according to outside data and proves criteria for finite renaming
support.
-/

module
public import P.PrimeCoordinates.F.FixedPointProjectionsInConeGeometry

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ZetaTheory.TransferCertificate.RenamingCommutators
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

abbrev BlockValues (I : Finset CoordSlot) : Type := (n : I) → Fin (SizedIndex.size (n : CoordSlot))

theorem agree_off_iff {S : Finset CoordSlot} {ω ω' : SampleDomain} : (agreeOff S) ω ω' ↔ ∀ n ∉ S, ω n = ω' n := by
  constructor
  · intro h n hn
    exact congrFun (show (fun m : {m // m ∉ S} => ω m) = fun m : {m // m ∉ S} => ω' m from h) ⟨n, hn⟩
  · intro h
    show (fun m : {m // m ∉ S} => ω m) = fun m : {m // m ∉ S} => ω' m
    funext m
    exact h m.1 m.2

theorem agree_on_iff {S : Finset CoordSlot} {ω ω' : SampleDomain} : (agreeOn S) ω ω' ↔ ∀ n ∈ S, ω n = ω' n := by
  constructor
  · intro h n hn
    exact congrFun (show (fun m : S => ω m) = fun m : S => ω' m from h) ⟨n, hn⟩
  · intro h
    show (fun m : S => ω m) = fun m : S => ω' m
    funext m
    exact h m.1 m.2

theorem renaming_of_coordinate_conditions {g : Equiv.Perm SampleDomain} {S : Finset CoordSlot} (h₁ : ∀ ω, ∀ n ∉ S, g ω n = ω n)
    (h₂ : ∀ ω ω', (∀ n ∈ S, ω n = ω' n) → ∀ n ∈ S, g ω n = g ω' n) : Renaming g S :=
  ⟨fun ω => agree_off_iff.2 (h₁ ω), fun ω ω' h => agree_on_iff.2 (h₂ ω ω' (agree_on_iff.1 h))⟩

def replaceOn (I : Finset CoordSlot) (ω : SampleDomain) (x : BlockValues I) : SampleDomain := fun n => if h : n ∈ I then x ⟨n, h⟩ else ω n

theorem replace_block_restrict (I : Finset CoordSlot) (ω : SampleDomain) : replaceOn I ω (restrictTo I ω) = ω := by
  funext n
  unfold replaceOn restrictTo
  split_ifs <;> rfl

theorem restrict_replace_block (I : Finset CoordSlot) (ω : SampleDomain) (x : BlockValues I) : restrictTo I (replaceOn I ω x) = x := by
  funext n
  simp [replaceOn, restrictTo, n.2]

theorem replace_block_of_not_mem {I : Finset CoordSlot} (ω : SampleDomain) (x : BlockValues I) {n : CoordSlot} (h : n ∉ I) : replaceOn I ω x n = ω n := by
  simp [replaceOn, h]

theorem replace_block_of_mem {I : Finset CoordSlot} (ω : SampleDomain) (x : BlockValues I) {n : CoordSlot} (h : n ∈ I) : replaceOn I ω x n = x ⟨n, h⟩ := by
  simp [replaceOn, h]

theorem replace_block_twice (I : Finset CoordSlot) (ω : SampleDomain) (x y : BlockValues I) : replaceOn I (replaceOn I ω x) y = replaceOn I ω y := by
  funext n
  unfold replaceOn
  split_ifs <;> rfl

def conditionalBlockPerm (I : Finset CoordSlot) (Φ : SampleDomain → Equiv.Perm (BlockValues I))
    (hΦ : ∀ ω ω', (∀ n ∉ I, ω n = ω' n) → Φ ω = Φ ω') : Equiv.Perm SampleDomain where
  toFun ω := replaceOn I ω (Φ ω (restrictTo I ω))
  invFun ω := replaceOn I ω ((Φ ω).symm (restrictTo I ω))
  left_inv ω := by
    have h : Φ (replaceOn I ω (Φ ω (restrictTo I ω))) = Φ ω := hΦ _ _ fun n hn => replace_block_of_not_mem _ _ hn
    simp only [h, restrict_replace_block, Equiv.symm_apply_apply, replace_block_twice, replace_block_restrict]
  right_inv ω := by
    have h : Φ (replaceOn I ω ((Φ ω).symm (restrictTo I ω))) = Φ ω := hΦ _ _ fun n hn => replace_block_of_not_mem _ _ hn
    simp only [h, restrict_replace_block, Equiv.apply_symm_apply, replace_block_twice, replace_block_restrict]

section Twist

variable {I : Finset CoordSlot} {Φ : SampleDomain → Equiv.Perm (BlockValues I)} {hΦ : ∀ ω ω', (∀ n ∉ I, ω n = ω' n) → Φ ω = Φ ω'}

theorem block_perm_apply (ω : SampleDomain) : conditionalBlockPerm I Φ hΦ ω = replaceOn I ω (Φ ω (restrictTo I ω)) := rfl

theorem block_perm_symm_apply (ω : SampleDomain) : (conditionalBlockPerm I Φ hΦ).symm ω = replaceOn I ω ((Φ ω).symm (restrictTo I ω)) := rfl

theorem renaming_block_perm {S : Finset CoordSlot} (hIS : I ⊆ S) (hS : ∀ ω ω', (∀ n ∈ S, ω n = ω' n) → Φ ω = Φ ω') :
    Renaming (conditionalBlockPerm I Φ hΦ) S := by
  refine renaming_of_coordinate_conditions (fun ω n hn => replace_block_of_not_mem _ _ fun h => hn (hIS h)) fun ω ω' h n hn => ?_
  rw [block_perm_apply, block_perm_apply, hS ω ω' h]
  have hx : restrictTo I ω = restrictTo I ω' := funext fun m => h m.1 (hIS m.2)
  rw [hx]
  by_cases hn' : n ∈ I
  · rw [replace_block_of_mem _ _ hn', replace_block_of_mem _ _ hn']
  · rw [replace_block_of_not_mem _ _ hn', replace_block_of_not_mem _ _ hn', h n hn]

end Twist

def conditionalCoordinatePerm (D : Finset CoordSlot) (σ : SampleDomain → (n : CoordSlot) → Equiv.Perm (Fin (SizedIndex.size n)))
    (hD : ∀ ω n, n ∉ D → σ ω n = 1) (hσ : ∀ ω ω', (∀ n ∉ D, ω n = ω' n) → σ ω = σ ω') : Equiv.Perm SampleDomain where
  toFun ω n := σ ω n (ω n)
  invFun ω n := (σ ω n).symm (ω n)
  left_inv ω := by
    have h : σ (fun n => σ ω n (ω n)) = σ ω := hσ _ _ fun n hn => by rw [hD ω n hn]; rfl
    funext n
    simp only [h, Equiv.symm_apply_apply]
  right_inv ω := by
    have h : σ (fun n => (σ ω n).symm (ω n)) = σ ω := hσ _ _ fun n hn => by rw [hD ω n hn]; rfl
    funext n
    simp only [h, Equiv.apply_symm_apply]

section MainEstimates

variable {D : Finset CoordSlot} {σ : SampleDomain → (n : CoordSlot) → Equiv.Perm (Fin (SizedIndex.size n))}
  {hD : ∀ ω n, n ∉ D → σ ω n = 1} {hσ : ∀ ω ω', (∀ n ∉ D, ω n = ω' n) → σ ω = σ ω'}

theorem coordinate_perm_apply (ω : SampleDomain) (n : CoordSlot) : conditionalCoordinatePerm D σ hD hσ ω n = σ ω n (ω n) := rfl

theorem coordinate_perm_symm_apply (ω : SampleDomain) (n : CoordSlot) : (conditionalCoordinatePerm D σ hD hσ).symm ω n = (σ ω n).symm (ω n) := rfl

theorem coordinate_perm_apply_of_not_mem (ω : SampleDomain) {n : CoordSlot} (hn : n ∉ D) : conditionalCoordinatePerm D σ hD hσ ω n = ω n := by
  rw [coordinate_perm_apply, hD ω n hn]
  rfl

theorem coordinate_perm_symm_apply_of_not_mem (ω : SampleDomain) {n : CoordSlot} (hn : n ∉ D) : (conditionalCoordinatePerm D σ hD hσ).symm ω n = ω n := by
  rw [coordinate_perm_symm_apply, hD ω n hn]
  rfl

theorem renaming_coordinate_perm {S : Finset CoordSlot} (hDSubset : D ⊆ S) (hS : ∀ ω ω', (∀ n ∈ S, ω n = ω' n) → σ ω = σ ω') :
    Renaming (conditionalCoordinatePerm D σ hD hσ) S := by
  refine renaming_of_coordinate_conditions (fun ω n hn => coordinate_perm_apply_of_not_mem ω fun h => hn (hDSubset h)) fun ω ω' h n hn => ?_
  rw [coordinate_perm_apply, coordinate_perm_apply, hS ω ω' h, h n hn]

end MainEstimates

end ZetaTheory.TransferCertificate.RenamingCommutators
